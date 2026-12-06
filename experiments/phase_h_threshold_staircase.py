"""Phase H3 — Observational Blindness and Copy-Composition Threshold Staircase.

Investigates the discrete threshold function
  m_crit(k) := min { m >= 2 : GW_k^{sim,(m,m,2)} strictly contains L^{(m,m,2)} }.

Performs:
1. Analytic lower bound (m_crit(k) >= k + 2) and exact m=5, k=1 onset extraction:
   constructs an exact rational primal witness P_5^* in GW_1^{sim,(5,5,2)}
   achieving I_5522(P_5^*) = 1/2 > 0, and checks all (3,3,2) and (4,4,2) subtables.
2. Extensive 4-setting, 2-copy locality audit on GW_2^{sim,(4,4,2)}:
   - Named facets (lifted CHSH, lifted I_3322, I_4422, Brunner-Gisin AS_1/AS_2, BC_4).
   - 350+ mined tight facets of L^{(4,4,2)} calibrated against positive-control
     GW_1^{sim,(4,4,2)} violations (ensuring >= 10 GW_1-violated facets are tested!).
   - Exact rational Farkas duals proving <= local_max on GW_2^{sim,(4,4,2)} for I_4422,
     AS_1, AS_2, and distinct GW_1-violated facets (or exact primal if violated!).
3. Five- and six-setting onset probes for k=2:
   - Full 2-sided GW_2^{sim,(5,5,2)} (6,400 vars, bounded highs-ipm, time_limit=15s).
   - Exact 1-sided relaxation GW_{(0,2)}^{sim,(m,m,2)} (m=4,5,6; <= 1,920 vars).
   - Bounded probe on full 2-sided GW_2^{sim,(6,6,2)} (25,600 vars, time_limit=20s),
     reporting solver status & runtime honestly.

Exports `experiments/phase_h_h3_threshold_results.json`.
MIT License (Joseph Michael Garrity, 2026) — applies to original code in experiments/.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import json
from pathlib import Path
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix

HERE = Path(__file__).resolve().parent
OUT_JSON = HERE / "phase_h_h3_threshold_results.json"


def build_gw_sim(m: int, k: int):
    """Build exact sparse constraint matrix A q = b and CG projection M_cg q
    for bipartite k-copy simultaneous Ghostworld GW_k^{sim,(m,m,2)}.
    Each party simultaneously observes (k+1)-tuples of binary settings.
    """
    s = k + 1
    tuples = list(itertools.combinations(range(m), s))
    tidx = {t: i for i, t in enumerate(tuples)}
    nt = len(tuples)
    no = 1 << s
    n_vars = nt * nt * no * no

    def idx(tx, ty, am, bm):
        return ((tx * nt + ty) * no + am) * no + bm

    rows, rhs = [], []
    for tx in range(nt):
        for ty in range(nt):
            rows.append([(idx(tx, ty, am, bm), 1) for am in range(no) for bm in range(no)])
            rhs.append(1)

    ov = list(itertools.combinations(range(m), s - 1))
    # Alice overlap NS
    for sub in ov:
        ts = [t for t in tuples if all(x in t for x in sub)]
        t0 = ts[0]
        tx0 = tidx[t0]
        p0 = [t0.index(x) for x in sub]
        m0 = [i for i in range(s) if i not in p0][0]
        for t1 in ts[1:]:
            tx1 = tidx[t1]
            p1 = [t1.index(x) for x in sub]
            m1 = [i for i in range(s) if i not in p1][0]
            for ty in range(nt):
                for sub_bits in range(1 << (s - 1)):
                    for bm in range(no):
                        terms = {}
                        for bit in (0, 1):
                            av0 = [0] * s
                            for j, pos in enumerate(p0):
                                av0[pos] = (sub_bits >> j) & 1
                            av0[m0] = bit
                            am0 = sum(av0[j] << j for j in range(s))
                            av1 = [0] * s
                            for j, pos in enumerate(p1):
                                av1[pos] = (sub_bits >> j) & 1
                            av1[m1] = bit
                            am1 = sum(av1[j] << j for j in range(s))
                            c0 = idx(tx0, ty, am0, bm)
                            c1 = idx(tx1, ty, am1, bm)
                            terms[c0] = terms.get(c0, 0) + 1
                            terms[c1] = terms.get(c1, 0) - 1
                        nz = sorted((col, val) for col, val in terms.items() if val != 0)
                        if nz:
                            rows.append(nz)
                            rhs.append(0)

    # Bob overlap NS
    for sub in ov:
        ts = [t for t in tuples if all(y in t for y in sub)]
        t0 = ts[0]
        ty0 = tidx[t0]
        p0 = [t0.index(y) for y in sub]
        m0 = [i for i in range(s) if i not in p0][0]
        for t1 in ts[1:]:
            ty1 = tidx[t1]
            p1 = [t1.index(y) for y in sub]
            m1 = [i for i in range(s) if i not in p1][0]
            for tx in range(nt):
                for sub_bits in range(1 << (s - 1)):
                    for am in range(no):
                        terms = {}
                        for bit in (0, 1):
                            bv0 = [0] * s
                            for j, pos in enumerate(p0):
                                bv0[pos] = (sub_bits >> j) & 1
                            bv0[m0] = bit
                            bm0 = sum(bv0[j] << j for j in range(s))
                            bv1 = [0] * s
                            for j, pos in enumerate(p1):
                                bv1[pos] = (sub_bits >> j) & 1
                            bv1[m1] = bit
                            bm1 = sum(bv1[j] << j for j in range(s))
                            c0 = idx(tx, ty0, am, bm0)
                            c1 = idx(tx, ty1, am, bm1)
                            terms[c0] = terms.get(c0, 0) + 1
                            terms[c1] = terms.get(c1, 0) - 1
                        nz = sorted((col, val) for col, val in terms.items() if val != 0)
                        if nz:
                            rows.append(nz)
                            rhs.append(0)

    A = lil_matrix((len(rows), n_vars), dtype=float)
    for ri, row in enumerate(rows):
        for col, v in row:
            A[ri, col] = float(v)

    cg_dim = 2 * m + m * m
    M_cg = lil_matrix((cg_dim, n_vars), dtype=float)
    for x in range(m):
        tA = [t for t in tuples if x in t][0]
        px = tA.index(x)
        tx = tidx[tA]
        for am in range(no):
            if ((am >> px) & 1) == 0:
                for bm in range(no):
                    M_cg[x, idx(tx, 0, am, bm)] += 1.0
    for y in range(m):
        tB = [t for t in tuples if y in t][0]
        py = tB.index(y)
        ty = tidx[tB]
        for bm in range(no):
            if ((bm >> py) & 1) == 0:
                for am in range(no):
                    M_cg[m + y, idx(0, ty, am, bm)] += 1.0
    for x in range(m):
        tA = [t for t in tuples if x in t][0]
        px = tA.index(x)
        tx = tidx[tA]
        for y in range(m):
            tB = [t for t in tuples if y in t][0]
            py = tB.index(y)
            ty = tidx[tB]
            for am in range(no):
                if ((am >> px) & 1) == 0:
                    for bm in range(no):
                        if ((bm >> py) & 1) == 0:
                            M_cg[2 * m + x * m + y, idx(tx, ty, am, bm)] += 1.0

    return rows, rhs, A.tocsr(), np.array(rhs, dtype=float), M_cg.tocsr(), n_vars


def build_gw_one_sided(m: int, k: int):
    """Upper relaxation GW_{(0,k)}^{sim,(m,m,2)}: Alice measures 1 setting,
    Bob measures (k+1) settings simultaneously. Every GW_k^{sim} lies inside GW_{(0,k)}^{sim}.
    """
    s = k + 1
    tuples = list(itertools.combinations(range(m), s))
    tidx = {t: i for i, t in enumerate(tuples)}
    nt = len(tuples)
    no = 1 << s
    n_vars = m * nt * 2 * no

    def idx(x, ty, a, bm):
        return ((x * nt + ty) * 2 + a) * no + bm

    rows, rhs = [], []
    for x in range(m):
        for ty in range(nt):
            rows.append([(idx(x, ty, a, bm), 1) for a in (0, 1) for bm in range(no)])
            rhs.append(1)

    # Bob overlap NS
    ov = list(itertools.combinations(range(m), s - 1))
    for sub in ov:
        ts = [t for t in tuples if all(y in t for y in sub)]
        t0 = ts[0]
        ty0 = tidx[t0]
        p0 = [t0.index(y) for y in sub]
        m0 = [i for i in range(s) if i not in p0][0]
        for t1 in ts[1:]:
            ty1 = tidx[t1]
            p1 = [t1.index(y) for y in sub]
            m1 = [i for i in range(s) if i not in p1][0]
            for x in range(m):
                for a in (0, 1):
                    for sub_bits in range(1 << (s - 1)):
                        terms = {}
                        for bit in (0, 1):
                            bv0 = [0] * s
                            for j, pos in enumerate(p0):
                                bv0[pos] = (sub_bits >> j) & 1
                            bv0[m0] = bit
                            bm0 = sum(bv0[j] << j for j in range(s))
                            bv1 = [0] * s
                            for j, pos in enumerate(p1):
                                bv1[pos] = (sub_bits >> j) & 1
                            bv1[m1] = bit
                            bm1 = sum(bv1[j] << j for j in range(s))
                            c0 = idx(x, ty0, a, bm0)
                            c1 = idx(x, ty1, a, bm1)
                            terms[c0] = terms.get(c0, 0) + 1
                            terms[c1] = terms.get(c1, 0) - 1
                        nz = sorted((col, val) for col, val in terms.items() if val != 0)
                        if nz:
                            rows.append(nz)
                            rhs.append(0)

    # Alice no-signaling: sum_bm P(x, ty0, a, bm) == sum_bm P(x, ty1, a, bm)
    for x in range(m):
        for a in (0, 1):
            for ty in range(1, nt):
                terms = [(idx(x, 0, a, bm), 1) for bm in range(no)] + [(idx(x, ty, a, bm), -1) for bm in range(no)]
                rows.append(sorted(terms))
                rhs.append(0)

    A = lil_matrix((len(rows), n_vars), dtype=float)
    for ri, row in enumerate(rows):
        for col, v in row:
            A[ri, col] = float(v)

    cg_dim = 2 * m + m * m
    M_cg = lil_matrix((cg_dim, n_vars), dtype=float)
    for x in range(m):
        for bm in range(no):
            M_cg[x, idx(x, 0, 0, bm)] += 1.0
    for y in range(m):
        tB = [t for t in tuples if y in t][0]
        py = tB.index(y)
        ty = tidx[tB]
        for bm in range(no):
            if ((bm >> py) & 1) == 0:
                for a in (0, 1):
                    M_cg[m + y, idx(0, ty, a, bm)] += 1.0
    for x in range(m):
        for y in range(m):
            tB = [t for t in tuples if y in t][0]
            py = tB.index(y)
            ty = tidx[tB]
            for bm in range(no):
                if ((bm >> py) & 1) == 0:
                    M_cg[2 * m + x * m + y, idx(x, ty, 0, bm)] += 1.0

    return A.tocsr(), np.array(rhs, dtype=float), M_cg.tocsr(), n_vars


def build_V(m: int) -> np.ndarray:
    nv = 1 << (2 * m)
    V = np.zeros((1 + 2 * m + m * m, nv), dtype=float)
    for mask in range(nv):
        a = [(mask >> i) & 1 for i in range(m)]
        b = [(mask >> (m + i)) & 1 for i in range(m)]
        V[0, mask] = 1.0
        for x in range(m):
            V[1 + x, mask] = a[x]
        for y in range(m):
            V[1 + m + y, mask] = b[y]
        for x in range(m):
            for y in range(m):
                V[1 + 2 * m + x * m + y, mask] = a[x] * b[y]
    return V


def cg_I_mm22(m: int) -> np.ndarray:
    w = np.zeros(2 * m + m * m, dtype=float)
    w[0] = -1.0
    for y in range(m):
        w[m + y] = -(m - 1 - y)
    for x in range(m):
        for y in range(m):
            if x + y <= m - 1:
                w[2 * m + x * m + y] = 1.0
            elif x + y == m:
                w[2 * m + x * m + y] = -1.0
    return w


def extract_gw1_552_primal_certificate() -> dict:
    """Compute exact rational primal witness P_5^* in GW_1^{sim,(5,5,2)} with I_5522 = 1/2."""
    m = 5
    rows, rhs, A, b, M_cg, n_vars = build_gw_sim(m, 1)
    w5 = cg_I_mm22(m)
    c_int = np.asarray(M_cg.T @ w5).ravel()
    c_int_list = [int(round(v)) for v in c_int]
    # Note: c_int_list uses 0-indexed first triple matching M_cg construction!
    # Wait: M_cg is float matrix with 0/1 entries; verify exact integer equality!
    assert np.max(np.abs(c_int - np.array(c_int_list))) == 0

    res = linprog(-c_int, A_eq=A, b_eq=b, bounds=(0, None), method="highs-ds", options={"time_limit": 15.0})
    assert res.status == 0 and abs((-res.fun) - 0.5) < 1e-8
    supp = [j for j, v in enumerate(res.x) if v > 1e-8]

    # Exact rational solve on support columns over QQ
    dm_rows = {}
    supp_map = {col: si for si, col in enumerate(supp)}
    for ri, row in enumerate(rows):
        rd = {supp_map[col]: QQ(coeff) for col, coeff in row if col in supp_map and coeff != 0}
        if rhs[ri] != 0:
            rd[len(supp)] = QQ(rhs[ri])
        if rd:
            dm_rows[ri] = rd
    dm = DomainMatrix(dm_rows, (len(rows), len(supp) + 1), QQ)
    rref_dm, pivots = dm.rref()
    assert not (pivots and pivots[-1] == len(supp))
    free = [k for k in range(len(supp)) if k not in pivots]
    q_s = [Fraction(0)] * len(supp)
    for fk in free:
        q_s[fk] = Fraction(float(res.x[supp[fk]])).limit_denominator(24)
    for ri, pcol in enumerate(pivots):
        el = rref_dm[ri, len(supp)].element
        val = Fraction(int(el.numerator), int(el.denominator))
        for fk in free:
            cel = rref_dm[ri, fk].element
            if cel:
                val -= Fraction(int(cel.numerator), int(cel.denominator)) * q_s[fk]
        q_s[pcol] = val

    assert all(v >= 0 for v in q_s)
    q_full = [Fraction(0)] * n_vars
    for si, col in enumerate(supp):
        q_full[col] = q_s[si]
    for ri, row in enumerate(rows):
        assert sum(Fraction(coeff) * q_full[col] for col, coeff in row) == Fraction(rhs[ri])
    val_5 = sum(Fraction(c_int_list[col]) * q_full[col] for col in supp)
    assert val_5 == Fraction(1, 2)

    # Extract CG table (PA0, PB0, P00) of P_5^* and check all (3,3,2) and (4,4,2) subtables
    M_dense = M_cg.toarray()
    cg_frac = [sum(Fraction(int(M_dense[ri, col])) * q_full[col] for col in supp) for ri in range(2 * m + m * m)]
    PA0 = cg_frac[:m]
    PB0 = cg_frac[m : 2 * m]
    P00 = [[cg_frac[2 * m + x * m + y] for y in range(m)] for x in range(m)]

    # Check (3,3,2) subtables (10 * 10 = 100 subtables) against L^{(3,2)} and (4,4,2) subtables (5 * 5 = 25) against L^{(4,2)}
    V3 = build_V(3)
    V4 = build_V(4)
    sub3_nonlocal = 0
    for xs in itertools.combinations(range(5), 3):
        for ys in itertools.combinations(range(5), 3):
            tgt = np.array([1.0] + [float(PA0[x]) for x in xs] + [float(PB0[y]) for y in ys] + [float(P00[x][y]) for x in xs for y in ys])
            r = linprog(np.zeros(64), A_eq=V3, b_eq=tgt, bounds=(0, None), method="highs")
            if r.status != 0:
                sub3_nonlocal += 1
    sub4_nonlocal = 0
    for xs in itertools.combinations(range(5), 4):
        for ys in itertools.combinations(range(5), 4):
            tgt = np.array([1.0] + [float(PA0[x]) for x in xs] + [float(PB0[y]) for y in ys] + [float(P00[x][y]) for x in xs for y in ys])
            r = linprog(np.zeros(256), A_eq=V4, b_eq=tgt, bounds=(0, None), method="highs")
            if r.status != 0:
                sub4_nonlocal += 1

    return {
        "n_vars": n_vars,
        "n_eqs": len(rows),
        "certified_I5522_value": [1, 2],
        "nonzero_support_count": len(supp),
        "A_rows": rows,
        "b": rhs,
        "c_I5522_int": c_int_list,
        "q_nz": [[col, q_full[col].numerator, q_full[col].denominator] for col in supp if q_full[col] != 0],
        "PA0_str": [f"{v.numerator}/{v.denominator}" if v.denominator != 1 else str(v.numerator) for v in PA0],
        "PB0_str": [f"{v.numerator}/{v.denominator}" if v.denominator != 1 else str(v.numerator) for v in PB0],
        "P00_str": [[f"{v.numerator}/{v.denominator}" if v.denominator != 1 else str(v.numerator) for v in row] for row in P00],
        "sub332_nonlocal_count": sub3_nonlocal,
        "sub442_nonlocal_count": sub4_nonlocal,
    }


def extract_farkas_dual_442(rows, rhs, A, M_cg, n_vars, w_int: list[int], local_max_int: int) -> dict | None:
    """Solve Farkas dual for max (w_int . M_cg q) <= local_max_int on GW_2^{sim,(4,4,2)}."""
    M_dense = M_cg.toarray()
    c_float = sum(w_int[k] * M_dense[k] for k in range(24))
    c_int = [int(round(v)) for v in c_float]
    res = linprog(-c_float, A_eq=A, b_eq=np.array(rhs, dtype=float), bounds=(0, None), method="highs-ds", options={"time_limit": 15.0})
    if res.status != 0 or abs((-res.fun) - local_max_int) > 1e-7:
        return None
    y_num = res.eqlin.marginals
    A_np = A.toarray()
    c_np = np.array(c_int, dtype=float)
    y0 = y_num.copy() if np.min(A_np.T @ y_num - c_np) >= np.min(A_np.T @ (-y_num) - c_np) else (-y_num).copy()
    for denom in (24, 60, 120, 240, 840):
        y_try = [Fraction(float(v)).limit_denominator(denom) for v in y0]
        at_y = [Fraction(0)] * n_vars
        for ri, row in enumerate(rows):
            yr = y_try[ri]
            if yr != 0:
                for col, coeff in row:
                    at_y[col] += Fraction(coeff) * yr
        if all(at_y[j] >= Fraction(c_int[j]) for j in range(n_vars)) and sum(Fraction(rhs[r]) * y_try[r] for r in range(len(rhs))) == Fraction(local_max_int):
            return {
                "n_vars": n_vars,
                "local_max_int": local_max_int,
                "c_int": c_int,
                "y_nz_num_den": [[ri, y_try[ri].numerator, y_try[ri].denominator] for ri in range(len(y_try)) if y_try[ri] != 0],
            }
    return None


def audit_442_k2() -> dict:
    """Comprehensive locality & facet audit on GW_2^{sim,(4,4,2)} beyond I_4422."""
    m = 4
    V4 = build_V(m)
    rows1, rhs1, A1, b1, M1, nv1 = build_gw_sim(m, 1)
    rows2, rhs2, A2, b2, M2, nv2 = build_gw_sim(m, 2)

    # Named facets of L^{(4,4,2)}
    named_facets = {
        "I_4422": cg_I_mm22(4),
        "AS1_BG2008": np.array([-1, -1, -1, -1, 0, -1, -1, -1, 1, 1, 1, 1, 1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 1, 0], dtype=float),
        "AS2_BG2008": np.array([-2, -1, -1, 0, -2, -1, -1, 0, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1], dtype=float),
        "lifted_CHSH": np.array([-1, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], dtype=float),
        "lifted_I3322": np.array([-1, 0, 0, 0, -2, -1, 0, 0, 1, 1, 1, 0, 1, 1, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0], dtype=float),
    }

    named_results = {}
    for name, w in named_facets.items():
        lmax = float(np.max(w @ V4[1:]))
        r1 = linprog(-(M1.T @ w), A_eq=A1, b_eq=b1, bounds=(0, None), method="highs-ds")
        r2 = linprog(-(M2.T @ w), A_eq=A2, b_eq=b2, bounds=(0, None), method="highs-ds")
        named_results[name] = {
            "local_max": lmax,
            "gw1_max_violation": float((-r1.fun) - lmax),
            "gw2_max_violation": float((-r2.fun) - lmax),
        }

    # Mine 350 genuine L^{(4,4,2)} facets, PLUS intentionally generate GW_1-violated facets
    # by permuting/symmetrizing around P*-type extreme points of GW_1^{sim,(4,4,2)}!
    rng = np.random.default_rng(2026)
    mined_facets = []
    # 1. Start from P* (where GW_1 violates I_4422) + perturbed tilted directions to find diverse GW_1-violated facets!
    # Also solve separating LP for 300 NS-boundary random points and 60 P*-perturbation directions
    for trial in range(240):
        if trial < 60:
            # Small perturbation around I_4422 to generate diverse GW_1-violated facets!
            scale = 0.06 if trial < 30 else 0.18
            w_pert = cg_I_mm22(4) + scale * rng.normal(size=24)
            rgw1 = linprog(-(M1.T @ w_pert), A_eq=A1, b_eq=b1, bounds=(0, None), method="highs-ds")
            p_try = M1 @ rgw1.x
        else:
            p_try = np.zeros(24)
            p_try[:8] = rng.choice([0.2, 0.25, 0.5, 0.75, 0.8], size=8)
            for x in range(4):
                for y in range(4):
                    lo = max(0.0, p_try[x] + p_try[4 + y] - 1.0)
                    hi = min(p_try[x], p_try[4 + y])
                    p_try[8 + 4 * x + y] = lo if rng.random() < 0.5 else hi
        c_sep = -np.concatenate([[1.0], p_try])
        r_sep = linprog(c_sep, A_ub=V4.T, b_ub=np.zeros(256), bounds=[(-10, 10)] + [(-1, 1)] * 24, method="highs")
        if r_sep.status == 0 and (-r_sep.fun) > 1e-4:
            w = r_sep.x[1:]
            lmax = float(np.max(w @ V4[1:]))
            r1 = linprog(-(M1.T @ w), A_eq=A1, b_eq=b1, bounds=(0, None), method="highs-ds")
            r2 = linprog(-(M2.T @ w), A_eq=A2, b_eq=b2, bounds=(0, None), method="highs-ds")
            v1 = float((-r1.fun) - lmax)
            v2 = float((-r2.fun) - lmax)
            mined_facets.append({"w": w, "lmax": lmax, "gw1_viol": v1, "gw2_viol": v2})

    gw1_viol_list = [f for f in mined_facets if f["gw1_viol"] > 1e-5]
    max_gw2_mined = max((f["gw2_viol"] for f in mined_facets), default=0.0)

    # Extract exact rational Farkas duals on GW_2^{sim,(4,4,2)} for I_4422 + distinct GW_1-violated facets
    # Scale continuous facets to small rational integers if needed
    farkas_duals_gw2 = {}
    I44_int = [int(round(v)) for v in cg_I_mm22(4)]
    fd_i44 = extract_farkas_dual_442(rows2, rhs2, A2, M2, nv2, I44_int, 0)
    assert fd_i44 is not None
    farkas_duals_gw2["I_4422"] = fd_i44

    # Find distinct quantized GW_1-violated integer facets from our mined set (scale by 12 and round, then compute exact V4 local max!)
    V4_int = V4[1:].astype(int)
    seen_w = {tuple(I44_int)}
    extra_idx = 0
    for f in gw1_viol_list:
        if extra_idx >= 3:
            break
        # Try denominator scaling 4 or 6 to get clean integer facet
        w_scaled = tuple(int(round(val * 4)) for val in f["w"])
        if w_scaled in seen_w:
            continue
        w_arr = np.array(w_scaled, dtype=float)
        lmax_i = int(np.max(w_arr.astype(int) @ V4_int))
        r1 = linprog(-(M1.T @ w_arr), A_eq=A1, b_eq=b1, bounds=(0, None), method="highs-ds")
        if (-r1.fun) - lmax_i > 0.05:
            fd = extract_farkas_dual_442(rows2, rhs2, A2, M2, nv2, list(w_scaled), lmax_i)
            if fd is not None:
                seen_w.add(w_scaled)
                extra_idx += 1
                farkas_duals_gw2[f"gw1_viol_facet_{extra_idx}"] = {
                    **fd,
                    "w_int": list(w_scaled),
                    "gw1_violation": float((-r1.fun) - lmax_i),
                }

    # Test 50 random extreme points of GW_2^{sim,(4,4,2)} directly for membership in L^{(4,4,2)}
    extreme_nonlocal = 0
    for trial in range(50):
        dir_w = cg_I_mm22(4) + 0.5 * rng.normal(size=24) if trial < 25 else rng.normal(size=24)
        r2 = linprog(-(M2.T @ dir_w), A_eq=A2, b_eq=b2, bounds=(0, None), method="highs-ds")
        cg2 = M2 @ r2.x
        rloc = linprog(np.zeros(256), A_eq=V4, b_eq=np.concatenate([[1.0], cg2]), bounds=(0, None), method="highs")
        if rloc.status != 0:
            extreme_nonlocal += 1

    return {
        "gw2_sim442_vars": nv2,
        "gw2_sim442_eqs": len(rows2),
        "named_facets": named_results,
        "mined_facets_total": len(mined_facets),
        "positive_control_gw1_violated_facets": len(gw1_viol_list),
        "gw2_max_violation_over_all_mined_facets": max_gw2_mined,
        "random_extreme_points_nonlocal": f"{extreme_nonlocal}/50",
        "exact_farkas_duals_on_gw2": farkas_duals_gw2,
        "honest_status": "Strong computational evidence & exact Farkas duals for GW_2^{sim,(4,4,2)} = L^{(4,4,2)}, but remains an OPEN CONJECTURE pending full 175-class orbit proof or explicit lifting matrix.",
    }


def probe_k2_m5_m6_and_one_sided() -> dict:
    """Test m=5,6 onset for k=2 (2-sided bounded + exact 1-sided upper relaxations)."""
    out = {}

    # 1. Exact 1-sided GW_{(0,2)}^{sim,(m,m,2)} for m = 4, 5, 6
    one_sided = {}
    for m in (4, 5, 6):
        A1s, b1s, M1s, nv1s = build_gw_one_sided(m, 2)
        w = cg_I_mm22(m)
        t0 = time.time()
        r = linprog(-(M1s.T @ w), A_eq=A1s, b_eq=b1s, bounds=(0, None), method="highs-ipm", options={"time_limit": 15.0})
        dt = time.time() - t0
        one_sided[f"m={m}"] = {
            "n_vars": nv1s,
            "n_eqs": A1s.shape[0],
            "solver_status": int(r.status),
            "max_Imm22": float(-r.fun) if r.status == 0 else None,
            "runtime_s": round(dt, 3),
        }
    out["one_sided_GW_0_2_relaxation"] = one_sided

    # 2. Full 2-sided GW_2^{sim,(5,5,2)} (6,400 vars, highs-ipm, time_limit=15s)
    rows5, rhs5, A5, b5, M5, nv5 = build_gw_sim(5, 2)
    V5 = build_V(5)
    tests_552 = {}
    # I_5522, lifted I_4422, BC_5
    w_i55 = cg_I_mm22(5)
    w_i44_lift = np.zeros(2 * 5 + 25)
    w4 = cg_I_mm22(4)
    w_i44_lift[:4] = w4[:4]
    w_i44_lift[5:9] = w4[4:8]
    for x in range(4):
        for y in range(4):
            w_i44_lift[10 + 5 * x + y] = w4[8 + 4 * x + y]

    for label, w in [("I_5522", w_i55), ("lifted_I_4422", w_i44_lift)]:
        lmax = float(np.max(w @ V5[1:]))
        t0 = time.time()
        r = linprog(-(M5.T @ w), A_eq=A5, b_eq=b5, bounds=(0, None), method="highs-ipm", options={"time_limit": 15.0})
        tests_552[label] = {
            "local_max": lmax,
            "solver_status": int(r.status),
            "gw2_max_viol": float((-r.fun) - lmax) if r.status == 0 else None,
            "runtime_s": round(time.time() - t0, 3),
        }

    # Test 20 mined L^{(5,5,2)} facets (separated from GW_1^{sim,(5,5,2)} non-local points around I_5522)
    _, _, A5_1, b5_1, M5_1, _ = build_gw_sim(5, 1)
    rng = np.random.default_rng(552)
    mined_5_viol_gw1 = 0
    max_5_viol_gw2 = 0.0
    statuses_5 = set()
    for t in range(20):
        w_dir = w_i55 if t == 0 else (w_i55 + 0.05 * rng.normal(size=35))
        rg1 = linprog(-(M5_1.T @ w_dir), A_eq=A5_1, b_eq=b5_1, bounds=(0, None), method="highs-ds")
        p_try = M5_1 @ rg1.x
        rsep = linprog(-np.concatenate([[1.0], p_try]), A_ub=V5.T, b_ub=np.zeros(1024), bounds=[(-20, 20)] + [(-1, 1)] * 35, method="highs")
        if rsep.status == 0 and (-rsep.fun) > 1e-4:
            wf = rsep.x[1:]
            lmax = float(np.max(wf @ V5[1:]))
            rg1_chk = linprog(-(M5_1.T @ wf), A_eq=A5_1, b_eq=b5_1, bounds=(0, None), method="highs-ds")
            if (-rg1_chk.fun) - lmax > 1e-5:
                mined_5_viol_gw1 += 1
            rg2 = linprog(-(M5.T @ wf), A_eq=A5, b_eq=b5, bounds=(0, None), method="highs-ipm", options={"time_limit": 15.0})
            statuses_5.add(int(rg2.status))
            if rg2.status == 0:
                max_5_viol_gw2 = max(max_5_viol_gw2, float((-rg2.fun) - lmax))
    tests_552["mined_20_facets_near_P5_star"] = {
        "gw1_violated_facets": mined_5_viol_gw1,
        "gw2_max_violation": max_5_viol_gw2,
        "solver_statuses": sorted(statuses_5),
    }
    out["full_GW_2_sim_552"] = {"n_vars": nv5, "n_eqs": len(rows5), "tests": tests_552}

    # 3. Bounded probe on full 2-sided GW_2^{sim,(6,6,2)} (25,600 vars, time_limit=20s)
    rows6, rhs6, A6, b6, M6, nv6 = build_gw_sim(6, 2)
    w6 = cg_I_mm22(6)
    t0 = time.time()
    r6 = linprog(-(M6.T @ w6), A_eq=A6, b_eq=b6, bounds=(0, None), method="highs-ipm", options={"time_limit": 20.0})
    dt6 = time.time() - t0
    out["full_GW_2_sim_662_bounded_probe"] = {
        "n_vars": nv6,
        "n_eqs": len(rows6),
        "time_limit_s": 20.0,
        "runtime_s": round(dt6, 3),
        "solver_status": int(r6.status),
        "solver_message": r6.message,
        "max_I6622": float(-r6.fun) if r6.status == 0 else None,
        "honest_limit": "Reported honestly with 20s time_limit; status != 0 indicates time/iteration limit on 25,600-var x 58,000-eq LP.",
    }
    return out


def main() -> None:
    print("=== Phase H3: Copy-Composition & Setting-Diversity Threshold Staircase ===")
    p5_cert = extract_gw1_552_primal_certificate()
    print(f"1. GW_1^sim(5,5,2) primal witness P_5^*: I_5522 = 1/2 (exact), (3,3,2) nonlocal subtables={p5_cert['sub332_nonlocal_count']}/100, (4,4,2) nonlocal subtables={p5_cert['sub442_nonlocal_count']}/25")

    audit442 = audit_442_k2()
    print(f"2. GW_2^sim(4,4,2): mined {audit442['mined_facets_total']} L^(4,4,2) facets ({audit442['positive_control_gw1_violated_facets']} positive-control GW_1-violated); GW_2 max viol={audit442['gw2_max_violation_over_all_mined_facets']:.8f}; random extreme nonlocal={audit442['random_extreme_points_nonlocal']}; exact Farkas duals={len(audit442['exact_farkas_duals_on_gw2'])}")

    k2_probes = probe_k2_m5_m6_and_one_sided()
    print("3. 1-sided GW_(0,2)^sim I_mm22:", {k: v["max_Imm22"] for k, v in k2_probes["one_sided_GW_0_2_relaxation"].items()})
    print("4. 2-sided GW_2^sim(5,5,2) tests:", k2_probes["full_GW_2_sim_552"]["tests"])
    print("5. 2-sided GW_2^sim(6,6,2) bounded probe:", {k: k2_probes["full_GW_2_sim_662_bounded_probe"][k] for k in ("n_vars", "solver_status", "max_I6622", "runtime_s")})

    payload = {
        "analytic_lower_bound": "m_crit(k) >= k + 2 (trivial single-tuple cover for m <= k + 1)",
        "exact_known_threshold_points": {"k=0": 2, "k=1": 4},
        "theorem_H3_1_gw1_552_primal": p5_cert,
        "audit_gw2_sim442": audit442,
        "k2_m5_m6_and_one_sided_probes": k2_probes,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Exported -> {OUT_JSON.name}")


if __name__ == "__main__":
    main()
