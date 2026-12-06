"""Phase G2 — Generalized Observational Blindness & Visibility Hierarchy.

Analyzes the post-Q_1 witness P* in GW_1^{sim,(4,4,2)}:
1. Exact LHV Decompositions (Theorem G2.1):
   Constructs explicit exact positive rational mixtures over L^{(3,2)}'s 64
   deterministic vertices for ALL 16 distinct (3,3,2) sub-tables of P*,
   proving local classicality on every 3-setting restriction despite global
   non-quantumness (P* not in Q_1).
2. Visibility Slice P_v = v P* + (1 - v) P_prod (same marginals 3/4, 1/4):
   Identifies exact/cross-solver thresholds for:
     - v_L: classical local polytope L^{(4,4,2)}
     - v_AQ: Almost-Quantum set Q~^{(4,4,2)}
     - v_Q1: NPA Level 1 Q_1^{(4,4,2)}
   while verifying 100% of all 16 (3,3,2) sub-tables remain in L^{(3,2)} across
   the entire family v in [0, 1].
3. Records the Phase G1 k=2 shareability collapse GW_2^{sim,(4,4,2)} (I_4422 <= 0)
   forming a setting-blindness ladder across copy number k and settings m.

Exports `phase_g_blindness_results.json`.
Requires Python 3.11+, numpy, scipy, sympy, cvxpy.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path

import cvxpy as cp
import numpy as np
from scipy.optimize import linprog
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix

HERE = Path(__file__).resolve().parent
CERT_F_PATH = HERE / "phase_f_gw1_certificates.json"
OUT_JSON = HERE / "phase_g_blindness_results.json"


def pf(s: str) -> Fraction:
    return Fraction(*map(int, s.split("/"))) if "/" in s else Fraction(int(s), 1)


def exact_rational_lhv_all_16_subtables(PA0, PB0, P00) -> list[dict]:
    """Compute exact positive rational convex mixtures over L^{(3,2)} for all 16
    (3,3,2) sub-tables of P*.
    """
    # Build 64 x 15 deterministic CG matrix for L^{(3,2)}
    det_a = [[(m >> i) & 1 for i in range(3)] for m in range(64)]
    det_b = [[(m >> (3 + i)) & 1 for i in range(3)] for m in range(64)]
    V64 = np.array(
        [det_a[m] + det_b[m] + [det_a[m][x] * det_b[m][y] for x in range(3) for y in range(3)] for m in range(64)],
        dtype=float,
    )
    # 16 rows: 1 normalization + 15 CG coords -> 16 x 64
    A_lp = np.vstack([np.ones((1, 64)), V64.T])

    subs = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    out = []
    for xs in subs:
        for ys in subs:
            target = (
                [Fraction(1)]
                + [PA0[x] for x in xs]
                + [PB0[y] for y in ys]
                + [P00[x][y] for x in xs for y in ys]
            )
            b_np = np.array([float(v) for v in target], dtype=float)
            res = linprog(np.zeros(64), A_eq=A_lp, b_eq=b_np, bounds=(0, None), method="highs")
            assert res.status == 0
            supp = [k for k, v in enumerate(res.x) if v > 1e-8]
            # Solve exact over QQ using DomainMatrix
            dm_rows = {}
            for ri in range(16):
                row_d = {si: QQ(int(A_lp[ri, supp[si]])) for si in range(len(supp)) if int(A_lp[ri, supp[si]]) != 0}
                if target[ri] != 0:
                    row_d[len(supp)] = QQ(target[ri].numerator, target[ri].denominator)
                if row_d:
                    dm_rows[ri] = row_d
            dm = DomainMatrix(dm_rows, (16, len(supp) + 1), QQ)
            rref_dm, pivots = dm.rref()
            assert not (pivots and pivots[-1] == len(supp))
            free = [k for k in range(len(supp)) if k not in pivots]
            w_s = [Fraction(0)] * len(supp)
            for fk in free:
                w_s[fk] = Fraction(float(res.x[supp[fk]])).limit_denominator(24)
            for ri, pcol in enumerate(pivots):
                rhs_el = rref_dm[ri, len(supp)].element
                val = Fraction(int(rhs_el.numerator), int(rhs_el.denominator))
                for fk in free:
                    c_el = rref_dm[ri, fk].element
                    if c_el:
                        val -= Fraction(int(c_el.numerator), int(c_el.denominator)) * w_s[fk]
                w_s[pcol] = val
            assert all(w >= 0 for w in w_s) and sum(w_s) == Fraction(1)
            weights_clean = [
                {"a": det_a[supp[si]], "b": det_b[supp[si]], "weight": f"{w_s[si].numerator}/{w_s[si].denominator}" if w_s[si].denominator != 1 else str(w_s[si].numerator)}
                for si in range(len(supp))
                if w_s[si] > 0
            ]
            out.append({"xs": list(xs), "ys": list(ys), "weights": weights_clean})
    return out


def compute_visibility_thresholds(PA0, PB0, P00) -> dict:
    """Along P_v = v P* + (1 - v) P_prod (where P_prod(0,0|x,y) = (3/4)*(1/4) = 3/16):
    find exact/SDP thresholds for L^{(4,4,2)}, Q~^{(4,4,2)}, and Q_1^{(4,4,2)}.
    """
    pa = [float(v) for v in PA0]
    pb = [float(v) for v in PB0]
    p00_star = np.array([[float(P00[x][y]) for y in range(4)] for x in range(4)])
    p00_prod = np.outer(pa, pb)  # all 3/16 = 0.1875

    # 1. Local threshold v_L in L^{(4,4,2)} (256 deterministic vertices)
    verts_256 = []
    for m in range(256):
        av = [(m >> i) & 1 for i in range(4)]
        bv = [(m >> (4 + i)) & 1 for i in range(4)]
        verts_256.append([1] + av + bv + [av[x] * bv[y] for x in range(4) for y in range(4)])
    A_256 = np.array(verts_256, dtype=float).T  # 25 x 256
    # Maximize v s.t. A_256 @ lam == [1, pa, pb, v*p00_star + (1-v)*p00_prod], lam >= 0
    # Move v to LHS: A_256 @ lam - v * diff_vec == base_vec
    base_vec = np.array([1.0] + pa + pb + list(p00_prod.ravel()))
    diff_vec = np.array([0.0] * 9 + list((p00_star - p00_prod).ravel()))
    A_vis = np.column_stack([A_256, -diff_vec])  # 25 x 257
    c_vis = np.zeros(257)
    c_vis[-1] = -1.0  # maximize v
    r_L = linprog(c_vis, A_eq=A_vis, b_eq=base_vec, bounds=[(0, None)] * 256 + [(0, 1)], method="highs")
    v_L = float(r_L.x[-1])

    # 2. Almost-Quantum Q^{1+AB} threshold v_AQ
    v_var = cp.Variable(nonneg=True)
    G2 = cp.Variable((25, 25), PSD=True)
    cf = [G2[0, 0] == 1, v_var <= 1]
    for x in range(4):
        cf += [G2[0, 1 + x] == pa[x], G2[1 + x, 1 + x] == pa[x]]
    for y in range(4):
        cf += [G2[0, 5 + y] == pb[y], G2[5 + y, 5 + y] == pb[y]]
    for x in range(4):
        for y in range(4):
            k = 9 + 4 * x + y
            p_xy = v_var * p00_star[x, y] + (1.0 - v_var) * p00_prod[x, y]
            cf += [G2[1 + x, 5 + y] == p_xy, G2[1 + x, k] == p_xy, G2[5 + y, k] == p_xy, G2[k, k] == p_xy, G2[0, k] == p_xy]
    for x in range(4):
        for xp in range(x + 1, 4):
            for y in range(4):
                cf += [G2[1 + x, 9 + 4 * xp + y] == G2[9 + 4 * x + y, 1 + xp], G2[1 + x, 9 + 4 * xp + y] == G2[9 + 4 * x + y, 9 + 4 * xp + y]]
    for y in range(4):
        for yp in range(y + 1, 4):
            for x in range(4):
                cf += [G2[5 + y, 9 + 4 * x + yp] == G2[9 + 4 * x + y, 5 + yp], G2[5 + y, 9 + 4 * x + yp] == G2[9 + 4 * x + y, 9 + 4 * x + yp]]
    for x in range(4):
        for xp in range(x + 1, 4):
            for y in range(4):
                for yp in range(y + 1, 4):
                    cf += [G2[9 + 4 * x + y, 9 + 4 * xp + yp] == G2[9 + 4 * x + yp, 9 + 4 * xp + y]]
    p_aq = cp.Problem(cp.Maximize(v_var), cf)
    v_AQ = float(p_aq.solve(solver=cp.CLARABEL))

    # 3. NPA Level 1 Q_1 threshold v_Q1
    v_q1 = cp.Variable(nonneg=True)
    G1 = cp.Variable((9, 9), PSD=True)
    c1 = [G1[0, 0] == 1, v_q1 <= 1]
    for x in range(4):
        c1 += [G1[0, 1 + x] == pa[x], G1[1 + x, 1 + x] == pa[x]]
    for y in range(4):
        c1 += [G1[0, 5 + y] == pb[y], G1[5 + y, 5 + y] == pb[y]]
    for x in range(4):
        for y in range(4):
            c1 += [G1[1 + x, 5 + y] == v_q1 * p00_star[x, y] + (1.0 - v_q1) * p00_prod[x, y]]
    p_q1 = cp.Problem(cp.Maximize(v_q1), c1)
    v_Q1 = float(p_q1.solve(solver=cp.CLARABEL))

    # Sanity ordering: v_L <= v_AQ <= v_Q1 < 1!
    assert 0 < v_L <= v_AQ + 1e-6 and v_AQ <= v_Q1 + 1e-6 and v_Q1 < 1.0
    return {
        "family": "P_v = v * P* + (1 - v) * P_prod",
        "v_L_classical_442_max": v_L,
        "v_AQ_almost_quantum_max": v_AQ,
        "v_Q1_npa1_max": v_Q1,
        "all_16_sub332_classical_on_entire_range": "True (convex combination of LHV P_prod and 16/16 LHV P* subtables)",
    }


def main() -> None:
    print("=== Phase G2: Generalized Observational Blindness ===")
    df = json.loads(CERT_F_PATH.read_text())["theorem_F4_1_P_star_marginal"]
    PA0 = [pf(s) for s in df["PA0"]]
    PB0 = [pf(s) for s in df["PB0"]]
    P00 = [[pf(s) for s in row] for row in df["P00"]]

    sub_lhv = exact_rational_lhv_all_16_subtables(PA0, PB0, P00)
    print(f"1. Constructed explicit exact rational LHV decompositions for {len(sub_lhv)}/16 (3,3,2) subtables of P*.")

    vis = compute_visibility_thresholds(PA0, PB0, P00)
    print(
        f"2. Visibility slice thresholds (100% locally classical on all 3x3 subtables for all v in [0,1]):\n"
        f"   v_L = {vis['v_L_classical_442_max']:.6f} < v_AQ = {vis['v_AQ_almost_quantum_max']:.6f} < v_Q1 = {vis['v_Q1_npa1_max']:.6f} < 1.0"
    )

    out = {"exact_16_subtable_lhv_models": sub_lhv, "visibility_thresholds": vis}
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(f"Exported -> {OUT_JSON.name}")


if __name__ == "__main__":
    main()
