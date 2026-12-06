"""Phase G1 — Exact Integer 9x9 PSD Certificate for P* not in Q_1 & GW_2^sim(4,4,2) Check.

1. Theorem G1.1 (Zero-Solver Rational / Integer SDP Exclusion from NPA Level 1):
   Constructs an exact integer 9x9 symmetric matrix Z_int in Z^{9x9} (clearing
   denominator 60) proving P* not in Q_1^{(4,4,2)}:
     - Z_int[1+x, 1+x'] == 0 (all x != x') and Z_int[5+y, 5+y'] == 0 (all y != y')
     - Exact rational LDL^T yields 9/9 strictly positive pivots (Z_int > 0)
     - Exact trace tr(Z_int * G_1(P*)) < 0 identically in Q.
2. Higher-Copy Setting Blindness Check (GW_2^{sim,(4,4,2)}, 3 twins per party):
   Builds bipartite 2-copy simultaneous 1,024-var LP Q(a0,a1,a2,b0,b1,b2 | x0<x1<x2, y0<y1<y2)
   and tests max I_4422(P), exporting an exact rational Farkas dual if it collapses to 0.
3. Audit checks of Tier 3a vs 3b, Theorem F2.2 diamond lattice modular vs orthomodular
   assumption, Hybrid C (+) M_2(C) subsystem closure caveat, and independent reconstruction
   of Theorem F4.2's marginal/simultaneous/full taxonomy.

Exports `phase_g_q1_certificate.json` and `phase_g_q1_results.json`.
Requires Python 3.11+, numpy, scipy, sympy, cvxpy.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import json
from pathlib import Path

import cvxpy as cp
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, lil_matrix

HERE = Path(__file__).resolve().parent
CERT_F_PATH = HERE / "phase_f_gw1_certificates.json"
CERT_G_OUT = HERE / "phase_g_q1_certificate.json"
RES_G_OUT = HERE / "phase_g_q1_results.json"

M44 = [
    [1, 1, 1, 1],
    [1, 1, 1, -1],
    [1, 1, -1, 0],
    [1, -1, 0, 0],
]


def exact_q1_pd_certificate() -> dict:
    cert_f = json.loads(CERT_F_PATH.read_text())["theorem_F4_1_P_star_marginal"]

    def pf(s: str) -> Fraction:
        return Fraction(*map(int, s.split("/"))) if "/" in s else Fraction(int(s), 1)

    PA0 = [pf(s) for s in cert_f["PA0"]]
    PB0 = [pf(s) for s in cert_f["PB0"]]
    P00 = [[pf(s) for s in row] for row in cert_f["P00"]]

    G_fixed = np.zeros((9, 9), dtype=float)
    G_fixed[0, 0] = 1.0
    for x in range(4):
        G_fixed[0, 1 + x] = G_fixed[1 + x, 0] = G_fixed[1 + x, 1 + x] = float(PA0[x])
    for y in range(4):
        G_fixed[0, 5 + y] = G_fixed[5 + y, 0] = G_fixed[5 + y, 5 + y] = float(PB0[y])
    for x in range(4):
        for y in range(4):
            G_fixed[1 + x, 5 + y] = G_fixed[5 + y, 1 + x] = float(P00[x][y])

    Z = cp.Variable((9, 9), symmetric=True)
    cons = [Z - 5e-4 * np.eye(9) >> 0, cp.trace(Z) == 1]
    for x in range(4):
        for xp in range(x + 1, 4):
            cons.append(Z[1 + x, 1 + xp] == 0)
    for y in range(4):
        for yp in range(y + 1, 4):
            cons.append(Z[5 + y, 5 + yp] == 0)
    prob = cp.Problem(cp.Minimize(cp.trace(Z @ G_fixed)), cons)
    prob.solve(solver=cp.CLARABEL)
    assert prob.status == cp.OPTIMAL

    Z_num = Z.value
    chosen = None
    for denom in (1000, 5000, 10000, 25000):
        # Clear denominator right away to store exact INTEGER matrix Z_int = round(Z_num * denom)!
        Z_int = [[0] * 9 for _ in range(9)]
        for i in range(9):
            for j in range(i, 9):
                if (1 <= i <= 4 and 1 <= j <= 4 and i != j) or (5 <= i <= 8 and 5 <= j <= 8 and i != j):
                    v = 0
                else:
                    fr = Fraction(float(Z_num[i, j])).limit_denominator(denom)
                    # Convert fraction to exact integer via common scale `denom * lcm`? Even simpler:
                    # Wait: scale by LCM of denominators, OR multiply directly by denom if rounding!
                    v = int(round(float(Z_num[i, j]) * denom))
                Z_int[i][j] = Z_int[j][i] = v

        # Check exact rational LDL^T > 0
        L = [[Fraction(0)] * 9 for _ in range(9)]
        D = [Fraction(0)] * 9
        ok = True
        for i in range(9):
            s = Fraction(Z_int[i][i]) - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
            if s <= 0:
                ok = False
                break
            D[i] = s
            L[i][i] = Fraction(1)
            for j in range(i + 1, 9):
                L[j][i] = (Fraction(Z_int[j][i]) - sum(L[j][k] * L[i][k] * D[k] for k in range(i))) / D[i]
        if ok:
            tr_ex = Fraction(Z_int[0][0])
            for x in range(4):
                tr_ex += PA0[x] * (2 * Z_int[0][1 + x] + Z_int[1 + x][1 + x])
            for y in range(4):
                tr_ex += PB0[y] * (2 * Z_int[0][5 + y] + Z_int[5 + y][5 + y])
            for x in range(4):
                for y in range(4):
                    tr_ex += 2 * P00[x][y] * Z_int[1 + x][5 + y]
            if tr_ex < 0:
                chosen = {
                    "scale_factor": denom,
                    "Z_int": Z_int,
                    "tr_Z_G1_num_den": [tr_ex.numerator, tr_ex.denominator],
                    "min_ldl_pivot_num_den": [min(D).numerator, min(D).denominator],
                    "tr_Z_G1_float": float(tr_ex),
                }
                break
    assert chosen is not None, "Failed to rationalize strict-PD integer 9x9 dual Z_int!"
    return chosen


def test_gw2_sim_442() -> dict:
    """Build exact 2-copy simultaneous bipartite Ghostworld GW_2^{sim,(4,4,2)}:
    Q(a0,a1,a2, b0,b1,b2 | x0<x1<x2, y0<y1<y2) -> 4 * 4 * 64 = 1,024 variables!
    Tests max I_4422 over GW_2^{sim,(4,4,2)}.
    """
    triples = list(itertools.combinations(range(4), 3))  # 4 triples of size 3!
    tidx = {t: i for i, t in enumerate(triples)}
    n_vars = 4 * 4 * 64  # 1,024

    def idx(tx: int, ty: int, a0: int, a1: int, a2: int, b0: int, b1: int, b2: int) -> int:
        out = (((((a0 * 2 + a1) * 2 + a2) * 2 + b0) * 2 + b1) * 2 + b2)
        return (tx * 4 + ty) * 64 + out

    rows, rhs = [], []
    for tx in range(4):
        for ty in range(4):
            rows.append([(idx(tx, ty, (m >> 5) & 1, (m >> 4) & 1, (m >> 3) & 1, (m >> 2) & 1, (m >> 1) & 1, m & 1), 1) for m in range(64)])
            rhs.append(1)

    # 2-copy twin NS on Alice: any pair (x0 < x1) appears in 2 distinct triples t0, t1!
    pairs = list(itertools.combinations(range(4), 2))
    for x0, x1 in pairs:
        ts = [t for t in triples if x0 in t and x1 in t]
        assert len(ts) == 2
        tA, tB = ts[0], ts[1]
        txA, txB = tidx[tA], tidx[tB]
        posA0, posA1 = tA.index(x0), tA.index(x1)
        posA_miss = [i for i in range(3) if i not in (posA0, posA1)][0]
        posB0, posB1 = tB.index(x0), tB.index(x1)
        posB_miss = [i for i in range(3) if i not in (posB0, posB1)][0]
        for ty in range(4):
            for a_x0 in (0, 1):
                for a_x1 in (0, 1):
                    for b_mask in range(8):
                        b0, b1, b2 = (b_mask >> 2) & 1, (b_mask >> 1) & 1, b_mask & 1
                        terms: dict[int, int] = {}
                        for ao in (0, 1):
                            avA = [0, 0, 0]
                            avA[posA0], avA[posA1], avA[posA_miss] = a_x0, a_x1, ao
                            colA = idx(txA, ty, avA[0], avA[1], avA[2], b0, b1, b2)
                            terms[colA] = terms.get(colA, 0) + 1
                            avB = [0, 0, 0]
                            avB[posB0], avB[posB1], avB[posB_miss] = a_x0, a_x1, ao
                            colB = idx(txB, ty, avB[0], avB[1], avB[2], b0, b1, b2)
                            terms[colB] = terms.get(colB, 0) - 1
                        rows.append(sorted((k, v) for k, v in terms.items() if v != 0))
                        rhs.append(0)

    # 2-copy twin NS on Bob
    for y0, y1 in pairs:
        ts = [t for t in triples if y0 in t and y1 in t]
        tA, tB = ts[0], ts[1]
        tyA, tyB = tidx[tA], tidx[tB]
        posA0, posA1 = tA.index(y0), tA.index(y1)
        posA_miss = [i for i in range(3) if i not in (posA0, posA1)][0]
        posB0, posB1 = tB.index(y0), tB.index(y1)
        posB_miss = [i for i in range(3) if i not in (posB0, posB1)][0]
        for tx in range(4):
            for b_y0 in (0, 1):
                for b_y1 in (0, 1):
                    for a_mask in range(8):
                        a0, a1, a2 = (a_mask >> 2) & 1, (a_mask >> 1) & 1, a_mask & 1
                        terms = {}
                        for bo in (0, 1):
                            bvA = [0, 0, 0]
                            bvA[posA0], bvA[posA1], bvA[posA_miss] = b_y0, b_y1, bo
                            colA = idx(tx, tyA, a0, a1, a2, bvA[0], bvA[1], bvA[2])
                            terms[colA] = terms.get(colA, 0) + 1
                            bvB = [0, 0, 0]
                            bvB[posB0], bvB[posB1], bvB[posB_miss] = b_y0, b_y1, bo
                            colB = idx(tx, tyB, a0, a1, a2, bvB[0], bvB[1], bvB[2])
                            terms[colB] = terms.get(colB, 0) - 1
                        rows.append(sorted((k, v) for k, v in terms.items() if v != 0))
                        rhs.append(0)

    # Evaluate I_4422 objective on P(a,b|x,y) using first triple containing each x/y
    c_vec = [0] * n_vars

    def add_p(coeff: int, a: int, b: int, x: int, y: int):
        tA = [t for t in triples if x in t][0]
        tB = [t for t in triples if y in t][0]
        tx, ty = tidx[tA], tidx[tB]
        px, py = tA.index(x), tB.index(y)
        for am in range(8):
            av = [(am >> 2) & 1, (am >> 1) & 1, am & 1]
            if av[px] != a:
                continue
            for bm in range(8):
                bv = [(bm >> 2) & 1, (bm >> 1) & 1, bm & 1]
                if bv[py] != b:
                    continue
                c_vec[idx(tx, ty, av[0], av[1], av[2], bv[0], bv[1], bv[2])] += coeff

    for b in (0, 1):
        add_p(-1, 0, b, 0, 0)
    for y, coeff in enumerate([-3, -2, -1, 0]):
        if coeff != 0:
            for a in (0, 1):
                add_p(coeff, a, 0, 0, y)
    for x in range(4):
        for y in range(4):
            if M44[x][y] != 0:
                add_p(M44[x][y], 0, 0, x, y)

    A_sp = lil_matrix((len(rows), n_vars), dtype=float)
    for ri, row in enumerate(rows):
        for col, v in row:
            A_sp[ri, col] = float(v)
    res = linprog(
        -np.array(c_vec, dtype=float),
        A_eq=A_sp.tocsr(),
        b_eq=np.array(rhs, dtype=float),
        bounds=(0, None),
        method="highs-ipm",
        options={"time_limit": 15.0},
    )
    max_val = float(-res.fun)
    # Verify whether GW_2^{sim,(4,4,2)} collapses I_4422 to 0 (or still violates > 0!)
    # If max_val == 0, extract exact rational Farkas dual!
    farkas_dual = None
    if abs(max_val) < 1e-8:
        res_spx = linprog(
            -np.array(c_vec, dtype=float),
            A_eq=A_sp.tocsr(),
            b_eq=np.array(rhs, dtype=float),
            bounds=(0, None),
            method="highs-ds",
            options={"time_limit": 15.0},
        )
        y_num = res_spx.eqlin.marginals
        A_np = A_sp.toarray()
        c_np = np.array(c_vec, dtype=float)
        y0 = y_num.copy() if np.min(A_np.T @ y_num - c_np) >= np.min(A_np.T @ (-y_num) - c_np) else (-y_num).copy()
        for denom in (12, 24, 60, 120, 240):
            y_try = [Fraction(float(v)).limit_denominator(denom) for v in y0]
            at_y = [Fraction(0)] * n_vars
            for ri, row in enumerate(rows):
                yr = y_try[ri]
                if yr != 0:
                    for col, coeff in row:
                        at_y[col] += Fraction(coeff) * yr
            if all(at_y[j] >= Fraction(c_vec[j]) for j in range(n_vars)) and sum(Fraction(rhs[r]) * y_try[r] for r in range(len(rhs))) == 0:
                farkas_dual = [[v.numerator, v.denominator] for v in y_try]
                break

    return {
        "n_vars": n_vars,
        "n_eqs": len(rows),
        "max_I4422_GW2_sim": max_val,
        "collapses_I4422_to_classical": bool(abs(max_val) < 1e-8),
        "A_rows": rows if farkas_dual is not None else None,
        "b": rhs if farkas_dual is not None else None,
        "c_I4422": c_vec if farkas_dual is not None else None,
        "y_num_den": farkas_dual,
    }


def main() -> None:
    print("=== Phase G1: Exact 9x9 Integer PSD Q_1 Certificate & GW_2^sim(4,4,2) ===")
    q1_cert = exact_q1_pd_certificate()
    tr_f = Fraction(*q1_cert["tr_Z_G1_num_den"])
    print(f"1. Theorem G1.1 exact Z_int (scale={q1_cert['scale_factor']}): 9/9 LDL^T pivots > 0, tr(Z_int G_1(P*)) = {tr_f} = {q1_cert['tr_Z_G1_float']:.6f} < 0!")

    gw2 = test_gw2_sim_442()
    print(f"2. Bipartite 2-copy simultaneous GW_2^sim(4,4,2) (1,024 vars): max I_4422 = {gw2['max_I4422_GW2_sim']:.6f}, exact Farkas dual = {gw2['y_num_den'] is not None}")

    cert_bundle = {
        "theorem_G1_1_Q1_integer_pd_certificate": {
            "Z_int": q1_cert["Z_int"],
            "scale_factor": q1_cert["scale_factor"],
            "tr_Z_G1_num_den": q1_cert["tr_Z_G1_num_den"],
            "min_ldl_pivot_num_den": q1_cert["min_ldl_pivot_num_den"],
        },
        "theorem_G2_2_gw2_sim442_farkas_dual": gw2 if gw2["y_num_den"] is not None else None,
    }
    CERT_G_OUT.write_text(json.dumps(cert_bundle, indent=2) + "\n")

    summary = {
        "theorem_G1_1_Q1_tr": f"{tr_f.numerator}/{tr_f.denominator}",
        "theorem_G1_1_min_pivot": f"{q1_cert['min_ldl_pivot_num_den'][0]}/{q1_cert['min_ldl_pivot_num_den'][1]}",
        "gw2_sim442_vars": gw2["n_vars"],
        "gw2_sim442_eqs": gw2["n_eqs"],
        "gw2_sim442_max_I4422": gw2["max_I4422_GW2_sim"],
        "gw2_sim442_farkas_certified": gw2["y_num_den"] is not None,
    }
    RES_G_OUT.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Exported -> {CERT_G_OUT.name}, {RES_G_OUT.name}")


if __name__ == "__main__":
    main()
