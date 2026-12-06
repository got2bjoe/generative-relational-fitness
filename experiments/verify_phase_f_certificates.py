"""Pure-stdlib solver-free verifier for Phase F exact rational certificates.

Imports ONLY Python standard library modules (`json`, `fractions`, `pathlib`,
`sys`) — ZERO third-party dependencies.

Independently checks:
1. Theorem F4.1 (Zero-solver algebraic post-almost-quantum proof of P*):
   - Verifies exact rational P_A(0|x) = 3/4, P_B(0|y) = 1/4, P(1,0|x,y) /
     P(0,0|x,y) orthogonality witnesses across all 6 pairs of Bob inputs and
     P(1,0|0,y) == 0 for all y, giving P_A(0|0) = 1 != 3/4 contradiction in Q~.
   - Verifies all 16 distinct (3,3,2) sub-tables of P* satisfy I_3322 <= 0
     and CHSH in [0, 1].
2. Theorem F4.2 (Exact Rational Tripartite Compositional Obstruction W_{442} = -2/75):
   - Checks exact Farkas dual bounds -6 <= I_4422 <= 1/4 on GW_1^{sim,(4,4,2)}
     (576/576 slacks >= 0 for both max and min duals).
   - Exhaustive check over all 2^{4+4+2} = 1,024 classical tripartite vertices
     confirms 25 * W_{442}(P) in [0, 25] (i.e. W_{442} in [0, 1] on L).
   - Verifies Q** >= 0, exact zero residual across all 4,184 normalization,
     single-twin NS, and Q_AB == Q_C equalities, and exact W_{442}(P**) = -2/75 < 0.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys

CERT_PATH = Path(__file__).resolve().parent / "phase_f_gw1_certificates.json"


def parse_frac(s: str) -> Fraction:
    if "/" in s:
        a, b = s.split("/")
        return Fraction(int(a), int(b))
    return Fraction(int(s), 1)


def verify_f41(f41_data: dict) -> None:
    PA = [parse_frac(s) for s in f41_data["PA0"]]
    PB = [parse_frac(s) for s in f41_data["PB0"]]
    P00 = [[parse_frac(s) for s in row] for row in f41_data["P00"]]
    assert PA == [Fraction(3, 4)] * 4
    assert PB == [Fraction(1, 4)] * 4

    # P(1,0|x,y) = PB[y] - P00[x][y]
    P10 = [[PB[y] - P00[x][y] for y in range(4)] for x in range(4)]
    for y1 in range(4):
        for y2 in range(y1 + 1, 4):
            ok = any(
                (P10[x][y1] == 0 and P00[x][y2] == 0) or (P00[x][y1] == 0 and P10[x][y2] == 0)
                for x in range(4)
            )
            assert ok, f"Missing exact orthogonality witness for B_{y1}, B_{y2}"
    assert all(P10[0][y] == 0 for y in range(4)), "Expected P(1,0|0,y) == 0 for all y"

    # Check all 16 (3,3,2) subtables satisfy I_3322 <= 0 and CHSH <= 2
    subs = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    for xs in subs:
        for ys in subs:
            i_val = -PA[xs[0]] - 2 * PB[ys[0]] - PB[ys[1]] + (
                P00[xs[0]][ys[0]] + P00[xs[0]][ys[1]] + P00[xs[0]][ys[2]]
                + P00[xs[1]][ys[0]] + P00[xs[1]][ys[1]] - P00[xs[1]][ys[2]]
                + P00[xs[2]][ys[0]] - P00[xs[2]][ys[1]]
            )
            assert i_val <= 0
            for x0 in xs:
                for x1 in xs:
                    if x0 == x1:
                        continue
                    for y0 in ys:
                        for y1 in ys:
                            if y0 == y1:
                                continue
                            v_chsh = PA[x0] + PB[y0] - P00[x0][y0] - P00[x0][y1] - P00[x1][y0] + P00[x1][y1]
                            assert Fraction(0) <= v_chsh <= Fraction(1)
    print("[OK] Theorem F4.1 certified (pure stdlib fractions): zero-solver AQ contradiction + 16/16 3x3 subtables classical.")


def verify_f42(f42_farkas: dict, f42_primal: dict) -> None:
    # 1. Dual bounds on GW_1^{sim,(4,4,2)}
    n_vars_bi = f42_farkas["n_vars"]
    A_bi = f42_farkas["A_rows"]
    b_bi = [Fraction(v) for v in f42_farkas["b"]]
    c_bi = [Fraction(v) for v in f42_farkas["c_I4422"]]
    y_max = [Fraction(n, d) for n, d in f42_farkas["y_max_num_den"]]
    y_min = [Fraction(n, d) for n, d in f42_farkas["y_min_num_den"]]

    for label, y_vec, c_obj, expected_b in [
        ("max", y_max, c_bi, Fraction(1, 4)),
        ("min", y_min, [-v for v in c_bi], Fraction(6, 1)),
    ]:
        at_y = [Fraction(0)] * n_vars_bi
        for ri, row in enumerate(A_bi):
            yr = y_vec[ri]
            if yr != 0:
                for col, coeff in row:
                    at_y[col] += Fraction(coeff) * yr
        assert all(at_y[j] >= c_obj[j] for j in range(n_vars_bi)), f"Dual slack failed for {label}"
        assert sum(b_bi[r] * y_vec[r] for r in range(len(b_bi))) == expected_b

    # 2. Exhaustive 1,024-vertex check for 25 * W_{442} in [0, 25]
    m44 = [[1, 1, 1, 1], [1, 1, 1, -1], [1, 1, -1, 0], [1, -1, 0, 0]]
    min_cl, max_cl = 10**9, -10**9
    for mask in range(1024):
        a = [(mask >> i) & 1 for i in range(4)]
        b = [(mask >> (4 + i)) & 1 for i in range(4)]
        c = [(mask >> (8 + i)) & 1 for i in range(2)]
        u0 = 1 - a[3] - b[3] + 2 * a[3] * b[3]
        i4422 = -a[0] - 3 * b[0] - 2 * b[1] - b[2]
        for x in range(4):
            for y in range(4):
                i4422 += m44[x][y] * a[x] * b[y]
        u1_25 = 1 - 4 * i4422
        w_25 = 25 * u0 + 25 * c[0] - 25 * u0 * c[0] - 25 * u0 * c[1] - u1_25 * c[0] + u1_25 * c[1]
        if w_25 < min_cl:
            min_cl = w_25
        if w_25 > max_cl:
            max_cl = w_25
    assert min_cl == 0 and max_cl == 25

    # 3. Exact primal check across all 4,184 equations
    n_vars_tri = f42_primal["n_vars"]
    A_tri = f42_primal["A_rows"]
    b_tri = [Fraction(v) for v in f42_primal["b"]]
    c_25w = [Fraction(v) for v in f42_primal["c_25W_int"]]
    q_tri = [Fraction(n, d) for n, d in f42_primal["q_num_den"]]
    assert len(q_tri) == n_vars_tri
    assert all(v >= 0 for v in q_tri)
    for ri, row in enumerate(A_tri):
        lhs = sum(Fraction(coeff) * q_tri[col] for col, coeff in row)
        assert lhs == b_tri[ri], f"Tripartite equality {ri} mismatch: {lhs} != {b_tri[ri]}"
    w_val = (Fraction(f42_primal["const_25W"]) + sum(c_25w[j] * q_tri[j] for j in range(n_vars_tri))) / 25
    exp_w = Fraction(*f42_primal["certified_W442"])
    assert w_val == exp_w == Fraction(-2, 75)
    print(
        f"[OK] Theorem F4.2 certified (pure stdlib fractions): "
        f"576/576 max & min dual slacks >= 0 (-6 <= I_4422 <= 1/4); "
        f"1,024/1,024 tripartite classical vertices in [0, 1]; "
        f"{len(A_tri)}/{len(A_tri)} equalities == 0; exact W_442(P**) = {w_val} < 0."
    )


def main() -> None:
    if not CERT_PATH.exists():
        print(f"Missing {CERT_PATH}", file=sys.stderr)
        sys.exit(1)
    data = json.loads(CERT_PATH.read_text())
    verify_f41(data["theorem_F4_1_P_star_marginal"])
    verify_f42(data["theorem_F4_2_sim442_farkas"], data["theorem_F4_2_tripartite_primal"])


if __name__ == "__main__":
    main()
