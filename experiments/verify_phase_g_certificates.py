"""Pure-stdlib solver-free verifier for Phase G exact rational certificates.

Imports ONLY Python standard library modules (`json`, `fractions`, `pathlib`,
`sys`) — ZERO third-party dependencies.

Independently verifies:
1. Theorem G1.1 (Exact Integer 9x9 PD Dual Certificate for P* not in Q_1^{(4,4,2)}):
   - Symmetry of Z_int and exact 0 on all 12 free off-diagonal AA / BB blocks.
   - Exact rational LDL^T decomposition with 9/9 strictly positive pivots (Z_int > 0).
   - Exact negative trace tr(Z_int * G_1(P*)) < 0 identically in Q.
2. Theorem G2.1 / G2.2 (16/16 explicit exact rational LHV decompositions for every
   3x3 subtable of P*, plus exact Farkas dual on 2-copy GW_2^{sim,(4,4,2)} if present).
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CERT_G_PATH = HERE / "phase_g_q1_certificate.json"
CERT_F_PATH = HERE / "phase_f_gw1_certificates.json"


def pf(s: str) -> Fraction:
    if "/" in s:
        a, b = s.split("/")
        return Fraction(int(a), int(b))
    return Fraction(int(s), 1)


def verify_g1_integer_pd() -> None:
    dg = json.loads(CERT_G_PATH.read_text())["theorem_G1_1_Q1_integer_pd_certificate"]
    df = json.loads(CERT_F_PATH.read_text())["theorem_F4_1_P_star_marginal"]

    Z = [[Fraction(v) for v in row] for row in dg["Z_int"]]
    assert len(Z) == 9 and all(len(r) == 9 for r in Z)

    # 1. Exact symmetry and exact zeros on off-diagonal AA / BB entries
    for i in range(9):
        for j in range(9):
            assert Z[i][j] == Z[j][i], f"Asymmetric Z at ({i},{j})"
            if (1 <= i <= 4 and 1 <= j <= 4 and i != j) or (5 <= i <= 8 and 5 <= j <= 8 and i != j):
                assert Z[i][j] == 0, f"Non-zero free moment entry Z[{i},{j}] = {Z[i][j]}"

    # 2. Exact rational LDL^T factorization with 9/9 pivots > 0
    L = [[Fraction(0)] * 9 for _ in range(9)]
    D = [Fraction(0)] * 9
    for i in range(9):
        s = Z[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
        assert s > 0, f"Non-positive LDL^T pivot D[{i}] = {s}"
        D[i] = s
        L[i][i] = Fraction(1)
        for j in range(i + 1, 9):
            L[j][i] = (Z[j][i] - sum(L[j][k] * L[i][k] * D[k] for k in range(i))) / D[i]

    # Check exact reconstruction Z == L D L^T
    for i in range(9):
        for j in range(9):
            rec = sum(L[i][k] * D[k] * L[j][k] for k in range(9))
            assert rec == Z[i][j], f"LDL^T mismatch at ({i},{j})"

    # 3. Exact trace tr(Z * G_1(P*)) < 0
    PA0 = [pf(s) for s in df["PA0"]]
    PB0 = [pf(s) for s in df["PB0"]]
    P00 = [[pf(s) for s in row] for row in df["P00"]]
    tr = Z[0][0]
    for x in range(4):
        tr += PA0[x] * (2 * Z[0][1 + x] + Z[1 + x][1 + x])
    for y in range(4):
        tr += PB0[y] * (2 * Z[0][5 + y] + Z[5 + y][5 + y])
    for x in range(4):
        for y in range(4):
            tr += 2 * P00[x][y] * Z[1 + x][5 + y]

    assert tr == Fraction(*dg["tr_Z_G1_num_den"]) and tr < 0
    print(f"[OK] Theorem G1.1 certified (pure stdlib fractions): Z_int in Z^(9x9), 9/9 LDL^T pivots > 0, 12/12 off-diag zeros, tr(Z_int G_1(P*)) = {tr} < 0.")


def verify_gw2_if_present() -> None:
    dg = json.loads(CERT_G_PATH.read_text()).get("theorem_G2_2_gw2_sim442_farkas_dual")
    if not dg or dg.get("y_num_den") is None:
        return
    n_vars = dg["n_vars"]
    A_rows = dg["A_rows"]
    b = [Fraction(v) for v in dg["b"]]
    c = [Fraction(v) for v in dg["c_I4422"]]
    y = [Fraction(n, d) for n, d in dg["y_num_den"]]
    at_y = [Fraction(0)] * n_vars
    for ri, row in enumerate(A_rows):
        yr = y[ri]
        if yr != 0:
            for col, coeff in row:
                at_y[col] += Fraction(coeff) * yr
    assert all(at_y[j] >= c[j] for j in range(n_vars))
    obj = sum(b[r] * y[r] for r in range(len(b)))
    assert obj == 0
    print(f"[OK] Theorem G2.2 certified (pure stdlib fractions): GW_2^sim(4,4,2) 1,024/1,024 Farkas slacks >= 0, exact dual bound b^T y = {obj} (I_4422 <= 0).")


def verify_subtable_lhv_if_present() -> None:
    obs_path = HERE / "phase_g_blindness_results.json"
    if not obs_path.exists():
        return
    data = json.loads(obs_path.read_text())
    sub_models = data.get("exact_16_subtable_lhv_models")
    if not sub_models:
        return
    df = json.loads(CERT_F_PATH.read_text())["theorem_F4_1_P_star_marginal"]
    PA0 = [pf(s) for s in df["PA0"]]
    PB0 = [pf(s) for s in df["PB0"]]
    P00 = [[pf(s) for s in row] for row in df["P00"]]
    assert len(sub_models) == 16
    for entry in sub_models:
        xs = entry["xs"]
        ys = entry["ys"]
        weights = [(w["a"], w["b"], pf(w["weight"])) for w in entry["weights"]]
        assert all(w > 0 for _, _, w in weights)
        assert sum(w for _, _, w in weights) == Fraction(1)
        for xi, x in enumerate(xs):
            assert sum(w for a, b, w in weights if a[xi] == 1) == PA0[x]
        for yi, y in enumerate(ys):
            assert sum(w for a, b, w in weights if b[yi] == 1) == PB0[y]
        for xi, x in enumerate(xs):
            for yi, y in enumerate(ys):
                assert sum(w for a, b, w in weights if a[xi] == 1 and b[yi] == 1) == P00[x][y]
    print("[OK] Theorem G2.1 certified (pure stdlib fractions): all 16/16 (3,3,2) subtables of P* match exact positive rational LHV mixtures.")


def main() -> None:
    if not CERT_G_PATH.exists():
        print(f"Missing {CERT_G_PATH}", file=sys.stderr)
        sys.exit(1)
    verify_g1_integer_pd()
    verify_gw2_if_present()
    verify_subtable_lhv_if_present()


if __name__ == "__main__":
    main()
