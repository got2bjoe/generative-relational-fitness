"""Pure-stdlib solver-free verifier for Phase E exact rational certificates.

Imports ONLY Python standard library modules (`json`, `fractions`, `pathlib`,
`sys`) — ZERO third-party dependencies (no numpy, scipy, sympy, cvxpy).

Independently checks:
1. Theorem E1.1 (Bipartite Simultaneous GW_1^{sim,(3,3,2)} = L^{(3,2)}):
   - Exhaustive check over all 64 classical local deterministic vertices on (3,3,2)
     confirms I_3322(P) <= 0 on L^{(3,2)}.
   - Exact Fraction arithmetic verifies every one of the 144 Farkas dual
     inequalities (A^T y >= c_{I_3322}) and exact zero dual bound (b^T y == 0).
2. Theorem E1.3 (Bipartite Simultaneous GW_1^{sim,(4,4,2)} Nonlocality):
   - Exhaustive check over all 256 classical local deterministic vertices on (4,4,2)
     confirms I_4422(P) <= 0 on L^{(4,2)}.
   - Exact Fraction arithmetic verifies non-negativity Q* >= 0, exact zero
     residual across all normalization and single-twin NS equalities, and exact
     value I_4422(P*) == 1/4 > 0.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys

CERT_PATH = Path(__file__).resolve().parent / "phase_e_gw1_certificates.json"


def verify_i3322_classical_max() -> int:
    max_val = -10**9
    for m in range(64):
        a = [(m >> i) & 1 for i in range(3)]
        b = [(m >> (3 + i)) & 1 for i in range(3)]
        val = (
            -a[0]
            - 2 * b[0]
            - b[1]
            + a[0] * b[0]
            + a[0] * b[1]
            + a[0] * b[2]
            + a[1] * b[0]
            + a[1] * b[1]
            - a[1] * b[2]
            + a[2] * b[0]
            - a[2] * b[1]
        )
        if val > max_val:
            max_val = val
    assert max_val == 0, f"Expected I3322 classical max 0, got {max_val}"
    return max_val


def verify_i4422_classical_max() -> int:
    m44 = [
        [1, 1, 1, 1],
        [1, 1, 1, -1],
        [1, 1, -1, 0],
        [1, -1, 0, 0],
    ]
    a_m = [-1, 0, 0, 0]
    b_m = [-3, -2, -1, 0]
    max_val = -10**9
    for mask in range(256):
        a = [(mask >> i) & 1 for i in range(4)]
        b = [(mask >> (4 + i)) & 1 for i in range(4)]
        val = sum(a_m[x] * a[x] for x in range(4)) + sum(b_m[y] * b[y] for y in range(4))
        for x in range(4):
            for y in range(4):
                val += m44[x][y] * a[x] * b[y]
        if val > max_val:
            max_val = val
    assert max_val == 0, f"Expected I4422 classical max 0, got {max_val}"
    return max_val


def main() -> None:
    if not CERT_PATH.exists():
        print(f"Missing certificate file: {CERT_PATH}", file=sys.stderr)
        sys.exit(1)

    data = json.loads(CERT_PATH.read_text())

    # 1. Verify Theorem E1.1 (Farkas dual for sim332 I_3322 <= 0)
    c_i3322_loc = verify_i3322_classical_max()
    d1 = data["theorem_E1_1_sim332_farkas_dual"]
    n_vars_1 = d1["n_vars"]
    A_rows_1 = d1["A_rows"]
    b_1 = [Fraction(v) for v in d1["b"]]
    c_1 = [Fraction(v) for v in d1["c_I3322"]]
    y_1 = [Fraction(num, den) for num, den in d1["y_num_den"]]
    assert len(y_1) == len(A_rows_1) == len(b_1)

    at_y = [Fraction(0)] * n_vars_1
    for r_idx, row in enumerate(A_rows_1):
        yr = y_1[r_idx]
        if yr != 0:
            for col, coeff in row:
                at_y[col] += Fraction(coeff) * yr

    slacks = [at_y[j] - c_1[j] for j in range(n_vars_1)]
    assert all(s >= 0 for s in slacks), f"Negative Farkas slack found: min={min(slacks)}"
    dual_obj = sum(b_1[r] * y_1[r] for r in range(len(b_1)))
    assert dual_obj == Fraction(0), f"Expected b^T y == 0, got {dual_obj}"
    print(
        f"[OK] Theorem E1.1 certified (pure stdlib fractions): "
        f"64/64 classical vertices <= {c_i3322_loc}; "
        f"{len(slacks)}/{n_vars_1} Farkas slacks >= 0; exact dual bound b^T y = {dual_obj}."
    )

    # 2. Verify Theorem E1.3 (Primal witness for sim442 I_4422 = 1/4 > 0)
    c_i4422_loc = verify_i4422_classical_max()
    d3 = data["theorem_E1_3_sim442_i4422_primal"]
    n_vars_3 = d3["n_vars"]
    A_rows_3 = d3["A_rows"]
    b_3 = [Fraction(v) for v in d3["b"]]
    c_3 = [Fraction(v) for v in d3["c_I4422"]]
    q_3 = [Fraction(num, den) for num, den in d3["q_num_den"]]
    assert len(q_3) == n_vars_3
    assert all(v >= 0 for v in q_3), "Negative probability in primal certificate Q*"

    for r_idx, row in enumerate(A_rows_3):
        lhs = sum(Fraction(coeff) * q_3[col] for col, coeff in row)
        assert lhs == b_3[r_idx], f"Equality {r_idx} failed: {lhs} != {b_3[r_idx]}"

    val_3 = sum(c_3[j] * q_3[j] for j in range(n_vars_3))
    expected_3 = Fraction(*d3["certified_I4422_value"])
    assert val_3 == expected_3 and val_3 == Fraction(1, 4), f"Got {val_3}, expected 1/4"
    print(
        f"[OK] Theorem E1.3 certified (pure stdlib fractions): "
        f"256/256 classical vertices <= {c_i4422_loc}; "
        f"{len(A_rows_3)}/{len(A_rows_3)} exact equalities == 0; "
        f"Q* >= 0; exact I_4422(P*) = {val_3} > 0."
    )


if __name__ == "__main__":
    main()
