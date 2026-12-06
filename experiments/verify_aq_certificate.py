"""Solver-Free Exact Rational Verifier for Q~ \\ Q_2 Separation.

Independently checks `experiments/aq_exact_certificate.json` using ONLY Python
standard library and SymPy exact Rational arithmetic (no CVXPY, no SciPy, no
NumPy, no floating-point optimization).

Verifies:
1. Primal certificate Gamma^{(1+AB)}(y_rat) is symmetric, strictly positive definite
   via exact rational LDL^T decomposition, all 16 probabilities > 0, exact
   nonsignalling == 0, and achieves exact rational witness value L_cert.
2. Dual certificate (Z_rat, lambda_rat) has Z_rat symmetric and strictly positive
   definite via exact rational LDL^T, lambda_rat >= 0, all 30 dual equality
   residuals == 0 identically, and upper bound U_cert = Tr(Z_rat F_0) + lambda^T b.
3. Strict rational separation: L_cert > U_cert in Q, proving P_cert in Q~ \\ Q_2
   (and hence P_cert in Q~ \\ Q) without trusting any numerical SDP solver.
"""

from __future__ import annotations

import itertools
import json
from fractions import Fraction
from pathlib import Path

import sympy as sp

CERT_PATH = Path(__file__).resolve().parent / "aq_exact_certificate.json"


def _collapse(tup: tuple[int, ...]) -> tuple[int, ...]:
    out: list[int] = []
    for x in tup:
        if not out or out[-1] != x:
            out.append(x)
    return tuple(out)


def _mul(w1: tuple[tuple[int, ...], tuple[int, ...]], w2: tuple[tuple[int, ...], tuple[int, ...]]):
    return (_collapse(w1[0] + w2[0]), _collapse(w1[1] + w2[1]))


def _dag(w: tuple[tuple[int, ...], tuple[int, ...]]):
    return (w[0][::-1], w[1][::-1])


def _canon(w: tuple[tuple[int, ...], tuple[int, ...]]):
    return min(w, _dag(w))


def build_algebra(level: str, witness_coeffs: list[int]):
    ident = ((), ())
    a0, a1 = ((0,), ()), ((1,), ())
    b0, b1 = ((), (0,)), ((), (1,))
    s1 = [ident, a0, a1, b0, b1]
    s1ab = s1 + [_mul(a, b) for a in (a0, a1) for b in (b0, b1)]
    if level == "1+AB":
        basis = s1ab
    elif level == "2":
        basis = s1ab + [_mul(a0, a1), _mul(a1, a0), _mul(b0, b1), _mul(b1, b0)]
    else:
        raise ValueError(level)

    n = len(basis)
    monomials: dict = {}
    pair_word = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            w = _canon(_mul(_dag(basis[i]), basis[j]))
            if w not in monomials:
                monomials[w] = len(monomials)
            pair_word[i][j] = pair_word[j][i] = w

    free_words = [w for w in monomials if w != ident]
    w2k = {w: k for k, w in enumerate(free_words)}
    m = len(free_words)

    f0 = sp.zeros(n, n)
    fk = [sp.zeros(n, n) for _ in range(m)]
    for i in range(n):
        for j in range(n):
            w = pair_word[i][j]
            if w == ident:
                f0[i, j] = 1
            else:
                fk[w2k[w]][i, j] = 1

    a_rows: list[list[sp.Rational]] = []
    b_vals: list[sp.Rational] = []
    for x, yi, a, b in itertools.product((0, 1), repeat=4):
        row = [sp.Integer(0)] * m
        ix, iy, ixy = w2k[((x,), ())], w2k[((), (yi,))], w2k[((x,), (yi,))]
        if (a, b) == (0, 0):
            b0_val = sp.Integer(0)
            row[ixy] = sp.Integer(-1)
        elif (a, b) == (0, 1):
            b0_val = sp.Integer(0)
            row[ix] = sp.Integer(-1)
            row[ixy] = sp.Integer(1)
        elif (a, b) == (1, 0):
            b0_val = sp.Integer(0)
            row[iy] = sp.Integer(-1)
            row[ixy] = sp.Integer(1)
        else:
            b0_val = sp.Integer(1)
            row[ix] = sp.Integer(1)
            row[iy] = sp.Integer(1)
            row[ixy] = sp.Integer(-1)
        a_rows.append(row)
        b_vals.append(b0_val)

    c_ext = [sp.Integer(0)] * m
    cg_words = [
        ((0,), ()),
        ((1,), ()),
        ((), (0,)),
        ((), (1,)),
        ((0,), (0,)),
        ((0,), (1,)),
        ((1,), (0,)),
        ((1,), (1,)),
    ]
    for coeff, w in zip(witness_coeffs, cg_words):
        c_ext[w2k[w]] = sp.Integer(coeff)

    return n, m, w2k, f0, fk, a_rows, b_vals, c_ext


def _rat(s: str) -> sp.Rational:
    f = Fraction(s)
    return sp.Rational(f.numerator, f.denominator)


def main() -> None:
    cert = json.loads(CERT_PATH.read_text())
    w_coeffs = [int(v) for v in cert["witness_coefficients_cg"]]

    # --- 1. Exact Primal Q^{1+AB} Verification ---
    n1, m1, w2k1, f0_1, fk_1, a1, b1, c1 = build_algebra("1+AB", w_coeffs)
    y_rat = [_rat(s) for s in cert["primal_y_rat"]]
    assert len(y_rat) == m1

    gamma1 = f0_1.copy()
    for k in range(m1):
        gamma1 += y_rat[k] * fk_1[k]
    assert gamma1 == gamma1.T, "Primal moment matrix is not symmetric"

    _, dp = gamma1.LDLdecomposition()
    dp_diag = [dp[i, i] for i in range(n1)]
    assert all(d > 0 for d in dp_diag), "Primal LDL^T pivots are not strictly positive"

    probs = {}
    idx = 0
    for x, yi, a, b in itertools.product((0, 1), repeat=4):
        val = b1[idx] - sum(a1[idx][k] * y_rat[k] for k in range(m1))
        assert val > 0, f"Non-positive probability at {(a, b, x, yi)}: {val}"
        probs[(a, b, x, yi)] = val
        idx += 1

    # Exact normalization and nonsignalling == 0
    for x, yi in itertools.product((0, 1), repeat=2):
        assert sum(probs[(a, b, x, yi)] for a in (0, 1) for b in (0, 1)) == sp.Integer(1)
    for x, a in itertools.product((0, 1), repeat=2):
        assert sum(probs[(a, b, x, 0)] for b in (0, 1)) == sum(probs[(a, b, x, 1)] for b in (0, 1))
    for yi, b in itertools.product((0, 1), repeat=2):
        assert sum(probs[(a, b, 0, yi)] for a in (0, 1)) == sum(probs[(a, b, 1, yi)] for a in (0, 1))

    l_cert = sum(c1[k] * y_rat[k] for k in range(m1))
    assert l_cert == _rat(cert["L_cert_rat"])

    # --- 2. Exact Dual Q_2 Verification ---
    n2, m2, _, f0_2, fk_2, a2, b2, c2 = build_algebra("2", w_coeffs)
    z_rat = sp.Matrix([[_rat(cell) for cell in row] for row in cert["dual_Z_rat"]])
    lam_rat = [_rat(s) for s in cert["dual_lambda_rat"]]
    assert z_rat.shape == (n2, n2) and len(lam_rat) == 16
    assert z_rat == z_rat.T, "Dual matrix Z is not symmetric"
    assert all(lv >= 0 for lv in lam_rat), "Dual multiplier lambda < 0"

    _, dd = z_rat.LDLdecomposition()
    dd_diag = [dd[i, i] for i in range(n2)]
    assert all(d > 0 for d in dd_diag), "Dual LDL^T pivots are not strictly positive"

    for k in range(m2):
        lhs = sum(
            z_rat[i, j] * fk_2[k][i, j] for i in range(n2) for j in range(n2)
        ) - sum(lam_rat[r] * a2[r][k] for r in range(16))
        assert lhs == -c2[k], f"Dual equality {k} failed: {lhs} != {-c2[k]}"

    u_cert = sum(
        z_rat[i, j] * f0_2[i, j] for i in range(n2) for j in range(n2)
    ) + sum(lam_rat[r] * b2[r] for r in range(16))
    assert u_cert == _rat(cert["U_cert_rat"])

    # --- 3. Strict Weak-Duality Separation ---
    gap = l_cert - u_cert
    assert gap > 0, f"No strict separation: L_cert={l_cert}, U_cert={u_cert}"
    assert gap == _rat(cert["exact_gap_rat"])

    print("SOLVER-FREE EXACT RATIONAL VERIFICATION: PASS")
    print(f"  Primal Q^(1+AB) LDL^T pivots (>0): {len(dp_diag)}/{n1}, min={float(min(dp_diag)):.3e}")
    print(f"  Dual   Q_2      LDL^T pivots (>0): {len(dd_diag)}/{n2}, min={float(min(dd_diag)):.3e}")
    print(f"  Dual equality residuals == 0     : {m2}/{m2}")
    print(f"  Exact L_cert (Q^(1+AB))          : {float(l_cert):.10f}")
    print(f"  Exact U_cert (Q_2 upper bound)   : {float(u_cert):.10f}")
    print(f"  Exact gap (L_cert - U_cert > 0)  : {float(gap):.10f}")


if __name__ == "__main__":
    main()
