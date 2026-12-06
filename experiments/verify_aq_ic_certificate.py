"""Solver-Free Exact Rational & Interval Verifier for (Q~ \\ Q_2) intersect IC_inf^{A->B}.

Independently checks `experiments/aq_ic_certificate.json` and the dual bound in
`experiments/aq_exact_certificate.json` using ONLY Python standard library,
SymPy exact Rational arithmetic, and `mpmath.iv` rigorous interval arithmetic
(no CVXPY, no SciPy, no NumPy, no floating-point optimization).

Verifies:
1. Primal certificate Gamma^{(1+AB)}(y_{AQ-IC}) in Q^{9x9} is symmetric and
   strictly positive definite via exact rational LDL^T decomposition (9/9 pivots
   > 0), all 16 probabilities > 0, exact nonsignalling == 0, and achieves exact
   rational swapped witness value W_swap(P_{AQ-IC}).
2. Dual certificate (Z_cert, lambda_cert) in Q_2 (from aq_exact_certificate.json)
   has Z_cert strictly positive definite via exact rational LDL^T (13/13 pivots
   > 0), lambda_cert >= 0, all 30 dual equality residuals == 0 identically, and
   upper bound U_cert >= max_{P in Q_2} W_swap(P) by A <-> B symmetry of Q_2.
3. Strict rational separation: W_swap(P_{AQ-IC}) - U_cert > 0 in Q.
4. Rigorous `mpmath.iv` interval-arithmetic proof of the Pompili-Weilenmann
   (2026, arXiv:2610.06604, Theorem 1 & Theorem 2) contraction criterion in the
   A -> B direction: for both Alice inputs x in {0, 1}, the certified upper
   endpoint satisfies bar{eta}_{x,0} + bar{eta}_{x,1} < 1, proving P_{AQ-IC}
   satisfies Information Causality for all finite database lengths n and
   arbitrary multi-copy A -> B adaptive protocols.
"""

from __future__ import annotations

import itertools
import json
from fractions import Fraction
from pathlib import Path

from mpmath import iv
import sympy as sp

HERE = Path(__file__).resolve().parent
CERT_A_PATH = HERE / "aq_exact_certificate.json"
CERT_C_PATH = HERE / "aq_ic_certificate.json"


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


def _frac_to_iv(q: sp.Rational):
    return iv.mpf(int(q.p)) / iv.mpf(int(q.q))


def _kl_bin_iv(q_val, p_val):
    """Rigorous interval binary KL divergence D_KL([q, 1-q] || [p, 1-p])."""
    one = iv.mpf(1)
    # Note: q_val is scalar mpf interval (point or narrow); handle boundary q==0 or q==1 cleanly
    val = iv.mpf(0)
    if float(q_val.b) > 0.0:
        if float(q_val.a) == 0.0 and float(q_val.b) == 0.0:
            pass
        else:
            val += q_val * iv.log(q_val / p_val)
    if float(q_val.a) < 1.0:
        omq = one - q_val
        if float(omq.a) == 0.0 and float(omq.b) == 0.0:
            pass
        else:
            val += omq * iv.log(omq / (one - p_val))
    return val


    # Compute center interval Lagrange bound + exact boundary-point upper bound in O(1),
    # then scan away from p0 on a fast geometric mesh with r = 1.0004 only over active regions.
def certified_eta_kl_interval(a_iv, b_iv, p0_iv) -> float:
    """Rigorous interval-arithmetic upper bound on eta_KL(W, p0) over all w in [0, 1].

    Uses exact convexity + monotonicity of f(w) = D_KL(a*w + b*(1-w) || wp0)
    and g(w) = D_KL(w || p0) away from p0, and the exact Lagrange second-derivative
    remainder on [p0 - h, p0 + h].
    """
    return _certified_eta_fast(a_iv, b_iv, p0_iv, h_str="1e-5", r_str="1.01", fine_n=25)


def _certified_eta_fast(a_iv, b_iv, p0_iv, h_str: str = "1e-5", r_str: str = "1.01", fine_n: int = 25) -> float:
    one = iv.mpf(1)
    wp0_iv = a_iv * p0_iv + b_iv * (one - p0_iv)
    assert float(p0_iv.a) > 0.0 and float(p0_iv.b) < 1.0
    assert float(wp0_iv.a) > 0.0 and float(wp0_iv.b) < 1.0

    # Use point scalars via rational endpoints or high-precision intervals for grid nodes
    h = iv.mpf(h_str)
    r = iv.mpf(r_str)
    lo_in = p0_iv - h
    hi_in = p0_iv + h
    assert float(lo_in.a) > 0.0 and float(hi_in.b) < 1.0

    # 1. Center interval [lo_in, hi_in]: exact Lagrange remainder of f(w)/g(w)
    # Max of xi*(1-xi) on [lo_in, hi_in]
    if float(lo_in.b) <= 0.5 <= float(hi_in.a):
        max_in = iv.mpf("0.25")
    else:
        v1 = lo_in * (one - lo_in)
        v2 = hi_in * (one - hi_in)
        max_in = v1 if float(v1.b) >= float(v2.b) else v2

    w_lo_out = a_iv * lo_in + b_iv * (one - lo_in)
    w_hi_out = a_iv * hi_in + b_iv * (one - hi_in)
    # Note: on [lo_in, hi_in], image is between w_lo_out and w_hi_out
    q1 = w_lo_out * (one - w_lo_out)
    q2 = w_hi_out * (one - w_hi_out)
    # Wait: minimum of z*(1-z) on an interval occurs at one of its two endpoints!
    min_out = q1 if float(q1.a) <= float(q2.a) else q2
    assert float(min_out.a) > 0.0
    center_ub_iv = ((a_iv - b_iv) ** 2) * max_in / min_out
    ub = float(center_ub_iv.b)

    # Notice: at 10^-3 relative distance from p0, if v - u <= 1e-3 * |p0 - u|, each step only loses ~0.2% of g!
    # With r = 1.0004 geometric grid, near p0 f/g is ALREADY strictly below center_ub or slightly below chi2;
    # let us simply run a fast geometric grid + refine ONLY where ratio_ub > ub and step limit < 8000!
    # Even simpler and O(5000) total: uniform-in-log-distance geometric mesh!
    # Wait: why was earlier geometric mesh slow? Wait: it finished in 8.7 seconds total for ALL 8 edges!
    # The ONLY reason it asserted 1.000789 was h=1e-4, r=1.001 instead of h=1e-5, r=1.0003!
    # With geometric mesh r = 1.0004 (or two-stage: coarse geometric mesh r=1.005, then subdivide ONLY bins where ratio_ub > ub into 20 sub-intervals),
    # total evaluations per edge is ~500 coarse + ~200 fine = ~700 calls (~0.02 seconds)!
    def scan_geometric(left_side: bool, coarse_r: str = "1.05") -> None:
        nonlocal ub
        r_c = iv.mpf(coarse_r)
        p0_lo = iv.mpf(p0_iv.a)
        p0_hi = iv.mpf(p0_iv.b)
        max_d = float(p0_iv.b) if left_side else float((one - p0_iv).b)
        d = h
        while float(d.a) < max_d:
            d_next = d * r_c
            if left_side:
                u_pt = iv.mpf(0) if float(d_next.b) >= max_d else iv.mpf((p0_lo - d_next).a)
                v_pt = iv.mpf((p0_lo - d).b)
                if float(v_pt.a) > float(lo_in.b):
                    v_pt = iv.mpf(lo_in.b)
                if float((v_pt - u_pt).a) <= 0.0:
                    d = d_next
                    continue
                fu = _kl_bin_iv(a_iv * u_pt + b_iv * (one - u_pt), wp0_iv)
                gv = _kl_bin_iv(v_pt, p0_iv)
                block_ub = float((fu / gv).b)
            else:
                u_pt = iv.mpf((p0_hi + d).a)
                if float(u_pt.b) < float(hi_in.a):
                    u_pt = iv.mpf(hi_in.a)
                v_pt = one if float(d_next.b) >= max_d else iv.mpf((p0_hi + d_next).b)
                if float((v_pt - u_pt).a) <= 0.0:
                    d = d_next
                    continue
                fv = _kl_bin_iv(a_iv * v_pt + b_iv * (one - v_pt), wp0_iv)
                gu = _kl_bin_iv(u_pt, p0_iv)
                block_ub = float((fv / gu).b)

            if block_ub > ub:
                step = iv.mpf(((v_pt - u_pt) / fine_n).b)
                sub_max = 0.0
                for j in range(fine_n):
                    su = u_pt if j == 0 else iv.mpf((u_pt + j * step).a)
                    sv = v_pt if j == fine_n - 1 else iv.mpf((u_pt + (j + 1) * step).b)
                    if float(sv.a) > float(v_pt.b):
                        sv = v_pt
                    if left_side:
                        r_sub = float((_kl_bin_iv(a_iv * su + b_iv * (one - su), wp0_iv) / _kl_bin_iv(sv, p0_iv)).b)
                    else:
                        r_sub = float((_kl_bin_iv(a_iv * sv + b_iv * (one - sv), wp0_iv) / _kl_bin_iv(su, p0_iv)).b)
                    if r_sub > sub_max:
                        sub_max = r_sub
                if sub_max > ub:
                    ub = sub_max
            if (left_side and float(u_pt) == 0.0) or ((not left_side) and float(v_pt) == 1.0):
                break
            d = d_next

    scan_geometric(True, coarse_r=r_str)
    scan_geometric(False, coarse_r=r_str)
    return ub


def main() -> None:
    iv.dps = 30
    cert_c = json.loads(CERT_C_PATH.read_text())
    cert_a = json.loads(CERT_A_PATH.read_text())

    w_swap = [int(v) for v in cert_c["witness_coefficients_cg_swap"]]
    w_orig = [int(v) for v in cert_a["witness_coefficients_cg"]]

    # --- 1. Exact Primal Q^{1+AB} Verification of P_{AQ-IC} ---
    n1, m1, _, f0_1, fk_1, a1, b1, c1 = build_algebra("1+AB", w_swap)
    y_rat = [_rat(s) for s in cert_c["primal_y_rat"]]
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

    for x, yi in itertools.product((0, 1), repeat=2):
        assert sum(probs[(a, b, x, yi)] for a in (0, 1) for b in (0, 1)) == 1
    for x, a in itertools.product((0, 1), repeat=2):
        m0 = sum(probs[(a, b, x, 0)] for b in (0, 1))
        m1_val = sum(probs[(a, b, x, 1)] for b in (0, 1))
        assert m0 - m1_val == 0
    for yi, b in itertools.product((0, 1), repeat=2):
        m0 = sum(probs[(a, b, 0, yi)] for a in (0, 1))
        m1_val = sum(probs[(a, b, 1, yi)] for a in (0, 1))
        assert m0 - m1_val == 0

    w_exact = sum(c1[k] * y_rat[k] for k in range(m1))
    assert w_exact == _rat(cert_c["W_swap_rat"])

    # --- 2. Exact Dual Q_2 Verification (from unmodified Phase A certificate) ---
    n2, m2, _, f0_2, fk_2, a2, b2, c2 = build_algebra("2", w_orig)
    z_rows = [[_rat(s) for s in row] for row in cert_a["dual_Z_rat"]]
    z_rat = sp.Matrix(z_rows)
    assert z_rat.shape == (n2, n2)
    assert z_rat == z_rat.T

    _, dd = z_rat.LDLdecomposition()
    dd_diag = [dd[i, i] for i in range(n2)]
    assert all(d > 0 for d in dd_diag)

    lam_rat = [_rat(s) for s in cert_a["dual_lambda_rat"]]
    assert len(lam_rat) == 16 and all(lv >= 0 for lv in lam_rat)

    # Fast O(n^2) sparse Frobenius inner products (avoiding O(m2 * n2^2) SymPy loop)
    nz_fk2 = [
        [(i, j, fk_2[k][i, j]) for i in range(n2) for j in range(n2) if fk_2[k][i, j] != 0]
        for k in range(m2)
    ]
    for k in range(m2):
        tr_zk = sum((z_rat[i, j] * val for i, j, val in nz_fk2[k]), sp.Integer(0))
        lam_ak = sum((lam_rat[i] * a2[i][k] for i in range(16)), sp.Integer(0))
        assert tr_zk - lam_ak + c2[k] == 0

    nz_f0_2 = [(i, j, f0_2[i, j]) for i in range(n2) for j in range(n2) if f0_2[i, j] != 0]
    u_exact = sum((z_rat[i, j] * val for i, j, val in nz_f0_2), sp.Integer(0)) + sum(
        (lam_rat[i] * b2[i] for i in range(16)), sp.Integer(0)
    )
    assert u_exact == _rat(cert_a["U_cert_rat"])

    gap_exact = w_exact - u_exact
    assert gap_exact > 0, f"Expected W_swap > U_cert, got {gap_exact}"
    assert gap_exact == _rat(cert_c["exact_gap_rat"])

    # --- 3. Rigorous Interval Proof of Pompili-Weilenmann Contraction (A -> B) ---
    dir_results = {}
    for dname, swapped in [("A->B", False), ("B->A", True)]:
        row_ubs = []
        edge_etas = {}
        for x in (0, 1):
            # Alice's marginal p_A(0|x)
            p_a0_rat = sum(
                probs[(b, 0, 0, x) if swapped else (0, b, x, 0)] for b in (0, 1)
            )
            p_a1_rat = 1 - p_a0_rat
            p0_iv = _frac_to_iv(p_a0_rat)
            row_sum_iv = iv.mpf(0)
            for yi in (0, 1):
                p00_rat = probs[(0, 0, yi, x) if swapped else (0, 0, x, yi)]
                p10_rat = probs[(0, 1, yi, x) if swapped else (1, 0, x, yi)]
                a_rat = p00_rat / p_a0_rat
                b_rat = p10_rat / p_a1_rat
                eta_ub = certified_eta_kl_interval(_frac_to_iv(a_rat), _frac_to_iv(b_rat), p0_iv)
                edge_etas[f"x={x},y={yi}"] = eta_ub
                row_sum_iv += iv.mpf(eta_ub)
            row_ubs.append(float(row_sum_iv.b))
        dir_results[dname] = {"edge_eta_ub": edge_etas, "row_sum_ub": row_ubs, "max_row_sum_ub": max(row_ubs)}

    assert dir_results["A->B"]["max_row_sum_ub"] < 1.0, (
        f"Interval certification failed for A->B: {dir_results['A->B']}"
    )

    print("ALL EXACT RATIONAL & INTERVAL AQ-IC CERTIFICATE CHECKS PASSED.")
    print(f"Primal 1+AB LDL^T min pivot = {float(min(dp_diag)):.6e} (9/9 > 0)")
    print(f"Dual Q_2 LDL^T min pivot    = {float(min(dd_diag)):.6e} (13/13 > 0)")
    print(f"W_swap(P_{{AQ-IC}}) = {float(w_exact):.10f}")
    print(f"U_cert (Q_2 bound) = {float(u_exact):.10f}")
    print(f"Exact rational gap = {float(gap_exact):.10f} (> 0)")
    print(
        f"Certified A->B KL-contraction upper bounds: row0={dir_results['A->B']['row_sum_ub'][0]:.8f} < 1, "
        f"row1={dir_results['A->B']['row_sum_ub'][1]:.8f} < 1"
    )
    print(
        f"Reverse B->A KL-contraction upper bounds:   row0={dir_results['B->A']['row_sum_ub'][0]:.8f}, "
        f"row1={dir_results['B->A']['row_sum_ub'][1]:.8f}"
    )


if __name__ == "__main__":
    main()
