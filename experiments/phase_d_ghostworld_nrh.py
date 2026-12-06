"""Phase D — Exact Rational Tripartite 1-Ghostworld (GW_1) NRH Obstruction.

Investigates whether the 1-Ghostworld correlations of Lang, Vertesi, &
Navascues (2014) and Pompili & Weilenmann (2026, arXiv:2610.06604) satisfy
Recursive Compositional Admissibility (RCA-1 / No-Restriction Hypothesis)
under marginal one-copy shareable tripartite extensions GW_1^{marg,(3,(3,3,2),2)}:

1. Constructs exact bipartite GW_1^{(3,2)} LP (468 variables, 573 equalities)
   and solves min/max of the Collins-Gisin I3322 functional via HiGHS simplex.
2. Extracts exact rational Farkas LP dual vectors proving identically in Q that
   every P in GW_1^{(3,2)} obeys -3 <= I3322(P) <= 1/3, so
       U_{0|1} := 1/10 - (3/10) * I3322
   is a strictly valid bipartite Normalized Bell Functional (NBF) in [0, 1].
   Pairs U_{0|1} with exact wiring U_{0|0} = XOR_{2,2} and bipartite CHSH NBF
   V_CHSH in [0, 1] on GW_1^{(2,2)} = L^{(2,2)}.
3. Composes tripartite W := V_CHSH o (U_{0|xi}, C) in (3, (3,3,2), 2), verifies
   exhaustively over all 256 classical deterministic vertices that 0 <= W <= 1,
   and minimizes W over marginal-extension tripartite GW_1^{marg,(3,(3,3,2),2)}
   (2,448 variables, 3,630 exact equalities).
4. Exports an exact rational sparse Farkas-dual + primal certificate to
   `experiments/gw1_nrh_certificate.json` achieving exact W(P*) = -1/10 < 0
   with zero equality residual across all 3,630 equations (verified solver-free
   by pure stdlib `experiments/verify_gw1_nrh_certificate.py`).

Does NOT modify any Phase A/B/C certificates or manuscripts.
Requires Python 3.11+, numpy, scipy.
"""

from __future__ import annotations

import itertools
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

HERE = Path(__file__).resolve().parent
CERT_OUT = HERE / "gw1_nrh_certificate.json"
OUT = HERE / "phase_d_ghostworld_nrh_results.json"

I3322_COEFFS = {
    ("A", 0): -1,
    ("B", 0): -2,
    ("B", 1): -1,
    ("AB", 0, 0): 1,
    ("AB", 0, 1): 1,
    ("AB", 0, 2): 1,
    ("AB", 1, 0): 1,
    ("AB", 1, 1): 1,
    ("AB", 1, 2): -1,
    ("AB", 2, 0): 1,
    ("AB", 2, 1): -1,
}

U00_XOR22 = {
    (): Fraction(1, 1),
    ("A", 2): Fraction(-1, 1),
    ("B", 2): Fraction(-1, 1),
    ("AB", 2, 2): Fraction(2, 1),
}

U01_I3322 = {(): Fraction(1, 10), **{k: Fraction(-3, 10) * v for k, v in I3322_COEFFS.items()}}

V_CHSH = {
    ("A", 0): Fraction(1, 1),
    ("B", 0): Fraction(1, 1),
    ("AB", 0, 0): Fraction(-1, 1),
    ("AB", 0, 1): Fraction(-1, 1),
    ("AB", 1, 0): Fraction(-1, 1),
    ("AB", 1, 1): Fraction(1, 1),
}


def build_bipartite_gw1_32():
    """Construct exact LP rows/rhs for bipartite GW_1^{(3,2)}."""
    n_p, n_qa, n_qb = 36, 216, 216
    n_tot = n_p + n_qa + n_qb

    def ip(x: int, y: int, a: int, b: int) -> int:
        return ((x * 3 + y) * 2 + a) * 2 + b

    def iqa(x0: int, x1: int, y: int, a0: int, a1: int, b: int) -> int:
        return n_p + (((((x0 * 3 + x1) * 3 + y) * 2 + a0) * 2 + a1) * 2 + b)

    def iqb(x: int, y0: int, y1: int, a: int, b0: int, b1: int) -> int:
        return n_p + n_qa + (((((x * 3 + y0) * 3 + y1) * 2 + a) * 2 + b0) * 2 + b1)

    rows: list[list[tuple[int, int]]] = []
    rhs: list[int] = []

    def add_eq(terms: list[tuple[int, int]], val: int = 0) -> None:
        rows.append(terms)
        rhs.append(val)

    for x in range(3):
        for y in range(3):
            add_eq([(ip(x, y, a, b), 1) for a in (0, 1) for b in (0, 1)], 1)
    for x in range(3):
        for a in (0, 1):
            for y in (1, 2):
                add_eq([(ip(x, y, a, b), 1) for b in (0, 1)] + [(ip(x, 0, a, b), -1) for b in (0, 1)])
    for y in range(3):
        for b in (0, 1):
            for x in (1, 2):
                add_eq([(ip(x, y, a, b), 1) for a in (0, 1)] + [(ip(0, y, a, b), -1) for a in (0, 1)])

    # qA symmetry, marginal match, Bob-NS
    for x0, x1, y, a0, a1, b in itertools.product(range(3), range(3), range(3), (0, 1), (0, 1), (0, 1)):
        if (x0, a0) < (x1, a1):
            add_eq([(iqa(x0, x1, y, a0, a1, b), 1), (iqa(x1, x0, y, a1, a0, b), -1)])
    for x0, x1, y, a0, b in itertools.product(range(3), range(3), range(3), (0, 1), (0, 1)):
        add_eq([(iqa(x0, x1, y, a0, a1, b), 1) for a1 in (0, 1)] + [(ip(x0, y, a0, b), -1)])
    for x0, x1, a0, a1 in itertools.product(range(3), range(3), (0, 1), (0, 1)):
        for y in (1, 2):
            add_eq(
                [(iqa(x0, x1, y, a0, a1, b), 1) for b in (0, 1)]
                + [(iqa(x0, x1, 0, a0, a1, b), -1) for b in (0, 1)]
            )

    # qB symmetry, marginal match, Alice-NS
    for x, y0, y1, a, b0, b1 in itertools.product(range(3), range(3), range(3), (0, 1), (0, 1), (0, 1)):
        if (y0, b0) < (y1, b1):
            add_eq([(iqb(x, y0, y1, a, b0, b1), 1), (iqb(x, y1, y0, a, b1, b0), -1)])
    for x, y0, y1, a, b0 in itertools.product(range(3), range(3), range(3), (0, 1), (0, 1)):
        add_eq([(iqb(x, y0, y1, a, b0, b1), 1) for b1 in (0, 1)] + [(ip(x, y0, a, b0), -1)])
    for y0, y1, b0, b1 in itertools.product(range(3), range(3), (0, 1), (0, 1)):
        for x in (1, 2):
            add_eq(
                [(iqb(x, y0, y1, a, b0, b1), 1) for a in (0, 1)]
                + [(iqb(0, y0, y1, a, b0, b1), -1) for a in (0, 1)]
            )

    return n_tot, rows, rhs, ip


def build_tripartite_gw1_332():
    """Construct exact LP rows/rhs for marginal tripartite GW_1^{marg,(3,(3,3,2),2)}."""
    n_p, n_qa, n_qb, n_qc = 144, 864, 864, 576
    n_tot = n_p + n_qa + n_qb + n_qc

    def ip(x: int, y: int, z: int, a: int, b: int, c: int) -> int:
        return (((((x * 3 + y) * 2 + z) * 2 + a) * 2 + b) * 2 + c)

    def iqa(x0: int, x1: int, y: int, z: int, a0: int, a1: int, b: int, c: int) -> int:
        return n_p + (((((((x0 * 3 + x1) * 3 + y) * 2 + z) * 2 + a0) * 2 + a1) * 2 + b) * 2 + c)

    def iqb(x: int, y0: int, y1: int, z: int, a: int, b0: int, b1: int, c: int) -> int:
        return n_p + n_qa + (((((((x * 3 + y0) * 3 + y1) * 2 + z) * 2 + a) * 2 + b0) * 2 + b1) * 2 + c)

    def iqc(x: int, y: int, z0: int, z1: int, a: int, b: int, c0: int, c1: int) -> int:
        return n_p + n_qa + n_qb + (((((((x * 3 + y) * 2 + z0) * 2 + z1) * 2 + a) * 2 + b) * 2 + c0) * 2 + c1)

    rows: list[list[tuple[int, int]]] = []
    rhs: list[int] = []

    def add_eq(terms: list[tuple[int, int]], val: int = 0) -> None:
        rows.append(terms)
        rhs.append(val)

    for x, y, z in itertools.product(range(3), range(3), range(2)):
        add_eq([(ip(x, y, z, a, b, c), 1) for a, b, c in itertools.product((0, 1), repeat=3)], 1)
    for y, z, b, c in itertools.product(range(3), range(2), (0, 1), (0, 1)):
        for x in (1, 2):
            add_eq([(ip(x, y, z, a, b, c), 1) for a in (0, 1)] + [(ip(0, y, z, a, b, c), -1) for a in (0, 1)])
    for x, z, a, c in itertools.product(range(3), range(2), (0, 1), (0, 1)):
        for y in (1, 2):
            add_eq([(ip(x, y, z, a, b, c), 1) for b in (0, 1)] + [(ip(x, 0, z, a, b, c), -1) for b in (0, 1)])
    for x, y, a, b in itertools.product(range(3), range(3), (0, 1), (0, 1)):
        add_eq([(ip(x, y, 1, a, b, c), 1) for c in (0, 1)] + [(ip(x, y, 0, a, b, c), -1) for c in (0, 1)])

    # qA
    for x0, x1, y, z, a0, a1, b, c in itertools.product(range(3), range(3), range(3), range(2), (0, 1), (0, 1), (0, 1), (0, 1)):
        if (x0, a0) < (x1, a1):
            add_eq([(iqa(x0, x1, y, z, a0, a1, b, c), 1), (iqa(x1, x0, y, z, a1, a0, b, c), -1)])
    for x0, x1, y, z, a0, b, c in itertools.product(range(3), range(3), range(3), range(2), (0, 1), (0, 1), (0, 1)):
        add_eq([(iqa(x0, x1, y, z, a0, a1, b, c), 1) for a1 in (0, 1)] + [(ip(x0, y, z, a0, b, c), -1)])
    for x0, x1, z, a0, a1, c in itertools.product(range(3), range(3), range(2), (0, 1), (0, 1), (0, 1)):
        for y in (1, 2):
            add_eq([(iqa(x0, x1, y, z, a0, a1, b, c), 1) for b in (0, 1)] + [(iqa(x0, x1, 0, z, a0, a1, b, c), -1) for b in (0, 1)])
    for x0, x1, y, a0, a1, b in itertools.product(range(3), range(3), range(3), (0, 1), (0, 1), (0, 1)):
        add_eq([(iqa(x0, x1, y, 1, a0, a1, b, c), 1) for c in (0, 1)] + [(iqa(x0, x1, y, 0, a0, a1, b, c), -1) for c in (0, 1)])

    # qB
    for x, y0, y1, z, a, b0, b1, c in itertools.product(range(3), range(3), range(3), range(2), (0, 1), (0, 1), (0, 1), (0, 1)):
        if (y0, b0) < (y1, b1):
            add_eq([(iqb(x, y0, y1, z, a, b0, b1, c), 1), (iqb(x, y1, y0, z, a, b1, b0, c), -1)])
    for x, y0, y1, z, a, b0, c in itertools.product(range(3), range(3), range(3), range(2), (0, 1), (0, 1), (0, 1)):
        add_eq([(iqb(x, y0, y1, z, a, b0, b1, c), 1) for b1 in (0, 1)] + [(ip(x, y0, z, a, b0, c), -1)])
    for y0, y1, z, b0, b1, c in itertools.product(range(3), range(3), range(2), (0, 1), (0, 1), (0, 1)):
        for x in (1, 2):
            add_eq([(iqb(x, y0, y1, z, a, b0, b1, c), 1) for a in (0, 1)] + [(iqb(0, y0, y1, z, a, b0, b1, c), -1) for a in (0, 1)])
    for x, y0, y1, a, b0, b1 in itertools.product(range(3), range(3), range(3), (0, 1), (0, 1), (0, 1)):
        add_eq([(iqb(x, y0, y1, 1, a, b0, b1, c), 1) for c in (0, 1)] + [(iqb(x, y0, y1, 0, a, b0, b1, c), -1) for c in (0, 1)])

    # qC
    for x, y, z0, z1, a, b, c0, c1 in itertools.product(range(3), range(3), range(2), range(2), (0, 1), (0, 1), (0, 1), (0, 1)):
        if (z0, c0) < (z1, c1):
            add_eq([(iqc(x, y, z0, z1, a, b, c0, c1), 1), (iqc(x, y, z1, z0, a, b, c1, c0), -1)])
    for x, y, z0, z1, a, b, c0 in itertools.product(range(3), range(3), range(2), range(2), (0, 1), (0, 1), (0, 1)):
        add_eq([(iqc(x, y, z0, z1, a, b, c0, c1), 1) for c1 in (0, 1)] + [(ip(x, y, z0, a, b, c0), -1)])
    for y, z0, z1, b, c0, c1 in itertools.product(range(3), range(2), range(2), (0, 1), (0, 1), (0, 1)):
        for x in (1, 2):
            add_eq([(iqc(x, y, z0, z1, a, b, c0, c1), 1) for a in (0, 1)] + [(iqc(0, y, z0, z1, a, b, c0, c1), -1) for a in (0, 1)])
    for x, z0, z1, a, c0, c1 in itertools.product(range(3), range(2), range(2), (0, 1), (0, 1), (0, 1)):
        for y in (1, 2):
            add_eq([(iqc(x, y, z0, z1, a, b, c0, c1), 1) for b in (0, 1)] + [(iqc(x, 0, z0, z1, a, b, c0, c1), -1) for b in (0, 1)])

    return n_tot, rows, rhs, ip


def _to_sparse_csc(n_tot: int, rows: list[list[tuple[int, int]]]):
    mat = lil_matrix((len(rows), n_tot), dtype=float)
    for r, terms in enumerate(rows):
        for col, val in terms:
            mat[r, col] += val
    return mat.tocsc()


def _frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else str(f.numerator)


def _eval_cg_local(d: dict, a: tuple[int, ...], b: tuple[int, ...]) -> Fraction:
    s = Fraction(d.get((), 0))
    for k, v in d.items():
        if k == ():
            continue
        if k[0] == "A":
            s += Fraction(v) * a[k[1]]
        elif k[0] == "B":
            s += Fraction(v) * b[k[1]]
        elif k[0] == "AB":
            s += Fraction(v) * a[k[1]] * b[k[2]]
    return s


def main() -> None:
    # 1. Exhaustive classical local checks
    for bits in itertools.product((0, 1), repeat=4):
        val_v = _eval_cg_local(V_CHSH, bits[0:2], bits[2:4])
        assert 0 <= val_v <= 1
    loc_w_vals = []
    for bits in itertools.product((0, 1), repeat=8):
        a, b, c = bits[0:3], bits[3:6], bits[6:8]
        u0 = _eval_cg_local(U00_XOR22, a, b)
        u1 = _eval_cg_local(U01_I3322, a, b)
        w_val = u0 + c[0] - u0 * c[0] - u0 * c[1] - u1 * c[0] + u1 * c[1]
        assert 0 <= w_val <= 1
        loc_w_vals.append(w_val)

    # 2. Bipartite GW_1^{(3,2)} exact Farkas dual certificates for -3 <= I3322 <= 1/3
    n_bi, rows_bi, rhs_bi, ip_bi = build_bipartite_gw1_32()
    a_bi = _to_sparse_csc(n_bi, rows_bi)
    b_bi_flt = np.array(rhs_bi, dtype=float)

    c_bi_rat = [Fraction(0) for _ in range(n_bi)]
    for b in (0, 1):
        c_bi_rat[ip_bi(0, 0, 0, b)] += I3322_COEFFS[("A", 0)]
    for a in (0, 1):
        c_bi_rat[ip_bi(0, 0, a, 0)] += I3322_COEFFS[("B", 0)]
        c_bi_rat[ip_bi(0, 1, a, 0)] += I3322_COEFFS[("B", 1)]
    for k, val in I3322_COEFFS.items():
        if k[0] == "AB":
            c_bi_rat[ip_bi(k[1], k[2], 0, 0)] += val
    c_bi_flt = np.array([float(v) for v in c_bi_rat], dtype=float)

    res_max = linprog(-c_bi_flt, A_eq=a_bi, b_eq=b_bi_flt, bounds=(0, None), method="highs-ds")
    res_min = linprog(c_bi_flt, A_eq=a_bi, b_eq=b_bi_flt, bounds=(0, None), method="highs-ds")
    assert res_max.success and res_min.success

    def check_farkas_dual(marginals: np.ndarray, sign: int, target_bound: Fraction) -> list[tuple[int, str]]:
        # For max (+c) via linprog(-c), HiGHS solves min (-c)^T x s.t. Ax=b, x>=0:
        #   grad_rhs(min_obj) = marginals = nu, satisfying A^T nu <= -c => A^T (-nu) >= +c!
        # For min (+c) via linprog(+c), HiGHS solves min (+c)^T x s.t. Ax=b, x>=0:
        #   grad_rhs(min_obj) = marginals = nu, satisfying A^T nu <= +c => A^T (-nu) >= -c, min >= b^T nu = -b^T (-nu)!
        y_rat = [Fraction(float(-v)).limit_denominator(24) for v in marginals]
        aty = [Fraction(0) for _ in range(n_bi)]
        for r, terms in enumerate(rows_bi):
            if y_rat[r] != 0:
                for col, val in terms:
                    aty[col] += val * y_rat[r]
        for j in range(n_bi):
            assert aty[j] >= sign * c_bi_rat[j], f"Dual slack failed at col {j}: {aty[j]} < {sign * c_bi_rat[j]}"
        bound = sum(rhs_bi[r] * y_rat[r] for r in range(len(rows_bi)))
        assert bound == target_bound, f"Expected {target_bound}, got {bound}"
        return [(r, _frac_str(v)) for r, v in enumerate(y_rat) if v != 0]

    dual_max_nz = check_farkas_dual(res_max.eqlin.marginals, +1, Fraction(1, 3))
    dual_min_nz = check_farkas_dual(res_min.eqlin.marginals, -1, Fraction(3, 1))

    # 3. Tripartite GW_1^{marg,(3,(3,3,2),2)} exact rational primal witness achieving W = -1/10
    n_tri, rows_tri, rhs_tri, ip_tri = build_tripartite_gw1_332()
    a_tri = _to_sparse_csc(n_tri, rows_tri)
    b_tri_flt = np.array(rhs_tri, dtype=float)

    c_tri_rat = [Fraction(0) for _ in range(n_tri)]
    const_tri_rat = Fraction(0)

    def add_ab_c(ab_key, z, val: Fraction) -> None:
        nonlocal const_tri_rat
        if z is None:
            if ab_key == ():
                const_tri_rat += val
            elif ab_key[0] == "A":
                for b, cc in itertools.product((0, 1), repeat=2):
                    c_tri_rat[ip_tri(ab_key[1], 0, 0, 0, b, cc)] += val
            elif ab_key[0] == "B":
                for a, cc in itertools.product((0, 1), repeat=2):
                    c_tri_rat[ip_tri(0, ab_key[1], 0, a, 0, cc)] += val
            elif ab_key[0] == "AB":
                for cc in (0, 1):
                    c_tri_rat[ip_tri(ab_key[1], ab_key[2], 0, 0, 0, cc)] += val
        else:
            if ab_key == ():
                for a, b in itertools.product((0, 1), repeat=2):
                    c_tri_rat[ip_tri(0, 0, z, a, b, 0)] += val
            elif ab_key[0] == "A":
                for b in (0, 1):
                    c_tri_rat[ip_tri(ab_key[1], 0, z, 0, b, 0)] += val
            elif ab_key[0] == "B":
                for a in (0, 1):
                    c_tri_rat[ip_tri(0, ab_key[1], z, a, 0, 0)] += val
            elif ab_key[0] == "AB":
                c_tri_rat[ip_tri(ab_key[1], ab_key[2], z, 0, 0, 0)] += val

    us = [U00_XOR22, U01_I3322]
    for vkey, vval in V_CHSH.items():
        if vkey == ():
            add_ab_c((), None, vval)
        elif vkey[0] == "A":
            for uk, uv in us[vkey[1]].items():
                add_ab_c(uk, None, vval * uv)
        elif vkey[0] == "B":
            add_ab_c((), vkey[1], vval)
        elif vkey[0] == "AB":
            for uk, uv in us[vkey[1]].items():
                add_ab_c(uk, vkey[2], vval * uv)

    c_tri_flt = np.array([float(v) for v in c_tri_rat], dtype=float)
    res_tri = linprog(c_tri_flt, A_eq=a_tri, b_eq=b_tri_flt, bounds=(0, 1), method="highs-ds")
    assert res_tri.success

    x_rat = [Fraction(float(v)).limit_denominator(120) for v in res_tri.x]
    assert min(x_rat) >= 0
    for r, terms in enumerate(rows_tri):
        lhs = sum(val * x_rat[col] for col, val in terms)
        assert lhs == rhs_tri[r], f"Tripartite equality {r} residual nonzero: {lhs} != {rhs_tri[r]}"

    w_exact = const_tri_rat + sum(c_tri_rat[j] * x_rat[j] for j in range(n_tri))
    assert w_exact == Fraction(-1, 10), f"Expected exact -1/10, got {w_exact}"

    primal_nz = [[j, _frac_str(v)] for j, v in enumerate(x_rat) if v != 0]
    p_table_nz = [[j, _frac_str(x_rat[j])] for j in range(144) if x_rat[j] != 0]

    cert = {
        "description": "Exact rational Farkas dual (bipartite GW1 NBF validity) and primal witness (tripartite GW1^{marg} NRH violation W = -1/10)",
        "bipartite_gw1_shape": {"vars": n_bi, "eqs": len(rows_bi)},
        "I3322_bounds_on_GW1": {"min": "-3", "max": "1/3"},
        "dual_max_nz": dual_max_nz,
        "dual_min_nz": dual_min_nz,
        "tripartite_gw1_shape": {"vars": n_tri, "eqs": len(rows_tri)},
        "classical_local_bounds_W": {"min": _frac_str(min(loc_w_vals)), "max": _frac_str(max(loc_w_vals))},
        "W_exact_rat": _frac_str(w_exact),
        "W_exact_float": float(w_exact),
        "primal_nz": primal_nz,
        "primal_p_144_nz": p_table_nz,
    }
    CERT_OUT.write_text(json.dumps(cert, indent=2) + "\n")

    summary = {
        "bipartite_I3322_exact_range": [-3.0, 1.0 / 3.0],
        "dual_max_nonzero_multipliers": len(dual_max_nz),
        "dual_min_nonzero_multipliers": len(dual_min_nz),
        "classical_local_256_bounds": [float(min(loc_w_vals)), float(max(loc_w_vals))],
        "tripartite_GW1_marg_W_exact": _frac_str(w_exact),
        "tripartite_GW1_marg_W_float": float(w_exact),
        "primal_nonzero_entries": len(primal_nz),
        "primal_denominators": sorted({v.denominator for v in x_rat if v != 0}),
        "certificate_file": "experiments/gw1_nrh_certificate.json",
    }
    OUT.write_text(json.dumps(summary, indent=2) + "\n")

    print("=== Phase D Exact Rational GW_1 NRH Obstruction ===")
    print(f"  Bipartite GW_1^(3,2): exact Farkas dual bounds I3322 in [-3, 1/3] ({len(dual_max_nz)}, {len(dual_min_nz)} nz)")
    print(f"  Tripartite Classical L (256 vertices): W in [{min(loc_w_vals)}, {max(loc_w_vals)}]")
    print(f"  Tripartite GW_1^marg (3,630 eqs, exact residual=0): W(P*) = {w_exact} ({float(w_exact):+.6f})")


if __name__ == "__main__":
    main()
