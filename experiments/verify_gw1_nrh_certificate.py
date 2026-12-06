"""Pure-Stdlib Exact Rational Verifier for Tripartite 1-Ghostworld NRH Obstruction.

Independently checks `experiments/gw1_nrh_certificate.json` using ONLY Python
standard library modules (`fractions`, `itertools`, `json`, `pathlib`) — ZERO
NumPy, ZERO SciPy, ZERO SymPy, ZERO CVXPY, ZERO floating-point arithmetic.

Verifies:
1. All 16 classical deterministic vertices in (2,2,2,2) satisfy 0 <= V_CHSH <= 1
   (hence V_CHSH is a valid NBF on GW_1^{(2,2)} = L^{(2,2)}).
2. Exact rational Farkas LP duals certify -3 <= I3322(P) <= 1/3 identically for
   every P in bipartite GW_1^{(3,2)} (all 468 dual slacks >= 0, exact dual
   bounds 1/3 and 3), proving 0 <= U_{0|1}(P) <= 1 across all of GW_1^{(3,2)}.
3. All 256 tripartite classical local vertices satisfy 0 <= W(P) <= 1.
4. Exact rational primal vector (P*, Q_A*, Q_B*, Q_C*) >= 0 satisfies all
   3,630 normalization, permutation-symmetry, marginal-consistency, and
   nonsignalling equations of tripartite GW_1^{marg,(3,(3,3,2),2)} with exact
   zero residual, while violating composed NBF positivity by W(P*) = -1/10 < 0.
"""

from __future__ import annotations

import itertools
import json
from fractions import Fraction
from pathlib import Path

CERT_PATH = Path(__file__).resolve().parent / "gw1_nrh_certificate.json"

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


def _eval_cg(d: dict, a: tuple[int, ...], b: tuple[int, ...]) -> Fraction:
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


def _build_bipartite_gw1_32():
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

    for x, y in itertools.product(range(3), range(3)):
        add_eq([(ip(x, y, a, b), 1) for a, b in itertools.product((0, 1), repeat=2)], 1)
    for x, a in itertools.product(range(3), (0, 1)):
        for y in (1, 2):
            add_eq([(ip(x, y, a, b), 1) for b in (0, 1)] + [(ip(x, 0, a, b), -1) for b in (0, 1)])
    for y, b in itertools.product(range(3), (0, 1)):
        for x in (1, 2):
            add_eq([(ip(x, y, a, b), 1) for a in (0, 1)] + [(ip(0, y, a, b), -1) for a in (0, 1)])

    for x0, x1, y, a0, a1, b in itertools.product(range(3), range(3), range(3), (0, 1), (0, 1), (0, 1)):
        if (x0, a0) < (x1, a1):
            add_eq([(iqa(x0, x1, y, a0, a1, b), 1), (iqa(x1, x0, y, a1, a0, b), -1)])
    for x0, x1, y, a0, b in itertools.product(range(3), range(3), range(3), (0, 1), (0, 1)):
        add_eq([(iqa(x0, x1, y, a0, a1, b), 1) for a1 in (0, 1)] + [(ip(x0, y, a0, b), -1)])
    for x0, x1, a0, a1 in itertools.product(range(3), range(3), (0, 1), (0, 1)):
        for y in (1, 2):
            add_eq([(iqa(x0, x1, y, a0, a1, b), 1) for b in (0, 1)] + [(iqa(x0, x1, 0, a0, a1, b), -1) for b in (0, 1)])

    for x, y0, y1, a, b0, b1 in itertools.product(range(3), range(3), range(3), (0, 1), (0, 1), (0, 1)):
        if (y0, b0) < (y1, b1):
            add_eq([(iqb(x, y0, y1, a, b0, b1), 1), (iqb(x, y1, y0, a, b1, b0), -1)])
    for x, y0, y1, a, b0 in itertools.product(range(3), range(3), range(3), (0, 1), (0, 1)):
        add_eq([(iqb(x, y0, y1, a, b0, b1), 1) for b1 in (0, 1)] + [(ip(x, y0, a, b0), -1)])
    for y0, y1, b0, b1 in itertools.product(range(3), range(3), (0, 1), (0, 1)):
        for x in (1, 2):
            add_eq([(iqb(x, y0, y1, a, b0, b1), 1) for a in (0, 1)] + [(iqb(0, y0, y1, a, b0, b1), -1) for a in (0, 1)])

    return n_tot, rows, rhs, ip


def _build_tripartite_gw1_332():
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


def main() -> None:
    cert = json.loads(CERT_PATH.read_text())

    # 1. Exhaustive classical vertex bounds
    for bits in itertools.product((0, 1), repeat=4):
        v_val = _eval_cg(V_CHSH, bits[0:2], bits[2:4])
        assert 0 <= v_val <= 1
    for bits in itertools.product((0, 1), repeat=8):
        a, b, c = bits[0:3], bits[3:6], bits[6:8]
        u0 = _eval_cg(U00_XOR22, a, b)
        u1 = _eval_cg(U01_I3322, a, b)
        w_val = u0 + c[0] - u0 * c[0] - u0 * c[1] - u1 * c[0] + u1 * c[1]
        assert 0 <= w_val <= 1

    # 2. Pure-Fraction Farkas dual verification of -3 <= I3322 <= 1/3 on GW_1^{(3,2)}
    n_bi, rows_bi, rhs_bi, ip_bi = _build_bipartite_gw1_32()
    assert n_bi == cert["bipartite_gw1_shape"]["vars"] and len(rows_bi) == cert["bipartite_gw1_shape"]["eqs"]

    c_bi = [Fraction(0) for _ in range(n_bi)]
    for b in (0, 1):
        c_bi[ip_bi(0, 0, 0, b)] += I3322_COEFFS[("A", 0)]
    for a in (0, 1):
        c_bi[ip_bi(0, 0, a, 0)] += I3322_COEFFS[("B", 0)]
        c_bi[ip_bi(0, 1, a, 0)] += I3322_COEFFS[("B", 1)]
    for k, val in I3322_COEFFS.items():
        if k[0] == "AB":
            c_bi[ip_bi(k[1], k[2], 0, 0)] += val

    for key, sign, target in [
        ("dual_max_nz", +1, Fraction(1, 3)),
        ("dual_min_nz", -1, Fraction(3, 1)),
    ]:
        y_map = {int(r): Fraction(s) for r, s in cert[key]}
        aty = [Fraction(0) for _ in range(n_bi)]
        for r, yv in y_map.items():
            for col, val in rows_bi[r]:
                aty[col] += val * yv
        for j in range(n_bi):
            assert aty[j] >= sign * c_bi[j], f"Dual slack violation ({key}) at {j}"
        bound = sum(rhs_bi[r] * yv for r, yv in y_map.items())
        assert bound == target, f"Dual bound mismatch ({key}): {bound} != {target}"

    # 3. Pure-Fraction primal verification of W(P*) = -1/10 in GW_1^{marg,(3,(3,3,2),2)}
    n_tri, rows_tri, rhs_tri, ip_tri = _build_tripartite_gw1_332()
    assert n_tri == cert["tripartite_gw1_shape"]["vars"] and len(rows_tri) == cert["tripartite_gw1_shape"]["eqs"]

    x_vec = [Fraction(0) for _ in range(n_tri)]
    for j, s in cert["primal_nz"]:
        val = Fraction(s)
        assert val > 0
        x_vec[int(j)] = val

    for r, terms in enumerate(rows_tri):
        lhs = sum(val * x_vec[col] for col, val in terms)
        assert lhs == rhs_tri[r], f"Equality {r} residual nonzero"

    c_tri = [Fraction(0) for _ in range(n_tri)]
    const_tri = Fraction(0)

    def add_ab_c(ab_key, z, val: Fraction) -> None:
        nonlocal const_tri
        if z is None:
            if ab_key == ():
                const_tri += val
            elif ab_key[0] == "A":
                for b, cc in itertools.product((0, 1), repeat=2):
                    c_tri[ip_tri(ab_key[1], 0, 0, 0, b, cc)] += val
            elif ab_key[0] == "B":
                for a, cc in itertools.product((0, 1), repeat=2):
                    c_tri[ip_tri(0, ab_key[1], 0, a, 0, cc)] += val
            elif ab_key[0] == "AB":
                for cc in (0, 1):
                    c_tri[ip_tri(ab_key[1], ab_key[2], 0, 0, 0, cc)] += val
        else:
            if ab_key == ():
                for a, b in itertools.product((0, 1), repeat=2):
                    c_tri[ip_tri(0, 0, z, a, b, 0)] += val
            elif ab_key[0] == "A":
                for b in (0, 1):
                    c_tri[ip_tri(ab_key[1], 0, z, 0, b, 0)] += val
            elif ab_key[0] == "B":
                for a in (0, 1):
                    c_tri[ip_tri(0, ab_key[1], z, a, 0, 0)] += val
            elif ab_key[0] == "AB":
                c_tri[ip_tri(ab_key[1], ab_key[2], z, 0, 0, 0)] += val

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

    w_exact = const_tri + sum(c_tri[j] * x_vec[j] for j in range(n_tri))
    assert w_exact == Fraction(cert["W_exact_rat"])
    assert w_exact < 0

    print("PURE-STDLIB EXACT GW_1 NRH VERIFICATION: PASS")
    print("  16/16 bipartite local vertices satisfy V_CHSH in [0, 1]")
    print("  468/468 bipartite dual slacks >= 0: exact -3 <= I3322 <= 1/3 => U_{0|1} in [0, 1] on ALL GW_1^(3,2)")
    print("  256/256 tripartite local vertices satisfy W in [0, 1]")
    print(f"  3630/3630 tripartite GW_1^marg equalities == 0, x >= 0, W(P*) = {w_exact} ({float(w_exact):+.6f}) < 0")


if __name__ == "__main__":
    main()
