"""GRF Mathematical Verification Workbench (Phase A Certified).

Symbolic, MILP, and semidefinite-programming test suite evaluating candidate
relational-admissibility principles across the (2,2,2,2) correlation hierarchy:
    L (E2 / E4a)  subset  Q  subset  Q~ (Q^{1+AB})  subset  Q_1 (ML)  subset  NS (E1)

Phase A upgrades:
- Full 256-vertex two-copy Local Orthogonality (LO^2) exact MILP clique enumeration
  plus symbolic verification of both the 5-event PR clique and 10-event full-LO^2 clique.
- Cross-solver validation (CLARABEL vs. SCS) on the asymmetric Bell witness.
- Exact rational primal (Q^{1+AB}) and dual (Q_2) SDP certificates exported to
  `experiments/aq_exact_certificate.json` for solver-free SymPy verification.

Reproduces established quantum-foundations results and counterexamples
(Fine 1982; Tsirelson 1980; Popescu-Rohrlich 1994; Barrett-Kent-Pironio 2006;
Navascues-Pironio-Acin 2008; Fritz et al. 2013; Navascues et al. 2015).
No new physical law or quantum-theory derivation is claimed.

Requires Python 3.11+, numpy, scipy, sympy, cvxpy.
"""

from __future__ import annotations

import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import cvxpy as cp
import numpy as np
import sympy as sp
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import lil_matrix

HERE = Path(__file__).resolve().parent
OUT = HERE / "grf_workbench_results.json"
CERT_OUT = HERE / "aq_exact_certificate.json"

FEAS_TOL = -1e-6
INFEAS_TOL = -1e-4

# Two-copy PR-box Local Orthogonality (LO^2) 5-event clique (Fritz et al. 2013).
# Each event is ((a1, b1, x1, y1), (a2, b2, x2, y2)) with binary labels {0, 1}.
LO2_5_CLIQUE = [
    ((0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 1), (1, 1, 0, 0)),
    ((0, 1, 1, 1), (1, 1, 0, 1)),
    ((1, 1, 0, 0), (1, 0, 1, 1)),
    ((1, 1, 1, 0), (0, 0, 1, 0)),
]

# Full 256-vertex LO^2 10-event clique tightening isotropic threshold below v=0.75.
LO2_10_CLIQUE = [
    ((0, 0, 0, 0), (1, 1, 0, 0)),
    ((0, 0, 0, 1), (1, 0, 0, 0)),
    ((0, 0, 1, 0), (0, 0, 0, 1)),
    ((0, 1, 0, 0), (0, 1, 1, 0)),
    ((0, 1, 0, 1), (1, 0, 0, 0)),
    ((0, 1, 1, 0), (1, 1, 1, 0)),
    ((1, 0, 0, 0), (1, 0, 0, 1)),
    ((1, 0, 1, 1), (0, 0, 0, 0)),
    ((1, 1, 0, 1), (0, 1, 1, 1)),
    ((1, 1, 1, 0), (1, 1, 1, 0)),
]

# Asymmetric (2,2,2,2) Bell witness in Collins-Gisin coordinates:
# vec = [P_A(0|0), P_A(0|1), P_B(0|0), P_B(0|1), P(0,0|0,0), P(0,0|0,1), P(0,0|1,0), P(0,0|1,1)]
AQ_WITNESS_COEFFS = np.array([-8.0, -3.0, -4.0, -1.0, 4.0, 8.0, 7.0, -4.0])


# ---------------------------------------------------------------------------
# 1. Symbolic Verifications (SymPy)
# ---------------------------------------------------------------------------


def verify_e4a_shareability_symbolic() -> dict:
    """Symbolically verify conditional gluing from k=2 nonsignalling shareability."""
    q0 = {}
    q1 = {}
    for b0, b1 in itertools.product((0, 1), repeat=2):
        r = sp.Symbol(f"r_{b0}{b1}", positive=True)
        q0_0 = sp.Symbol(f"q0_0_{b0}{b1}", nonnegative=True)
        q1_0 = sp.Symbol(f"q1_0_{b0}{b1}", nonnegative=True)
        q0[(0, b0, b1)] = q0_0
        q0[(1, b0, b1)] = r - q0_0
        q1[(0, b0, b1)] = q1_0
        q1[(1, b0, b1)] = r - q1_0

    def r_sym(b0: int, b1: int) -> sp.Expr:
        return sp.simplify(q0[(0, b0, b1)] + q0[(1, b0, b1)])

    for b0, b1 in itertools.product((0, 1), repeat=2):
        diff_r = sp.simplify(
            (q0[(0, b0, b1)] + q0[(1, b0, b1)]) - (q1[(0, b0, b1)] + q1[(1, b0, b1)])
        )
        assert diff_r == 0

    joint = {}
    for a0, a1, b0, b1 in itertools.product((0, 1), repeat=4):
        joint[(a0, a1, b0, b1)] = q0[(a0, b0, b1)] * q1[(a1, b0, b1)] / r_sym(b0, b1)

    checks_passed = 0
    for a0, b0 in itertools.product((0, 1), repeat=2):
        marg = sp.simplify(sum(joint[(a0, a1, b0, b1)] for a1 in (0, 1) for b1 in (0, 1)))
        expected = sp.simplify(sum(q0[(a0, b0, b1)] for b1 in (0, 1)))
        assert sp.simplify(marg - expected) == 0
        checks_passed += 1

    for a0, b1 in itertools.product((0, 1), repeat=2):
        marg = sp.simplify(sum(joint[(a0, a1, b0, b1)] for a1 in (0, 1) for b0 in (0, 1)))
        expected = sp.simplify(sum(q0[(a0, b0, b1)] for b0 in (0, 1)))
        assert sp.simplify(marg - expected) == 0
        checks_passed += 1

    for a1, b0 in itertools.product((0, 1), repeat=2):
        marg = sp.simplify(sum(joint[(a0, a1, b0, b1)] for a0 in (0, 1) for b1 in (0, 1)))
        expected = sp.simplify(sum(q1[(a1, b0, b1)] for b1 in (0, 1)))
        assert sp.simplify(marg - expected) == 0
        checks_passed += 1

    for a1, b1 in itertools.product((0, 1), repeat=2):
        marg = sp.simplify(sum(joint[(a0, a1, b0, b1)] for a0 in (0, 1) for b0 in (0, 1)))
        expected = sp.simplify(sum(q1[(a1, b0, b1)] for b0 in (0, 1)))
        assert sp.simplify(marg - expected) == 0
        checks_passed += 1

    assert checks_passed == 16
    return {
        "marginal_identities_verified": checks_passed,
        "joint_construction": "q(a0,a1,b0,b1) = q0(a0,b0,b1)*q1(a1,b0,b1)/r(b0,b1)",
        "implies_local_polytope_collapse": True,
    }


def are_locally_orthogonal_2copy(e1: tuple, e2: tuple) -> bool:
    """Return True iff two 2-copy events conflict on at least one party/copy setting."""
    (a1, b1, x1, y1), (a2, b2, x2, y2) = e1
    (A1, B1, X1, Y1), (A2, B2, X2, Y2) = e2
    return (
        (x1 == X1 and a1 != A1)
        or (y1 == Y1 and b1 != B1)
        or (x2 == X2 and a2 != A2)
        or (y2 == Y2 and b2 != B2)
    )


def verify_lo2_cliques_symbolic() -> dict:
    """Symbolically verify both the 5-event and 10-event LO^2 cliques."""
    # 1. 5-event PR-support clique
    pairs_5 = 0
    for i in range(len(LO2_5_CLIQUE)):
        for j in range(i + 1, len(LO2_5_CLIQUE)):
            assert are_locally_orthogonal_2copy(LO2_5_CLIQUE[i], LO2_5_CLIQUE[j])
            pairs_5 += 1
    assert pairs_5 == 10

    v = sp.Symbol("v", real=True)
    for (a1, b1, x1, y1), (a2, b2, x2, y2) in LO2_5_CLIQUE:
        assert (a1 ^ b1) == (x1 * y1)
        assert (a2 ^ b2) == (x2 * y2)

    i_5 = sp.simplify(5 * ((1 + v) / 4) ** 2)
    assert i_5.subs(v, 1) == sp.Rational(5, 4)
    assert i_5.subs(v, sp.Rational(4, 5)) == sp.Rational(81, 80)
    assert i_5.subs(v, sp.Rational(3, 4)) == sp.Rational(245, 256)
    roots_5 = [r for r in sp.solve(sp.Eq(i_5, 1), v) if r > 0]
    assert len(roots_5) == 1
    v_crit_5 = sp.simplify(roots_5[0])
    assert sp.simplify(v_crit_5 - (4 * sp.sqrt(5) / 5 - 1)) == 0

    # 2. 10-event full-graph LO^2 clique
    pairs_10 = 0
    for i in range(len(LO2_10_CLIQUE)):
        for j in range(i + 1, len(LO2_10_CLIQUE)):
            assert are_locally_orthogonal_2copy(LO2_10_CLIQUE[i], LO2_10_CLIQUE[j])
            pairs_10 += 1
    assert pairs_10 == 45

    p_win = (1 + v) / 4
    p_lose = (1 - v) / 4
    i_10 = sp.Integer(0)
    for (a1, b1, x1, y1), (a2, b2, x2, y2) in LO2_10_CLIQUE:
        f1 = p_win if (a1 ^ b1) == (x1 * y1) else p_lose
        f2 = p_win if (a2 ^ b2) == (x2 * y2) else p_lose
        i_10 += f1 * f2
    i_10 = sp.simplify(i_10)
    assert sp.simplify(i_10 - (5 + 2 * v + 3 * v**2) / 8) == 0
    assert i_10.subs(v, sp.Rational(3, 4)) == sp.Rational(131, 128)
    assert i_10.subs(v, sp.Rational(715, 1000)) < 1
    roots_10 = [r for r in sp.solve(sp.Eq(i_10, 1), v) if r > 0]
    assert len(roots_10) == 1
    v_crit_10 = sp.simplify(roots_10[0])
    assert sp.simplify(v_crit_10 - (sp.sqrt(10) - 1) / 3) == 0

    return {
        "clique_5": {
            "clique_size": 5,
            "orthogonal_pairs_verified": pairs_5,
            "symbolic_formula": str(i_5),
            "value_at_v_1_pr_box": str(i_5.subs(v, 1)),
            "value_at_v_4_5": str(i_5.subs(v, sp.Rational(4, 5))),
            "value_at_v_3_4": str(i_5.subs(v, sp.Rational(3, 4))),
            "exact_v_crit": str(v_crit_5),
            "v_crit_numeric": float(v_crit_5.evalf()),
        },
        "clique_10_full_lo2": {
            "clique_size": 10,
            "orthogonal_pairs_verified": pairs_10,
            "symbolic_formula": str(i_10),
            "value_at_v_3_4": str(i_10.subs(v, sp.Rational(3, 4))),
            "exact_v_crit": str(v_crit_10),
            "v_crit_numeric": float(v_crit_10.evalf()),
            "chsh_crit_numeric": float((4 * v_crit_10).evalf()),
        },
    }


# ---------------------------------------------------------------------------
# 2. Full 256-Vertex LO^2 Exact MILP Clique Solver
# ---------------------------------------------------------------------------


def _build_full_lo2_graph():
    ev1 = list(itertools.product((0, 1), repeat=4))  # (a, b, x, y)
    ev2 = [(e1, e2) for e1 in ev1 for e2 in ev1]
    n = len(ev2)
    non_edges = [
        (i, j)
        for i in range(n)
        for j in range(i + 1, n)
        if not are_locally_orthogonal_2copy(ev2[i], ev2[j])
    ]
    a_mat = lil_matrix((len(non_edges), n), dtype=float)
    for row, (i, j) in enumerate(non_edges):
        a_mat[row, i] = 1.0
        a_mat[row, j] = 1.0
    cons = LinearConstraint(a_mat.tocsc(), -np.inf, np.ones(len(non_edges)))
    return ev2, cons


_EV2_LIST, _LO2_MILP_CONS = _build_full_lo2_graph()


def full_lo2_max_clique(p: np.ndarray) -> tuple[float, int]:
    """Solve exact maximum-weight clique over the full 256-vertex LO^2 graph."""
    weights = np.array(
        [
            float(p[x1, y1, a1, b1]) * float(p[x2, y2, a2, b2])
            for (a1, b1, x1, y1), (a2, b2, x2, y2) in _EV2_LIST
        ],
        dtype=float,
    )
    n = len(_EV2_LIST)
    res = milp(
        c=-weights,
        integrality=np.ones(n),
        bounds=Bounds(0, 1),
        constraints=_LO2_MILP_CONS,
    )
    assert res.success, f"LO^2 MILP failed: {res.message}"
    chosen = [i for i in range(n) if res.x[i] > 0.5]
    for i in range(len(chosen)):
        for j in range(i + 1, len(chosen)):
            assert are_locally_orthogonal_2copy(_EV2_LIST[chosen[i]], _EV2_LIST[chosen[j]])
    return float(sum(weights[i] for i in chosen)), len(chosen)


# ---------------------------------------------------------------------------
# 3. NPA Hierarchy SDP Engine & Exact Rational Certificate Builder
# ---------------------------------------------------------------------------


def _collapse_tuple(tup: tuple[int, ...]) -> tuple[int, ...]:
    out: list[int] = []
    for x in tup:
        if not out or out[-1] != x:
            out.append(x)
    return tuple(out)


def _word_mul(w1: tuple[tuple[int, ...], tuple[int, ...]], w2: tuple[tuple[int, ...], tuple[int, ...]]):
    return (_collapse_tuple(w1[0] + w2[0]), _collapse_tuple(w1[1] + w2[1]))


def _word_dag(w: tuple[tuple[int, ...], tuple[int, ...]]):
    return (w[0][::-1], w[1][::-1])


def _word_canon_real(w: tuple[tuple[int, ...], tuple[int, ...]]):
    return min(w, _word_dag(w))


def build_npa_basis(level: str) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    ident = ((), ())
    a0, a1 = ((0,), ()), ((1,), ())
    b0, b1 = ((), (0,)), ((), (1,))
    s1 = [ident, a0, a1, b0, b1]
    if level == "1":
        return s1
    s1ab = s1 + [_word_mul(a, b) for a in (a0, a1) for b in (b0, b1)]
    if level == "1+AB":
        return s1ab
    if level == "2":
        return s1ab + [
            _word_mul(a0, a1),
            _word_mul(a1, a0),
            _word_mul(b0, b1),
            _word_mul(b1, b0),
        ]
    raise ValueError(f"Unsupported NPA level: {level}")


def npa_basis_matrices(level: str):
    """Build explicit disjoint-support basis (F0, Fk) and linear inequalities."""
    basis = build_npa_basis(level)
    n = len(basis)
    ident = ((), ())
    monomials: dict = {}
    pair_word = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            w = _word_canon_real(_word_mul(_word_dag(basis[i]), basis[j]))
            if w not in monomials:
                monomials[w] = len(monomials)
            pair_word[i][j] = pair_word[j][i] = w

    free_words = [w for w in monomials if w != ident]
    w2k = {w: k for k, w in enumerate(free_words)}
    m = len(free_words)
    f0 = np.zeros((n, n), dtype=int)
    fk = [np.zeros((n, n), dtype=int) for _ in range(m)]
    for i in range(n):
        for j in range(n):
            w = pair_word[i][j]
            if w == ident:
                f0[i, j] = 1
            else:
                fk[w2k[w]][i, j] = 1

    # Verify disjoint support covering every entry of the n x n matrix
    total_supp = f0.copy()
    for f in fk:
        total_supp += f
    assert np.all(total_supp == 1)

    a_rows = []
    b_vals = []
    for x, yi, a, b in itertools.product((0, 1), repeat=4):
        row = np.zeros(m, dtype=int)
        ix, iy, ixy = w2k[((x,), ())], w2k[((), (yi,))], w2k[((x,), (yi,))]
        if (a, b) == (0, 0):
            b0 = 0
            row[ixy] = -1
        elif (a, b) == (0, 1):
            b0 = 0
            row[ix] = -1
            row[ixy] = 1
        elif (a, b) == (1, 0):
            b0 = 0
            row[iy] = -1
            row[ixy] = 1
        else:
            b0 = 1
            row[ix] = 1
            row[iy] = 1
            row[ixy] = -1
        a_rows.append(row)
        b_vals.append(b0)

    c_ext = np.zeros(m, dtype=int)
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
    for coeff, w in zip(AQ_WITNESS_COEFFS.astype(int), cg_words):
        c_ext[w2k[w]] = coeff

    return n, m, free_words, w2k, f0, fk, np.array(a_rows), np.array(b_vals), c_ext


def _build_npa_sdp(level: str):
    n, m, _, w2k, f0, fk, a_mat, b_vec, _ = npa_basis_matrices(level)
    y = cp.Variable(m)
    gamma = f0 + sum(y[k] * fk[k] for k in range(m))

    def p_expr(a: int, b: int, x: int, y_in: int):
        ax = y[w2k[((x,), ())]]
        by = y[w2k[((), (y_in,))]]
        axby = y[w2k[((x,), (y_in,))]]
        if (a, b) == (0, 0):
            return axby
        if (a, b) == (0, 1):
            return ax - axby
        if (a, b) == (1, 0):
            return by - axby
        return 1.0 - ax - by + axby

    cg_vec = cp.hstack([
        y[w2k[((0,), ())]],
        y[w2k[((1,), ())]],
        y[w2k[((), (0,))]],
        y[w2k[((), (1,))]],
        y[w2k[((0,), (0,))]],
        y[w2k[((0,), (1,))]],
        y[w2k[((1,), (0,))]],
        y[w2k[((1,), (1,))]],
    ])
    return n, y, w2k, gamma, p_expr, cg_vec, a_mat, b_vec


def _solve_sdp(prob: cp.Problem, preferred_solver=cp.CLARABEL) -> float:
    order = (
        [(cp.CLARABEL, {}), (cp.SCS, {"eps": 1e-9})]
        if preferred_solver == cp.CLARABEL
        else [(cp.SCS, {"eps": 1e-9}), (cp.CLARABEL, {})]
    )
    best_inaccurate = None
    for solver, kwargs in order:
        try:
            val = prob.solve(solver=solver, **kwargs)
            if prob.status == cp.OPTIMAL and val is not None:
                return float(val)
            if prob.status == cp.OPTIMAL_INACCURATE and val is not None and best_inaccurate is None:
                best_inaccurate = float(val)
        except cp.SolverError:
            continue
    if best_inaccurate is not None:
        return best_inaccurate
    raise RuntimeError(f"SDP solver failed with status {prob.status}")


def cg_from_table(p: np.ndarray) -> np.ndarray:
    """Extract 8-dim Collins-Gisin vector from (2,2,2,2) behavior table p[x, y, a, b]."""
    pa0 = p[0, 0, 0, 0] + p[0, 0, 0, 1]
    pa1 = p[1, 0, 0, 0] + p[1, 0, 0, 1]
    pb0 = p[0, 0, 0, 0] + p[0, 0, 1, 0]
    pb1 = p[0, 1, 0, 0] + p[0, 1, 1, 0]
    return np.array(
        [pa0, pa1, pb0, pb1, p[0, 0, 0, 0], p[0, 1, 0, 0], p[1, 0, 0, 0], p[1, 1, 0, 0]],
        dtype=float,
    )


def table_from_cg(cg: np.ndarray) -> np.ndarray:
    """Reconstruct full (2,2,2,2) nonsignalling table p[x, y, a, b] from Collins-Gisin vector."""
    pa = [cg[0], cg[1]]
    pb = [cg[2], cg[3]]
    p00 = [[cg[4], cg[5]], [cg[6], cg[7]]]
    p = np.zeros((2, 2, 2, 2), dtype=float)
    for x in (0, 1):
        for y in (0, 1):
            p[x, y, 0, 0] = p00[x][y]
            p[x, y, 0, 1] = pa[x] - p00[x][y]
            p[x, y, 1, 0] = pb[y] - p00[x][y]
            p[x, y, 1, 1] = 1.0 - pa[x] - pb[y] + p00[x][y]
    return p


def npa_membership_margin(p: np.ndarray, level: str) -> float:
    """Compute max t such that Gamma(y) - t*I >= 0 subject to observed marginals."""
    n, _, _, gamma, _, cg_vec, _, _ = _build_npa_sdp(level)
    t = cp.Variable()
    cg_obs = cg_from_table(p)
    prob = cp.Problem(cp.Maximize(t), [gamma - t * np.eye(n) >> 0, cg_vec == cg_obs])
    return _solve_sdp(prob)


def run_npa_calibration() -> dict:
    """Verify NPA SDP engine against Hardy's paradox and the CHSH Tsirelson bound."""
    hardy_exact = (5.0 * math.sqrt(5.0) - 11.0) / 2.0
    hardy_vals = {}
    for lvl in ("1", "1+AB", "2"):
        _, _, _, gamma, p_expr, _, _, _ = _build_npa_sdp(lvl)
        cons = [gamma >> 0]
        for x, y_in, a, b in itertools.product((0, 1), repeat=4):
            cons.append(p_expr(a, b, x, y_in) >= 0)
        cons += [
            p_expr(0, 0, 0, 0) == 0,
            p_expr(0, 1, 1, 0) == 0,
            p_expr(1, 0, 0, 1) == 0,
        ]
        prob = cp.Problem(cp.Maximize(p_expr(0, 0, 1, 1)), cons)
        hardy_vals[lvl] = _solve_sdp(prob)

    assert hardy_vals["1"] > 0.10
    assert abs(hardy_vals["2"] - hardy_exact) < 1e-5

    v_tsir = 1.0 / math.sqrt(2.0)
    p_tsir = isotropic_box(v_tsir)
    p_above = isotropic_box(v_tsir + 0.01)
    for lvl in ("1", "1+AB", "2"):
        assert npa_membership_margin(p_tsir, lvl) >= FEAS_TOL
        assert npa_membership_margin(p_above, lvl) < -1e-3

    return {
        "hardy_exact_Q": hardy_exact,
        "hardy_Q1": hardy_vals["1"],
        "hardy_Q1_AB": hardy_vals["1+AB"],
        "hardy_Q2": hardy_vals["2"],
        "chsh_tsirelson_calibrated": True,
    }


def build_exact_aq_certificate() -> tuple[np.ndarray, dict]:
    """Cross-validate witness across CLARABEL & SCS and emit exact rational certificates."""
    cross_solver = {}
    for lvl in ("1", "1+AB", "2"):
        _, _, _, gamma, p_expr, cg_vec, _, _ = _build_npa_sdp(lvl)
        cons = [gamma >> 0] + [
            p_expr(a, b, x, y_in) >= 0 for x, y_in, a, b in itertools.product((0, 1), repeat=4)
        ]
        prob = cp.Problem(cp.Maximize(AQ_WITNESS_COEFFS @ cg_vec), cons)
        v_clar = float(prob.solve(solver=cp.CLARABEL))
        assert prob.status == cp.OPTIMAL
        v_scs = float(prob.solve(solver=cp.SCS, eps=1e-9))
        assert prob.status == cp.OPTIMAL
        assert abs(v_clar - v_scs) < 1e-5, f"Solver mismatch on {lvl}: {v_clar} vs {v_scs}"
        cross_solver[lvl] = {"CLARABEL": v_clar, "SCS": v_scs, "abs_diff": abs(v_clar - v_scs)}

    assert cross_solver["1+AB"]["CLARABEL"] - cross_solver["2"]["CLARABEL"] > 1e-3

    # 1. Exact rational strict-interior PRIMAL certificate in Q^{1+AB}
    n1, m1, fw1, w2k1, f0_1, fk_1, a1, b1, c1 = npa_basis_matrices("1+AB")
    y_var = cp.Variable(m1)
    g1_expr = f0_1 + sum(y_var[k] * fk_1[k] for k in range(m1))
    prob_p = cp.Problem(
        cp.Maximize(c1 @ y_var),
        [g1_expr - 1e-5 * np.eye(n1) >> 0, b1 - a1 @ y_var >= 1e-4],
    )
    prob_p.solve(solver=cp.CLARABEL)
    assert prob_p.status == cp.OPTIMAL

    y_rat = [sp.Rational(Fraction(float(v)).limit_denominator(10**8)) for v in y_var.value]
    g1_rat = sp.Matrix(f0_1.tolist())
    for k in range(m1):
        g1_rat += y_rat[k] * sp.Matrix(fk_1[k].tolist())
    _, dp = g1_rat.LDLdecomposition()
    dp_diag = [dp[i, i] for i in range(n1)]
    assert all(d > 0 for d in dp_diag)
    probs_rat = [
        sp.Rational(int(b1[r])) - sum(sp.Rational(int(a1[r, k])) * y_rat[k] for k in range(m1))
        for r in range(16)
    ]
    assert all(p > 0 for p in probs_rat)
    l_cert = sum(sp.Rational(int(c1[k])) * y_rat[k] for k in range(m1))

    # 2. Exact rational strict-interior DUAL certificate for Q_2
    n2, m2, fw2, _, f0_2, fk_2, a2, b2, c2 = npa_basis_matrices("2")
    z_var = cp.Variable((n2, n2), symmetric=True)
    lam_var = cp.Variable(16, nonneg=True)
    dual_cons = [z_var - 1e-5 * np.eye(n2) >> 0] + [
        cp.sum(cp.multiply(z_var, fk_2[k])) - lam_var @ a2[:, k] == -c2[k] for k in range(m2)
    ]
    prob_d = cp.Problem(cp.Minimize(cp.sum(cp.multiply(z_var, f0_2)) + lam_var @ b2), dual_cons)
    prob_d.solve(solver=cp.CLARABEL)
    assert prob_d.status == cp.OPTIMAL

    lam_rat = [
        sp.Rational(Fraction(max(0.0, float(v))).limit_denominator(10**8)) for v in lam_var.value
    ]
    z_num = 0.5 * (z_var.value + z_var.value.T)
    z_rat = sp.Matrix(
        [[sp.Rational(Fraction(float(z_num[i, j])).limit_denominator(10**8)) for j in range(n2)] for i in range(n2)]
    )
    for i in range(n2):
        for j in range(i + 1, n2):
            z_rat[j, i] = z_rat[i, j]

    # Exact disjoint-support rational projection onto the affine dual subspace
    for k in range(m2):
        target = sp.Rational(int(-c2[k])) + sum(
            lam_rat[r] * sp.Rational(int(a2[r, k])) for r in range(16)
        )
        supp = [(i, j) for i in range(n2) for j in range(n2) if fk_2[k][i, j] == 1]
        curr = sum(z_rat[i, j] for i, j in supp)
        diff = (target - curr) / len(supp)
        for i, j in supp:
            z_rat[i, j] += diff

    assert z_rat == z_rat.T
    _, dd = z_rat.LDLdecomposition()
    dd_diag = [dd[i, i] for i in range(n2)]
    assert all(d > 0 for d in dd_diag)
    u_cert = sum(z_rat[i, j] for i in range(n2) for j in range(n2) if f0_2[i, j] == 1) + sum(
        lam_rat[r] * sp.Rational(int(b2[r])) for r in range(16)
    )

    assert l_cert > u_cert, f"Rational separation failed: {float(l_cert)} <= {float(u_cert)}"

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
    cg_rat = [y_rat[w2k1[w]] for w in cg_words]
    p_cert = table_from_cg(np.array([float(v) for v in cg_rat], dtype=float))

    cert_payload = {
        "witness_coefficients_cg": [int(v) for v in AQ_WITNESS_COEFFS],
        "primal_level": "1+AB",
        "primal_y_rat": [str(v) for v in y_rat],
        "primal_cg_rat": [str(v) for v in cg_rat],
        "L_cert_rat": str(l_cert),
        "L_cert_float": float(l_cert),
        "dual_level": "2",
        "dual_Z_rat": [[str(z_rat[i, j]) for j in range(n2)] for i in range(n2)],
        "dual_lambda_rat": [str(v) for v in lam_rat],
        "U_cert_rat": str(u_cert),
        "U_cert_float": float(u_cert),
        "exact_gap_rat": str(l_cert - u_cert),
        "exact_gap_float": float(l_cert - u_cert),
    }
    CERT_OUT.write_text(json.dumps(cert_payload, indent=2) + "\n")

    return p_cert, {
        "cross_solver": cross_solver,
        "L_cert_float": float(l_cert),
        "U_cert_float": float(u_cert),
        "exact_gap_float": float(l_cert - u_cert),
        "primal_min_ldl_pivot": min(float(d) for d in dp_diag),
        "dual_min_ldl_pivot": min(float(d) for d in dd_diag),
        "certificate_file": CERT_OUT.name,
    }


# ---------------------------------------------------------------------------
# 4. Canonical Behaviors and Unified Benchmark Evaluation
# ---------------------------------------------------------------------------


def isotropic_box(v: float) -> np.ndarray:
    """Isotropic CHSH box p[x, y, a, b] at visibility v in [0, 1]."""
    p = np.zeros((2, 2, 2, 2), dtype=float)
    for x, y, a, b in itertools.product((0, 1), repeat=4):
        p[x, y, a, b] = (1.0 - v) / 4.0 + (v / 2.0 if (a ^ b) == (x * y) else 0.0)
    return p


def nonsignalling_error(p: np.ndarray) -> float:
    err = 0.0
    for x, a in itertools.product((0, 1), repeat=2):
        err = max(err, abs(float(p[x, 0, a, :].sum() - p[x, 1, a, :].sum())))
    for y, b in itertools.product((0, 1), repeat=2):
        err = max(err, abs(float(p[0, y, :, b].sum() - p[1, y, :, b].sum())))
    return err


def chsh_value(p: np.ndarray) -> float:
    e = {}
    for x, y in itertools.product((0, 1), repeat=2):
        e[(x, y)] = sum(
            ((-1) ** (a + b)) * float(p[x, y, a, b])
            for a, b in itertools.product((0, 1), repeat=2)
        )
    return e[(0, 0)] + e[(0, 1)] + e[(1, 0)] - e[(1, 1)]


def contextual_fraction_lp(p: np.ndarray) -> float:
    """Compute contextual fraction CF(p) = 1 - max sum(lambda) s.t. A*lambda <= p."""
    ctx = list(itertools.product((0, 1), repeat=2))
    outs = list(itertools.product((0, 1), repeat=2))
    assign = list(itertools.product((0, 1), repeat=4))
    a_mat = []
    p_vec = []
    for x, y in ctx:
        for a, b in outs:
            a_mat.append([int(s[x] == a and s[2 + y] == b) for s in assign])
            p_vec.append(float(p[x, y, a, b]))
    sol = linprog(
        -np.ones(16),
        A_ub=np.array(a_mat, dtype=float),
        b_ub=np.array(p_vec, dtype=float),
        bounds=(0, None),
        method="highs",
    )
    assert sol.success, sol.message
    return float(1.0 + sol.fun)


def lo2_5event_sum(p: np.ndarray) -> float:
    total = 0.0
    for (a1, b1, x1, y1), (a2, b2, x2, y2) in LO2_5_CLIQUE:
        total += float(p[x1, y1, a1, b1]) * float(p[x2, y2, a2, b2])
    return total


def evaluate_behavior(name: str, p: np.ndarray) -> dict:
    norm_err = max(abs(float(p[x, y].sum()) - 1.0) for x, y in itertools.product((0, 1), repeat=2))
    min_prob = float(p.min())
    ns_err = nonsignalling_error(p)
    assert norm_err < 1e-6
    assert min_prob >= -1e-7
    assert ns_err < 1e-6

    cf = contextual_fraction_lp(p)
    lo2_5 = lo2_5event_sum(p)
    lo2_full, lo2_full_k = full_lo2_max_clique(p)
    m1 = npa_membership_margin(p, "1")
    m1ab = npa_membership_margin(p, "1+AB")
    m2 = npa_membership_margin(p, "2")

    return {
        "name": name,
        "normalization_error": norm_err,
        "min_probability": min_prob,
        "nonsignalling_error": ns_err,
        "CHSH": chsh_value(p),
        "contextual_fraction_LP": round(cf, 10),
        "in_L_E2_E4a": bool(cf <= 1e-7),
        "lo2_5event_sum": round(lo2_5, 10),
        "passes_lo2_5event": bool(lo2_5 <= 1.0 + 1e-7),
        "lo2_full_256_max": round(lo2_full, 10),
        "lo2_full_clique_size": lo2_full_k,
        "passes_lo2_full": bool(lo2_full <= 1.0 + 1e-7),
        "npa_1_margin": round(m1, 8),
        "in_Q1": bool(m1 >= FEAS_TOL),
        "npa_1ab_margin": round(m1ab, 8),
        "in_almost_quantum": bool(m1ab >= FEAS_TOL),
        "npa_2_margin": round(m2, 8),
        "in_Q2": bool(m2 >= FEAS_TOL),
    }


def main() -> None:
    sym_e4a = verify_e4a_shareability_symbolic()
    sym_lo2 = verify_lo2_cliques_symbolic()
    cal = run_npa_calibration()
    p_cert, cert_summary = build_exact_aq_certificate()

    behaviors = [
        ("white_noise_v0", isotropic_box(0.0)),
        ("classical_chsh_boundary_v0.5", isotropic_box(0.5)),
        ("quantum_tsirelson_v1_sqrt2", isotropic_box(1.0 / math.sqrt(2.0))),
        ("almost_quantum_exact_cert", p_cert),
        ("isotropic_full_lo2_gap_v0.715", isotropic_box(0.715)),
        ("isotropic_5event_only_v0.75", isotropic_box(0.75)),
        ("isotropic_postquantum_v0.8", isotropic_box(0.8)),
        ("pr_box_v1.0", isotropic_box(1.0)),
    ]

    rows = [evaluate_behavior(name, p) for name, p in behaviors]
    by_name = {r["name"]: r for r in rows}

    # Hierarchy assertions
    assert by_name["white_noise_v0"]["in_L_E2_E4a"] is True
    assert by_name["classical_chsh_boundary_v0.5"]["in_L_E2_E4a"] is True

    qt = by_name["quantum_tsirelson_v1_sqrt2"]
    assert qt["in_L_E2_E4a"] is False and qt["in_Q2"] is True and qt["passes_lo2_full"] is True

    aq = by_name["almost_quantum_exact_cert"]
    assert aq["passes_lo2_full"] is True
    assert aq["in_Q1"] is True and aq["in_almost_quantum"] is True
    assert aq["npa_2_margin"] < INFEAS_TOL and aq["in_Q2"] is False

    v715 = by_name["isotropic_full_lo2_gap_v0.715"]
    assert v715["passes_lo2_full"] is True and v715["in_Q1"] is False

    v75 = by_name["isotropic_5event_only_v0.75"]
    assert v75["passes_lo2_5event"] is True and v75["passes_lo2_full"] is False
    assert v75["lo2_full_256_max"] > 1.02 and v75["in_Q1"] is False

    v80 = by_name["isotropic_postquantum_v0.8"]
    assert v80["passes_lo2_5event"] is False and v80["passes_lo2_full"] is False

    pr = by_name["pr_box_v1.0"]
    assert pr["passes_lo2_5event"] is False and pr["passes_lo2_full"] is False

    payload = {
        "symbolic_e4a_shareability": sym_e4a,
        "symbolic_e4b_lo2_cliques": sym_lo2,
        "npa_calibration": cal,
        "exact_aq_certificate_summary": cert_summary,
        "almost_quantum_cert_cg": cg_from_table(p_cert).round(10).tolist(),
        "benchmarks": rows,
    }
    OUT.write_text(json.dumps(payload, indent=2) + "\n")

    print(
        f"{'Behavior':30s} | {'CHSH':>6s} | {'CF':>6s} | {'LO2_5':>6s} | "
        f"{'LO2_full':>8s} | {'E2/L':>4s} | {'Q~':>4s} | {'Q2':>4s}"
    )
    print("-" * 88)
    for r in rows:
        print(
            f"{r['name']:30s} | {r['CHSH']:6.4f} | {r['contextual_fraction_LP']:6.4f} | "
            f"{r['lo2_5event_sum']:6.4f} | {r['lo2_full_256_max']:8.4f} | "
            f"{str(r['in_L_E2_E4a']):>4s} | {str(r['in_almost_quantum']):>4s} | {str(r['in_Q2']):>4s}"
        )


if __name__ == "__main__":
    main()
