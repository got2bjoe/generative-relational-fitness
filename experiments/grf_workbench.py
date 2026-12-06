"""GRF Mathematical Verification Workbench.

Symbolic and semidefinite-programming test suite evaluating candidate E4
relational-admissibility principles across the (2,2,2,2) correlation hierarchy:
    L (E2 / E4a)  subset  Q  subset  Q~ (Q^{1+AB})  subset  Q_1 (ML)  subset  NS (E1)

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
from pathlib import Path

import cvxpy as cp
import numpy as np
import sympy as sp
from scipy.optimize import linprog

OUT = Path(__file__).resolve().parent / "grf_workbench_results.json"

FEAS_TOL = -1e-6
INFEAS_TOL = -1e-4

# Two-copy PR-box Local Orthogonality (LO^2) 5-event clique (Fritz et al. 2013).
# Each event is ((a1, b1, x1, y1), (a2, b2, x2, y2)) with binary labels {0, 1}.
LO2_CLIQUE = [
    ((0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 1), (1, 1, 0, 0)),
    ((0, 1, 1, 1), (1, 1, 0, 1)),
    ((1, 1, 0, 0), (1, 0, 1, 1)),
    ((1, 1, 1, 0), (0, 0, 1, 0)),
]

# Asymmetric (2,2,2,2) Bell witness in Collins-Gisin coordinates:
# vec = [P_A(0|0), P_A(0|1), P_B(0|0), P_B(0|1), P(0,0|0,0), P(0,0|0,1), P(0,0|1,0), P(0,0|1,1)]
AQ_WITNESS_COEFFS = np.array([-8.0, -3.0, -4.0, -1.0, 4.0, 8.0, 7.0, -4.0])


# ---------------------------------------------------------------------------
# 1. Symbolic Verifications (SymPy)
# ---------------------------------------------------------------------------


def verify_e4a_shareability_symbolic() -> dict:
    """Symbolically verify conditional gluing from k=2 nonsignalling shareability.

    Given a 3-party extension Q(a, b1, b2 | x, y1, y2) evaluated at (y1, y2) = (0, 1),
    let q_x(a, b0, b1) = Q(a, b0, b1 | x, 0, 1). Under Alice->Bob nonsignalling,
    r(b0, b1) := sum_a q_0(a, b0, b1) = sum_a q_1(a, b0, b1), and by bipartite
    reduction + Bob-to-Bob nonsignalling:
        sum_{b1} q_x(a, b0, b1) = P(a, b0 | x, 0),
        sum_{b0} q_x(a, b0, b1) = P(a, b1 | x, 1).
    Then Fine's joint distribution
        q(a0, a1, b0, b1) = q_0(a0, b0, b1) * q_1(a1, b0, b1) / r(b0, b1)
    reproduces all four bipartite marginals P(a_x, b_y | x, y) identically.
    """
    q0 = {}
    q1 = {}
    for b0, b1 in itertools.product((0, 1), repeat=2):
        # Parameterize q_0(0, b0, b1) and q_1(0, b0, b1) freely, and set
        # q_x(1, b0, b1) = r(b0, b1) - q_x(0, b0, b1) so sum_a q_0 = sum_a q_1 = r(b0, b1)
        r = sp.Symbol(f"r_{b0}{b1}", positive=True)
        q0_0 = sp.Symbol(f"q0_0_{b0}{b1}", nonnegative=True)
        q1_0 = sp.Symbol(f"q1_0_{b0}{b1}", nonnegative=True)
        q0[(0, b0, b1)] = q0_0
        q0[(1, b0, b1)] = r - q0_0
        q1[(0, b0, b1)] = q1_0
        q1[(1, b0, b1)] = r - q1_0

    def r_sym(b0: int, b1: int) -> sp.Expr:
        return sp.simplify(q0[(0, b0, b1)] + q0[(1, b0, b1)])

    # Verify sum_a q_0 == sum_a q_1 symbolically
    for b0, b1 in itertools.product((0, 1), repeat=2):
        diff_r = sp.simplify(
            (q0[(0, b0, b1)] + q0[(1, b0, b1)]) - (q1[(0, b0, b1)] + q1[(1, b0, b1)])
        )
        assert diff_r == 0, f"Alice->Bob nonsignalling mismatch: {diff_r}"

    joint = {}
    for a0, a1, b0, b1 in itertools.product((0, 1), repeat=4):
        joint[(a0, a1, b0, b1)] = q0[(a0, b0, b1)] * q1[(a1, b0, b1)] / r_sym(b0, b1)

    # Check all 4 bipartite marginals P(a_x, b_y | x, y)
    checks_passed = 0
    for a0, b0 in itertools.product((0, 1), repeat=2):
        marg = sp.simplify(
            sum(joint[(a0, a1, b0, b1)] for a1 in (0, 1) for b1 in (0, 1))
        )
        expected = sp.simplify(sum(q0[(a0, b0, b1)] for b1 in (0, 1)))
        assert sp.simplify(marg - expected) == 0
        checks_passed += 1

    for a0, b1 in itertools.product((0, 1), repeat=2):
        marg = sp.simplify(
            sum(joint[(a0, a1, b0, b1)] for a1 in (0, 1) for b0 in (0, 1))
        )
        expected = sp.simplify(sum(q0[(a0, b0, b1)] for b0 in (0, 1)))
        assert sp.simplify(marg - expected) == 0
        checks_passed += 1

    for a1, b0 in itertools.product((0, 1), repeat=2):
        marg = sp.simplify(
            sum(joint[(a0, a1, b0, b1)] for a0 in (0, 1) for b1 in (0, 1))
        )
        expected = sp.simplify(sum(q1[(a1, b0, b1)] for b1 in (0, 1)))
        assert sp.simplify(marg - expected) == 0
        checks_passed += 1

    for a1, b1 in itertools.product((0, 1), repeat=2):
        marg = sp.simplify(
            sum(joint[(a0, a1, b0, b1)] for a0 in (0, 1) for b0 in (0, 1))
        )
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


def verify_lo2_clique_symbolic() -> dict:
    """Verify the 5-event LO^2 clique and its symbolic isotropic visibility bound."""
    pair_count = 0
    for i in range(len(LO2_CLIQUE)):
        for j in range(i + 1, len(LO2_CLIQUE)):
            assert are_locally_orthogonal_2copy(LO2_CLIQUE[i], LO2_CLIQUE[j]), (
                f"Events {i} and {j} are not locally orthogonal!"
            )
            pair_count += 1
    assert pair_count == 10

    v = sp.Symbol("v", real=True)
    # On isotropic P_v, every event with a^b == x*y has probability (1 + v)/4
    for (a1, b1, x1, y1), (a2, b2, x2, y2) in LO2_CLIQUE:
        assert (a1 ^ b1) == (x1 * y1)
        assert (a2 ^ b2) == (x2 * y2)

    i_lo2 = sp.simplify(5 * ((1 + v) / 4) ** 2)
    val_1 = i_lo2.subs(v, 1)
    val_4_5 = i_lo2.subs(v, sp.Rational(4, 5))
    val_3_4 = i_lo2.subs(v, sp.Rational(3, 4))
    val_tsir = sp.simplify(i_lo2.subs(v, 1 / sp.sqrt(2)))

    assert val_1 == sp.Rational(5, 4) and val_1 > 1
    assert val_4_5 == sp.Rational(81, 80) and val_4_5 > 1
    assert val_3_4 == sp.Rational(245, 256) and val_3_4 < 1
    assert val_tsir < 1

    roots = [r for r in sp.solve(sp.Eq(i_lo2, 1), v) if r > 0]
    assert len(roots) == 1
    v_crit = sp.simplify(roots[0])
    assert sp.simplify(v_crit - (4 * sp.sqrt(5) / 5 - 1)) == 0

    return {
        "clique_size": len(LO2_CLIQUE),
        "orthogonal_pairs_verified": pair_count,
        "symbolic_formula": str(i_lo2),
        "value_at_v_1_pr_box": str(val_1),
        "value_at_v_4_5": str(val_4_5),
        "value_at_v_3_4": str(val_3_4),
        "exact_v_crit": str(v_crit),
        "v_crit_numeric": float(v_crit.evalf()),
        "chsh_crit_numeric": float((4 * v_crit).evalf()),
    }


# ---------------------------------------------------------------------------
# 2. NPA Hierarchy SDP Engine (CVXPY)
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


def _build_npa_sdp(level: str):
    basis = build_npa_basis(level)
    n = len(basis)
    monomials: dict = {}
    pair_map = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            w = _word_canon_real(_word_mul(_word_dag(basis[i]), basis[j]))
            if w not in monomials:
                monomials[w] = len(monomials)
            pair_map[i][j] = pair_map[j][i] = monomials[w]

    ident = ((), ())
    words_by_idx = {v: k for k, v in monomials.items()}
    var_idx = {w: k for k, w in enumerate(w for w in monomials if w != ident)}
    y = cp.Variable(len(var_idx))

    gamma = cp.vstack([
        cp.hstack([
            1.0 if words_by_idx[pair_map[i][j]] == ident else y[var_idx[words_by_idx[pair_map[i][j]]]]
            for j in range(n)
        ])
        for i in range(n)
    ])

    def p_expr(a: int, b: int, x: int, y_in: int):
        ax = y[var_idx[((x,), ())]]
        by = y[var_idx[((), (y_in,))]]
        axby = y[var_idx[((x,), (y_in,))]]
        if (a, b) == (0, 0):
            return axby
        if (a, b) == (0, 1):
            return ax - axby
        if (a, b) == (1, 0):
            return by - axby
        return 1.0 - ax - by + axby

    cg_vec = cp.hstack([
        y[var_idx[((0,), ())]],
        y[var_idx[((1,), ())]],
        y[var_idx[((), (0,))]],
        y[var_idx[((), (1,))]],
        y[var_idx[((0,), (0,))]],
        y[var_idx[((0,), (1,))]],
        y[var_idx[((1,), (0,))]],
        y[var_idx[((1,), (1,))]],
    ])
    return n, y, var_idx, gamma, p_expr, cg_vec


def _solve_sdp(prob: cp.Problem) -> float:
    best_inaccurate = None
    for solver, kwargs in ((cp.CLARABEL, {}), (cp.SCS, {"eps": 1e-9})):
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
    n, _, _, gamma, _, cg_vec = _build_npa_sdp(level)
    t = cp.Variable()
    cg_obs = cg_from_table(p)
    prob = cp.Problem(cp.Maximize(t), [gamma - t * np.eye(n) >> 0, cg_vec == cg_obs])
    return _solve_sdp(prob)


def run_npa_calibration() -> dict:
    """Verify NPA SDP engine against Hardy's paradox and the CHSH Tsirelson bound."""
    hardy_exact = (5.0 * math.sqrt(5.0) - 11.0) / 2.0
    hardy_vals = {}
    for lvl in ("1", "1+AB", "2"):
        _, _, _, gamma, p_expr, _ = _build_npa_sdp(lvl)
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

    assert hardy_vals["1"] > 0.10, f"Unexpected Hardy Q1 bound: {hardy_vals['1']}"
    assert abs(hardy_vals["2"] - hardy_exact) < 1e-5, (
        f"Hardy Q2 {hardy_vals['2']} != exact {hardy_exact}"
    )

    # Check CHSH Tsirelson threshold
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


# ---------------------------------------------------------------------------
# 3. Canonical Behaviors, Counterexample Construction, and Metrics
# ---------------------------------------------------------------------------


def isotropic_box(v: float) -> np.ndarray:
    """Isotropic CHSH box p[x, y, a, b] at visibility v in [0, 1]."""
    p = np.zeros((2, 2, 2, 2), dtype=float)
    for x, y, a, b in itertools.product((0, 1), repeat=4):
        p[x, y, a, b] = (1.0 - v) / 4.0 + (v / 2.0 if (a ^ b) == (x * y) else 0.0)
    return p


def construct_almost_quantum_counterexample() -> tuple[np.ndarray, dict]:
    """Optimize AQ_WITNESS_COEFFS over Q^{1+AB} and verify separation from Q_2."""
    opt_vals = {}
    qtilde_cg = None
    for lvl in ("1", "1+AB", "2"):
        _, _, _, gamma, p_expr, cg_vec = _build_npa_sdp(lvl)
        cons = [gamma >> 0] + [
            p_expr(a, b, x, y_in) >= 0 for x, y_in, a, b in itertools.product((0, 1), repeat=4)
        ]
        prob = cp.Problem(cp.Maximize(AQ_WITNESS_COEFFS @ cg_vec), cons)
        opt_vals[lvl] = _solve_sdp(prob)
        if lvl == "1+AB":
            qtilde_cg = np.array(cg_vec.value, dtype=float)

    assert qtilde_cg is not None
    p_qtilde = table_from_cg(qtilde_cg)

    # Strict separation check
    gap = opt_vals["1+AB"] - opt_vals["2"]
    assert gap > 1e-3, f"Expected separation > 1e-3, got {gap}"

    return p_qtilde, {
        "witness_coefficients_cg": AQ_WITNESS_COEFFS.tolist(),
        "max_Q1": opt_vals["1"],
        "max_Q1_AB": opt_vals["1+AB"],
        "max_Q2": opt_vals["2"],
        "gap_Q1AB_minus_Q2": gap,
    }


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
    assign = list(itertools.product((0, 1), repeat=4))  # (a0, a1, b0, b1)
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


def lo2_clique_sum(p: np.ndarray) -> float:
    """Evaluate 5-event LO^2 clique sum on two copies p tensor p."""
    total = 0.0
    for (a1, b1, x1, y1), (a2, b2, x2, y2) in LO2_CLIQUE:
        total += float(p[x1, y1, a1, b1]) * float(p[x2, y2, a2, b2])
    return total


def evaluate_behavior(name: str, p: np.ndarray) -> dict:
    """Run all GRF admissibility diagnostics on a (2,2,2,2) behavior."""
    norm_err = max(abs(float(p[x, y].sum()) - 1.0) for x, y in itertools.product((0, 1), repeat=2))
    min_prob = float(p.min())
    ns_err = nonsignalling_error(p)
    assert norm_err < 1e-6, f"{name}: normalization error {norm_err}"
    assert min_prob >= -1e-7, f"{name}: negative probability {min_prob}"
    assert ns_err < 1e-6, f"{name}: nonsignalling error {ns_err}"

    cf = contextual_fraction_lp(p)
    lo2 = lo2_clique_sum(p)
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
        "lo2_clique_sum": round(lo2, 10),
        "passes_lo2_clique": bool(lo2 <= 1.0 + 1e-7),
        "npa_1_margin": round(m1, 8),
        "in_Q1": bool(m1 >= FEAS_TOL),
        "npa_1ab_margin": round(m1ab, 8),
        "in_almost_quantum": bool(m1ab >= FEAS_TOL),
        "npa_2_margin": round(m2, 8),
        "in_Q2": bool(m2 >= FEAS_TOL),
    }


def main() -> None:
    sym_e4a = verify_e4a_shareability_symbolic()
    sym_lo2 = verify_lo2_clique_symbolic()
    cal = run_npa_calibration()
    p_qtilde, aq_witness = construct_almost_quantum_counterexample()

    behaviors = [
        ("white_noise_v0", isotropic_box(0.0)),
        ("classical_chsh_boundary_v0.5", isotropic_box(0.5)),
        ("quantum_tsirelson_v1_sqrt2", isotropic_box(1.0 / math.sqrt(2.0))),
        ("almost_quantum_counterexample", p_qtilde),
        ("isotropic_lo2_gap_v0.75", isotropic_box(0.75)),
        ("isotropic_postquantum_v0.8", isotropic_box(0.8)),
        ("pr_box_v1.0", isotropic_box(1.0)),
    ]

    rows = [evaluate_behavior(name, p) for name, p in behaviors]
    by_name = {r["name"]: r for r in rows}

    # Explicit hierarchy pass/fail assertions
    assert by_name["white_noise_v0"]["in_L_E2_E4a"] is True
    assert by_name["classical_chsh_boundary_v0.5"]["in_L_E2_E4a"] is True

    qt = by_name["quantum_tsirelson_v1_sqrt2"]
    assert qt["in_L_E2_E4a"] is False and qt["in_Q2"] is True and qt["passes_lo2_clique"] is True

    aq = by_name["almost_quantum_counterexample"]
    assert aq["passes_lo2_clique"] is True
    assert aq["in_Q1"] is True and aq["in_almost_quantum"] is True
    assert aq["npa_2_margin"] < INFEAS_TOL and aq["in_Q2"] is False

    v75 = by_name["isotropic_lo2_gap_v0.75"]
    assert v75["passes_lo2_clique"] is True and v75["in_Q1"] is False

    v80 = by_name["isotropic_postquantum_v0.8"]
    assert v80["passes_lo2_clique"] is False and v80["in_Q1"] is False

    pr = by_name["pr_box_v1.0"]
    assert pr["passes_lo2_clique"] is False and pr["in_Q1"] is False

    payload = {
        "symbolic_e4a_shareability": sym_e4a,
        "symbolic_e4b_lo2_clique": sym_lo2,
        "npa_calibration": cal,
        "almost_quantum_witness": aq_witness,
        "almost_quantum_counterexample_cg": cg_from_table(p_qtilde).round(10).tolist(),
        "benchmarks": rows,
    }
    OUT.write_text(json.dumps(payload, indent=2) + "\n")

    print(f"{'Behavior':32s} | {'CHSH':>7s} | {'CF':>6s} | {'LO2':>6s} | {'E2/L':>4s} | {'Q~':>4s} | {'Q2':>4s}")
    print("-" * 78)
    for r in rows:
        print(
            f"{r['name']:32s} | {r['CHSH']:7.4f} | {r['contextual_fraction_LP']:6.4f} | "
            f"{r['lo2_clique_sum']:6.4f} | {str(r['in_L_E2_E4a']):>4s} | "
            f"{str(r['in_almost_quantum']):>4s} | {str(r['in_Q2']):>4s}"
        )


if __name__ == "__main__":
    main()
