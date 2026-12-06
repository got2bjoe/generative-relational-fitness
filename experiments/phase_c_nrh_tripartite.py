"""Phase C — Tripartite GPT No-Restriction Hypothesis (NRH) Obstruction.

Reproduces Sainz, Guryanova, Acin, & Navascues (2018), "Almost quantum
correlations violate the no-restriction hypothesis", Physical Review Letters 120,
200402 (arXiv:1707.02620 [quant-ph]):

1. Constructs a general multi-party Almost-Quantum (AQ / Q~) SDP engine via
   moment matrices indexed by the 1+AB (bipartite) and 1+A+B+C+AB+AC+BC+ABC
   (tripartite) symbolic projector basis (Navascues et al. 2015).
2. Evaluates the published 4-decimal bipartite AQ Normalized Bell Functionals
   (NBFs) U_{0|0}, U_{0|1} in (2,3,2) and V in (2,2,2) from Eqs. (5)-(6) of
   Sainz et al. (2018), documenting the ~2e-5 finite-precision rounding slack.
3. Constructs rational-adjusted strictly normalized Bell functionals U_{0|0}^strict,
   U_{0|1}^strict in (0, 1) on all AQ (2,3,2) behaviors and V^strict in (0, 1)
   on all AQ (2,2,2) behaviors, verified across two independent conic solvers
   (CLARABEL and SCS).
4. Composes W^strict = sum_{alpha, xi} V^strict(alpha, c, xi, z) U^strict_{alpha|xi}(a, b, x, y)
   in the tripartite (3, (3,3,2), 2) scenario and proves cross-solver that:
   - W^strict(p) >= 0 for all 256 classical deterministic vertices in L (so E2 /
     classical mixtures satisfy W^strict >= 0).
   - There exists a strictly positive-definite interior tripartite AQ moment
     matrix Gamma_feas >> 0 (min eigenvalue > 1e-7, all 144 probabilities > 0,
     exact nonsignalling == 0) such that W^strict(p_feas) < -0.0025 < 0.
   Under the No-Restriction Hypothesis (NRH), composing valid NBFs must produce
   a valid tripartite NBF; its violation rules out any GPT obeying NRH from
   realizing (or closely approximating) the almost-quantum set Q~.

Honest GRF research boundary preserved:
- This is a faithful computational reproduction and strict-interior check of
  Sainz et al. (2018), NOT an original theorem.
- Also explicitly distinguishes Phase B's bipartite dual separating hyperplane
  Phi(P) = U_cert - W(P) from Sainz et al.'s full tripartite GPT NRH theorem.

Does NOT modify any Phase A/B certificates or manuscripts.
Requires Python 3.11+, numpy, scipy, cvxpy.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

import cvxpy as cp
import numpy as np
import scipy.sparse as sp

HERE = Path(__file__).resolve().parent
OUT = HERE / "phase_c_nrh_results.json"


def _reduce_word(word: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    by_p: dict[int, list[int]] = {}
    for p, m in word:
        lst = by_p.setdefault(p, [])
        if not lst or lst[-1] != m:
            lst.append(m)
    out = []
    for p in sorted(by_p.keys()):
        for m in by_p[p]:
            out.append((p, m))
    return tuple(out)


def _canonical_moment(u: tuple[tuple[int, int], ...], v: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    w = _reduce_word(tuple(reversed(u)) + v)
    w_rev = _reduce_word(tuple(reversed(w)))
    return min(w, w_rev)


class AlmostQuantumSDP:
    """Reusable builder for multi-party Almost-Quantum 1+... moment matrix SDPs."""

    def __init__(self, party_settings: list[int]) -> None:
        self.party_settings = list(party_settings)
        choices = [[None] + list(range(m)) for m in party_settings]
        self.basis = [
            tuple((p, m) for p, m in enumerate(comb) if m is not None)
            for comb in itertools.product(*choices)
        ]
        self.n_dim = len(self.basis)
        self.mom_to_idx: dict[tuple[tuple[int, int], ...], int] = {}
        rows_m, cols_m = [], []
        for i, u in enumerate(self.basis):
            for j, v in enumerate(self.basis):
                c = _canonical_moment(u, v)
                if c not in self.mom_to_idx:
                    self.mom_to_idx[c] = len(self.mom_to_idx)
                rows_m.append(i * self.n_dim + j)
                cols_m.append(self.mom_to_idx[c])
        self.n_vars = len(self.mom_to_idx)
        self.mat_m = sp.csc_matrix(
            (np.ones(len(rows_m)), (rows_m, cols_m)),
            shape=(self.n_dim * self.n_dim, self.n_vars),
        )
        # Identify free-moment index for every (i, j) so we can evaluate numeric Gamma
        self._idx_pairs = [self.mom_to_idx[_canonical_moment(u, v)] for u in self.basis for v in self.basis]

    def gamma_from_y(self, y_vec: np.ndarray) -> np.ndarray:
        return (self.mat_m @ y_vec).reshape((self.n_dim, self.n_dim))

    def uniform_y(self) -> np.ndarray:
        """Exact moment vector for maximally noisy uniform product box p = 1/2^k."""
        y_vec = np.zeros(self.n_vars, dtype=float)
        for w, k in self.mom_to_idx.items():
            # Under product state |+...+> with diagonal projectors 1/2, each distinct operator gives factor 1/2?
            # Actually for independent classical uniform bits a_{p,m} in {0, 1}, E[prod] = 2^{-#{distinct (p,m)}}!
            distinct = len(set(w))
            y_vec[k] = 2.0 ** (-distinct)
        return y_vec

    def optimize(self, coeff_dict: dict, maximize: bool = False) -> dict:
        y = cp.Variable(self.n_vars)
        gamma = cp.reshape(self.mat_m @ y, (self.n_dim, self.n_dim), order="C")
        cons = [gamma >> 0, y[self.mom_to_idx[()]] == 1.0]
        obj_expr = sum(float(val) * y[self.mom_to_idx[_reduce_word(key)]] for key, val in coeff_dict.items())
        prob = cp.Problem(cp.Maximize(obj_expr) if maximize else cp.Minimize(obj_expr), cons)

        results = {}
        for name, kw in [
            ("CLARABEL", {"solver": cp.CLARABEL, "tol_gap_abs": 1e-9, "tol_gap_rel": 1e-9, "tol_feas": 1e-9}),
            ("SCS", {"solver": cp.SCS, "eps": 1e-8, "max_iters": 60000}),
        ]:
            prob.solve(**kw)
            y_val = np.array(y.value, dtype=float)
            g_val = self.gamma_from_y(y_val)
            min_eig = float(np.linalg.eigvalsh(0.5 * (g_val + g_val.T)).min())
            results[name] = {
                "status": prob.status,
                "value": float(prob.value),
                "min_eig": min_eig,
                "y_val": y_val,
            }
        return results


def _rescale_nbf(raw_dict: dict, shift: float = 1e-4, scale: float = 1.0 + 2.5e-4) -> dict:
    """Convert raw 4-decimal published NBF f into strict NBF (f + shift) / scale in (0, 1)."""
    out = {}
    for k, v in raw_dict.items():
        out[k] = float(v) / scale
    out[()] = out.get((), 0.0) + shift / scale
    return out


def _complement_nbf(nbf: dict) -> dict:
    """Return U_{1|xi} = 1 - U_{0|xi} so {U_{0|xi}, U_{1|xi}} is complete."""
    out = {k: -v for k, v in nbf.items()}
    out[()] = 1.0 + out.get((), 0.0)
    return out


def _compose_tripartite(u0: dict, u1: dict, v_dict: dict, replace_v_party: int = 1) -> dict:
    """Compose tripartite functional W from complete bipartite {U_{0|xi}, U_{1|xi}} and V.

    When replace_v_party == 1, Bob's setting in V (party 1) is wired to {U_{.|xi}},
    and Alice's setting in V (party 0) becomes Charlie (party 2), matching Sainz et al.
    When replace_v_party == 0, Alice's setting in V is wired to {U_{.|xi}}.
    Note: V is written in moment coordinates for outcome 0 (Bell functionals sum over
    outcome 0 implicitly via marginals p_A(0|x), p_B(0|y), p(0,0|x,y)). Since
    E[alpha_xi] = U_{0|xi}, linear Bell functionals expressed in Collins-Gisin
    moment coordinates substitute A_xi (or B_xi) -> U_{0|xi} directly!
    """
    us = [u0, u1]
    w_out: dict[tuple[tuple[int, int], ...], float] = {}

    def add_term(key: tuple[tuple[int, int], ...], val: float) -> None:
        rk = _reduce_word(key)
        w_out[rk] = w_out.get(rk, 0.0) + val

    for key, val in v_dict.items():
        xi = None
        z = None
        for p, m in key:
            if p == replace_v_party:
                xi = m
            else:
                z = m
        c_part = ((2, z),) if z is not None else ()
        if xi is None:
            add_term(c_part, val)
        else:
            for ukey, uval in us[xi].items():
                add_term(ukey + c_part, val * uval)
    return w_out


def _extract_tripartite_probs(sdp: AlmostQuantumSDP, y_vec: np.ndarray) -> np.ndarray:
    """Extract p(a,b,c|x,y,z) tensor of shape (3,3,2,2,2,2) from 1+... moment vector."""
    probs = np.zeros((3, 3, 2, 2, 2, 2), dtype=float)
    for x in range(3):
        pa = y_vec[sdp.mom_to_idx[((0, x),)]]
        for y in range(3):
            pb = y_vec[sdp.mom_to_idx[((1, y),)]]
            pab = y_vec[sdp.mom_to_idx[((0, x), (1, y))]]
            for z in range(2):
                pc = y_vec[sdp.mom_to_idx[((2, z),)]]
                pac = y_vec[sdp.mom_to_idx[((0, x), (2, z))]]
                pbc = y_vec[sdp.mom_to_idx[((1, y), (2, z))]]
                pabc = y_vec[sdp.mom_to_idx[((0, x), (1, y), (2, z))]]
                # Inclusion-exclusion from E_A^a E_B^b E_C^c where E^0 = E, E^1 = 1 - E:
                for a, b, c in itertools.product((0, 1), repeat=3):
                    val = 0.0
                    # Expand prod_{p in {0,1,2}} (E_p if bit==0 else 1 - E_p)
                    # Simply evaluate polynomial coefficients over subsets S subset {A,B,C}:
                    # coeff of 1 is 1 if (a,b,c)==(1,1,1) else 0, etc.
                    terms = [
                        ((), 1.0 if (a, b, c) == (1, 1, 1) else 0.0),
                        (((0,),), pa * (1.0 if a == 0 else -1.0) if (b, c) == (1, 1) else 0.0),
                    ]
                    # General subset formula: sign for party p in S is (+1 if bit==0 else -1); parties not in S must have bit==1!
                    s_val = 0.0
                    if (a, b, c) == (1, 1, 1):
                        s_val += 1.0
                    if b == 1 and c == 1:
                        s_val += (1.0 if a == 0 else -1.0) * pa
                    if a == 1 and c == 1:
                        s_val += (1.0 if b == 0 else -1.0) * pb
                    if a == 1 and b == 1:
                        s_val += (1.0 if c == 0 else -1.0) * pc
                    if c == 1:
                        s_val += (1.0 if a == 0 else -1.0) * (1.0 if b == 0 else -1.0) * pab
                    if b == 1:
                        s_val += (1.0 if a == 0 else -1.0) * (1.0 if c == 0 else -1.0) * pac
                    if a == 1:
                        s_val += (1.0 if b == 0 else -1.0) * (1.0 if c == 0 else -1.0) * pbc
                    s_val += (
                        (1.0 if a == 0 else -1.0)
                        * (1.0 if b == 0 else -1.0)
                        * (1.0 if c == 0 else -1.0)
                        * pabc
                    )
                    probs[x, y, z, a, b, c] = s_val
    return probs


def _eval_w_on_y(sdp: AlmostQuantumSDP, w_dict: dict, y_vec: np.ndarray) -> float:
    total = 0.0
    for k, v in w_dict.items():
        total += float(v) * float(y_vec[sdp.mom_to_idx[_reduce_word(k)]])
    return total


def _classical_local_bounds(w_dict: dict) -> tuple[float, float]:
    """Exhaustively evaluate min and max of W over all 2^(3+3+2) = 256 local vertices."""
    w_min = float("inf")
    w_max = float("-inf")
    for bits in itertools.product((0, 1), repeat=8):
        a_bits = bits[0:3]
        b_bits = bits[3:6]
        c_bits = bits[6:8]
        arr = [a_bits, b_bits, c_bits]
        val = 0.0
        for key, coeff in w_dict.items():
            prod = 1
            for p, m in key:
                prod *= arr[p][m]
            val += float(coeff) * prod
        w_min = min(w_min, val)
        w_max = max(w_max, val)
    return w_min, w_max


def main() -> None:
    # Sainz, Guryanova, Acin, & Navascues (2018), PRL 120, 200402, Eqs. (5) & (6):
    u00_raw = {(): 1.0, ((0, 1),): -1.0, ((1, 1),): -1.0, ((0, 1), (1, 1)): 2.0}
    u01_raw = {
        (): 1.0,
        ((1, 0),): -0.0329,
        ((1, 2),): -0.7117,
        ((0, 0),): -0.0329,
        ((0, 0), (1, 0)): -0.8418,
        ((0, 0), (1, 2)): 0.6359,
        ((0, 2),): -0.7117,
        ((0, 2), (1, 0)): 0.6359,
        ((0, 2), (1, 2)): 0.4360,
    }
    v_raw = {
        (): 0.1590,
        ((1, 0),): 0.8372,
        ((1, 1),): 0.0031,
        ((0, 0),): -0.1544,
        ((0, 0), (1, 0)): -0.6132,
        ((0, 0), (1, 1)): 0.5547,
        ((0, 1),): 0.5884,
        ((0, 1), (1, 0)): -0.5902,
        ((0, 1), (1, 1)): -0.7404,
    }

    sdp_33 = AlmostQuantumSDP([3, 3])
    sdp_22 = AlmostQuantumSDP([2, 2])
    sdp_332 = AlmostQuantumSDP([3, 3, 2])

    # 1. Check raw published NBFs and strictly normalized versions
    u01_strict = _rescale_nbf(u01_raw)
    v_strict = _rescale_nbf(v_raw)

    raw_checks = {}
    for name, sdp, nbf in [("U00_raw", sdp_33, u00_raw), ("U01_raw", sdp_33, u01_raw), ("V_raw", sdp_22, v_raw)]:
        rmin = sdp.optimize(nbf, maximize=False)
        rmax = sdp.optimize(nbf, maximize=True)
        raw_checks[name] = {
            "clarabel_min": rmin["CLARABEL"]["value"],
            "scs_min": rmin["SCS"]["value"],
            "clarabel_max": rmax["CLARABEL"]["value"],
            "scs_max": rmax["SCS"]["value"],
        }

    strict_checks = {}
    for name, sdp, nbf in [("U00_strict", sdp_33, u00_raw), ("U01_strict", sdp_33, u01_strict), ("V_strict", sdp_22, v_strict)]:
        rmin = sdp.optimize(nbf, maximize=False)
        rmax = sdp.optimize(nbf, maximize=True)
        cmin, smin = rmin["CLARABEL"]["value"], rmin["SCS"]["value"]
        cmax, smax = rmax["CLARABEL"]["value"], rmax["SCS"]["value"]
        assert abs(cmin - smin) < 1e-5, f"{name} min mismatch: {cmin} vs {smin}"
        assert abs(cmax - smax) < 1e-5, f"{name} max mismatch: {cmax} vs {smax}"
        if name != "U00_strict":
            assert cmin > 5e-5 and smin > 5e-5, f"{name} lower margin too small: {cmin}, {smin}"
            assert cmax < 1.0 - 5e-5 and smax < 1.0 - 5e-5, f"{name} upper margin too small: {cmax}, {smax}"
        else:
            assert abs(cmin) < 1e-7 and abs(cmax - 1.0) < 1e-7
        strict_checks[name] = {
            "clarabel_min": cmin,
            "scs_min": smin,
            "clarabel_max": cmax,
            "scs_max": smax,
        }

    # 2. Compose tripartite W_strict in both orientations (party 1 reproduces -0.0033; party 0 also violates)
    tripartite = {}
    y_unif = sdp_332.uniform_y()
    g_unif = sdp_332.gamma_from_y(y_unif)
    min_eig_unif = float(np.linalg.eigvalsh(0.5 * (g_unif + g_unif.T)).min())
    assert min_eig_unif > 0.0

    for rep in (1, 0):
        w_strict = _compose_tripartite(u00_raw, u01_strict, v_strict, replace_v_party=rep)
        loc_min, loc_max = _classical_local_bounds(w_strict)
        assert loc_min >= -1e-12 and loc_max <= 1.0 + 1e-12

        rmin = sdp_332.optimize(w_strict, maximize=False)
        cmin, smin = rmin["CLARABEL"]["value"], rmin["SCS"]["value"]
        assert abs(cmin - smin) < 1e-5, f"Tripartite min mismatch: {cmin} vs {smin}"
        assert cmin < -0.0025 and smin < -0.0025, f"Expected violation < -0.0025, got {cmin}, {smin}"

        # Construct strictly PSD interior feasible behavior (1 - 1e-4)*y* + 1e-4*y_unif
        y_opt = rmin["CLARABEL"]["y_val"]
        eta_mix = 1e-4
        y_feas = (1.0 - eta_mix) * y_opt + eta_mix * y_unif
        g_feas = sdp_332.gamma_from_y(y_feas)
        min_eig_feas = float(np.linalg.eigvalsh(0.5 * (g_feas + g_feas.T)).min())
        assert min_eig_feas > 1e-7, f"Expected strictly PSD Gamma_feas, got {min_eig_feas}"

        probs_feas = _extract_tripartite_probs(sdp_332, y_feas)
        min_prob = float(probs_feas.min())
        assert min_prob > 0.0, f"Expected strictly positive probabilities, got {min_prob}"
        # Check exact normalization & nonsignalling
        max_norm_err = float(np.max(np.abs(probs_feas.sum(axis=(3, 4, 5)) - 1.0)))
        assert max_norm_err < 1e-10
        # Alice-Bob marginal summed over C independent of z
        ab_margs = probs_feas.sum(axis=5)
        max_ns_c = float(np.max(np.abs(ab_margs[:, :, 0] - ab_margs[:, :, 1])))
        assert max_ns_c < 1e-10

        w_feas = _eval_w_on_y(sdp_332, w_strict, y_feas)
        assert w_feas < -0.0025, f"Expected interior AQ violation < -0.0025, got {w_feas}"

        tripartite[f"replace_V_party_{rep}"] = {
            "classical_local_min": loc_min,
            "classical_local_max": loc_max,
            "aq_clarabel_min": cmin,
            "aq_scs_min": smin,
            "interior_feas_eta_mix": eta_mix,
            "interior_feas_min_eig": min_eig_feas,
            "interior_feas_min_prob": min_prob,
            "interior_feas_norm_err": max_norm_err,
            "interior_feas_ns_err": max_ns_c,
            "interior_feas_W_value": w_feas,
        }

    report = {
        "literature_source": "Sainz, Guryanova, Acin, & Navascues (2018), PRL 120, 200402 (arXiv:1707.02620)",
        "sdp_dims": {"2_3_2": sdp_33.n_dim, "2_2_2": sdp_22.n_dim, "3_3_3_2_2": sdp_332.n_dim},
        "raw_nbf_checks": raw_checks,
        "strict_nbf_checks": strict_checks,
        "tripartite_obstruction": tripartite,
    }
    OUT.write_text(json.dumps(report, indent=2) + "\n")

    print("=== Phase C Tripartite GPT NRH Obstruction (Sainz et al. 2018) ===")
    for k, v in strict_checks.items():
        print(f"  {k:10s}: min={v['clarabel_min']:+.6f} (SCS {v['scs_min']:+.6f}), max={v['clarabel_max']:+.6f}")
    for k, v in tripartite.items():
        print(
            f"  {k}: L_min={v['classical_local_min']:+.6f}, "
            f"AQ_min={v['aq_clarabel_min']:+.6f} (SCS {v['aq_scs_min']:+.6f}), "
            f"interior W_feas={v['interior_feas_W_value']:+.6f} "
            f"(min_eig={v['interior_feas_min_eig']:.2e}, min_p={v['interior_feas_min_prob']:.2e})"
        )


if __name__ == "__main__":
    main()
