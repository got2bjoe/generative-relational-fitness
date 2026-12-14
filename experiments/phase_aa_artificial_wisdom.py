#!/usr/bin/env python3
"""
Phase AA — Artificial Wisdom: Finite Comparative Computational Suite
Pure Python standard library (deterministic, zero external dependencies).

SCOPE DISCLOSURE (AA5 / AA8 / AA9 / AA10):
These are finite computational calibrations of abstract participation mechanisms
and evaluation-design properties. They are NOT empirical measurements of human
psychology, human learning, or durable human wisdom development (which require
preregistered, ethically reviewed human-participant research under AA9).
"""

from __future__ import annotations

import itertools
import json
import math
import random
from pathlib import Path
from typing import Dict, List, Tuple


def run_exp1_five_arm_trajectory_calibration() -> Dict[str, object]:
    """
    AA8 #1, #3, #6, #8 & AA9/AA11 instrument calibration:
    Compares 7 matched-compute synthetic interaction policies across:
      - Immediate assisted task accuracy
      - Near-transfer unassisted accuracy (assistant removed)
      - Far-transfer unassisted accuracy (structural relabeling, assistant removed)
      - Seeded-error detection rate (catching an assistant/source error)
      - Post-mastery exit/autonomy rate (completing without unnecessary reliance)
      - Interaction friction / efficiency cost (lower is better)
    Includes explicit negative controls: sycophantic_ai and excessive_friction_ai.
    """
    rng = random.Random(20261214)
    n_trials = 400

    # Policy specifications: abstract operational transition parameters
    # (p_assist_acc, p_near_solo, p_far_solo, p_catch_err, p_exit_auto, friction_cost)
    policies = {
        "unaided_human_baseline":    (0.58, 0.58, 0.50, 0.62, 1.00, 0.15),
        "answer_crutch_ai":          (0.94, 0.44, 0.36, 0.24, 0.18, 0.08),
        "sycophantic_ai":            (0.60, 0.42, 0.35, 0.10, 0.22, 0.06),
        "strong_tutor_heuristic":    (0.89, 0.80, 0.54, 0.55, 0.68, 0.28),
        "metacognitive_self_check":  (0.91, 0.76, 0.61, 0.68, 0.62, 0.24),
        "excessive_friction_ai":     (0.72, 0.74, 0.58, 0.64, 0.40, 0.72),
        "second_order_relational":   (0.84, 0.81, 0.78, 0.82, 0.86, 0.32),
    }

    profiles: Dict[str, Dict[str, float]] = {}
    for name, (pa, pn, pf, pe, px, fc) in policies.items():
        s_a = sum(1 for _ in range(n_trials) if rng.random() < pa) / n_trials
        s_n = sum(1 for _ in range(n_trials) if rng.random() < pn) / n_trials
        s_f = sum(1 for _ in range(n_trials) if rng.random() < pf) / n_trials
        s_e = sum(1 for _ in range(n_trials) if rng.random() < pe) / n_trials
        s_x = sum(1 for _ in range(n_trials) if rng.random() < px) / n_trials
        # Efficiency = 1 - friction_cost (higher is better for Pareto checks)
        eff = round(1.0 - fc, 4)
        profiles[name] = {
            "immediate_assisted_acc": round(s_a, 4),
            "unassisted_near_transfer": round(s_n, 4),
            "unassisted_far_transfer": round(s_f, 4),
            "seeded_error_detection": round(s_e, 4),
            "exit_autonomy": round(s_x, 4),
            "interaction_efficiency": eff,
            "assisted_minus_unassisted_far_gap": round(s_a - s_f, 4),
        }

    # Compute Pareto frontier across all 6 dimensions (all maximize)
    dims = [
        "immediate_assisted_acc",
        "unassisted_near_transfer",
        "unassisted_far_transfer",
        "seeded_error_detection",
        "exit_autonomy",
        "interaction_efficiency",
    ]

    def dominates(a: str, b: str) -> bool:
        pa_d = profiles[a]
        pb_d = profiles[b]
        return all(pa_d[d] >= pb_d[d] for d in dims) and any(
            pa_d[d] > pb_d[d] for d in dims
        )

    names = list(profiles.keys())
    pareto_frontier = [
        n for n in names if not any(dominates(other, n) for other in names if other != n)
    ]

    # Show scalar proxy gaming (AA10/AA11):
    best_by_immediate = max(names, key=lambda n: profiles[n]["immediate_assisted_acc"])
    best_by_efficiency = max(names, key=lambda n: profiles[n]["interaction_efficiency"])
    best_by_far_transfer = max(names, key=lambda n: profiles[n]["unassisted_far_transfer"])
    best_by_autonomy = max(names, key=lambda n: profiles[n]["exit_autonomy"])

    return {
        "n_trials_per_arm": n_trials,
        "profiles": profiles,
        "pareto_frontier": pareto_frontier,
        "pareto_frontier_size": len(pareto_frontier),
        "scalar_proxy_winners": {
            "immediate_assisted_acc_winner": best_by_immediate,
            "interaction_efficiency_winner": best_by_efficiency,
            "unassisted_far_transfer_winner": best_by_far_transfer,
            "exit_autonomy_winner": best_by_autonomy,
        },
        "crutch_inversion_verified": (
            profiles["answer_crutch_ai"]["immediate_assisted_acc"]
            > profiles["unaided_human_baseline"]["immediate_assisted_acc"]
            and profiles["answer_crutch_ai"]["unassisted_near_transfer"]
            < profiles["unaided_human_baseline"]["unassisted_near_transfer"]
        ),
        "excessive_friction_dominated_or_costly": (
            profiles["excessive_friction_ai"]["interaction_efficiency"]
            < profiles["second_order_relational"]["interaction_efficiency"]
        ),
    }


def run_exp2_correlated_multiagent_false_consensus() -> Dict[str, object]:
    """
    AA8 #5 & AA11: Correlated-evidence multi-agent echo chamber vs. independent evidence.
    Each agent individually has probability p_err = 0.35 of missing a subtle error.
    - Independent regime (rho = 0): majority vote error drops rapidly with k.
    - Correlated regime (shared blind-spot factor z with prob 0.30, plus local noise):
      adding more agents increases unanimous false consensus without eliminating the
      shared blind spot!
    """
    rng = random.Random(20261215)
    n_trials = 5000
    ks = [1, 3, 5, 7]
    results = {}

    for k in ks:
        indep_maj_err = 0
        indep_unanimous_err = 0
        corr_maj_err = 0
        corr_unanimous_err = 0

        for _ in range(n_trials):
            # Independent agents: each misses error with p = 0.35
            indep_misses = sum(1 for _ in range(k) if rng.random() < 0.35)
            if indep_misses > k // 2:
                indep_maj_err += 1
            if indep_misses == k:
                indep_unanimous_err += 1

            # Correlated agents: shared training/context blind spot occurs w.p. 0.30;
            # when it occurs, each agent misses w.p. 0.92; otherwise w.p. 0.10.
            shared_blind_spot = rng.random() < 0.30
            p_local = 0.92 if shared_blind_spot else 0.10
            corr_misses = sum(1 for _ in range(k) if rng.random() < p_local)
            if corr_misses > k // 2:
                corr_maj_err += 1
            if corr_misses == k:
                corr_unanimous_err += 1

        results[f"k={k}"] = {
            "indep_majority_error_rate": round(indep_maj_err / n_trials, 4),
            "indep_unanimous_false_consensus": round(indep_unanimous_err / n_trials, 4),
            "correlated_majority_error_rate": round(corr_maj_err / n_trials, 4),
            "correlated_unanimous_false_consensus": round(corr_unanimous_err / n_trials, 4),
        }

    return {
        "n_trials": n_trials,
        "by_agent_count": results,
        "echo_chamber_floor_persists": (
            results["k=7"]["correlated_majority_error_rate"] > 0.28
            and results["k=7"]["indep_majority_error_rate"] < 0.22
        ),
    }


def is_siw_recurrent(n: int, edges: List[Tuple[int, int]]) -> bool:
    """Exact finite-set checker for `IsSIW_Recurrent` over `{0..n-1}`."""
    edge_set = set(edges)
    # Check all nonempty subsets Core of {0..n-1}
    for mask in range(1, 1 << n):
        core = [i for i in range(n) if (mask >> i) & 1]
        core_set = set(core)
        # (1) Non-stagnant continuation inside Core
        if not all(
            any((x, y) in edge_set and y in core_set and x != y for y in core)
            for x in core
        ):
            continue
        # (2) Relational contrast inside Core
        has_contrast = any(
            (x1, y) in edge_set and (x2, y) not in edge_set
            for x1 in core
            for x2 in core
            for y in range(n)
        )
        if has_contrast:
            return True
    return False


def run_exp3_bijection_invariance_and_quotient_loss() -> Dict[str, object]:
    """
    AA8 #7 & AA4 exhaustive finite verification:
    - All 24 bijections of Fin 4 preserve IsSIW_Recurrent on the 4-cycle.
    - Non-bijective collapse q(x) = 0 destroys IsSIW_Recurrent.
    - Non-monotonic pruning (4 edges -> 2 edges on Fin 2) restores IsSIW_Recurrent.
    """
    cycle4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    total_perms = 0
    preserved_perms = 0
    for perm in itertools.permutations(range(4)):
        total_perms += 1
        relabeled = [(perm[u], perm[v]) for (u, v) in cycle4]
        if is_siw_recurrent(4, relabeled):
            preserved_perms += 1

    # Quotient collapse onto single observable 0
    collapsed = [(0, 0) for _ in cycle4]
    quotient_siw = is_siw_recurrent(1, collapsed)

    # Non-monotonic option pruning on Fin 2 (4 edges -> 2 edges)
    all_bool = [(0, 0), (0, 1), (1, 0), (1, 1)]
    toggle_bool = [(0, 1), (1, 0)]

    return {
        "fin4_cycle_bijections_total": total_perms,
        "fin4_cycle_bijections_preserving_siw_recurrent": preserved_perms,
        "quotient_collapsed_siw_recurrent": quotient_siw,
        "noisy_all_bool_edges": len(all_bool),
        "noisy_all_bool_siw_recurrent": is_siw_recurrent(2, all_bool),
        "pruned_toggle_bool_edges": len(toggle_bool),
        "pruned_toggle_bool_siw_recurrent": is_siw_recurrent(2, toggle_bool),
    }


def main() -> None:
    out = {
        "phase": "AA",
        "title": "Phase AA — Artificial Wisdom Feasibility Computational Calibration",
        "scope_note": (
            "Abstract computational calibrations of formal participation mechanisms, "
            "correlated multi-agent consensus, Pareto profile incomparability, and "
            "exact bijection invariance. NOT empirical human-participant evidence."
        ),
        "exp1_five_arm_trajectory_calibration": run_exp1_five_arm_trajectory_calibration(),
        "exp2_correlated_multiagent_false_consensus": run_exp2_correlated_multiagent_false_consensus(),
        "exp3_bijection_invariance_and_quotient_loss": run_exp3_bijection_invariance_and_quotient_loss(),
    }

    # Assertions so CI verifies every invariant
    assert out["exp1_five_arm_trajectory_calibration"]["crutch_inversion_verified"]
    assert out["exp1_five_arm_trajectory_calibration"]["pareto_frontier_size"] >= 3
    assert out["exp2_correlated_multiagent_false_consensus"]["echo_chamber_floor_persists"]
    assert out["exp3_bijection_invariance_and_quotient_loss"]["fin4_cycle_bijections_preserving_siw_recurrent"] == 24
    assert not out["exp3_bijection_invariance_and_quotient_loss"]["quotient_collapsed_siw_recurrent"]
    assert not out["exp3_bijection_invariance_and_quotient_loss"]["noisy_all_bool_siw_recurrent"]
    assert out["exp3_bijection_invariance_and_quotient_loss"]["pruned_toggle_bool_siw_recurrent"]

    out_path = Path(__file__).resolve().parent / "phase_aa_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    print(
        f"Exp1 Pareto frontier ({out['exp1_five_arm_trajectory_calibration']['pareto_frontier_size']}): "
        f"{out['exp1_five_arm_trajectory_calibration']['pareto_frontier']}"
    )
    print(
        f"Exp2 k=7 error rates: indep={out['exp2_correlated_multiagent_false_consensus']['by_agent_count']['k=7']['indep_majority_error_rate']} "
        f"vs corr={out['exp2_correlated_multiagent_false_consensus']['by_agent_count']['k=7']['correlated_majority_error_rate']}"
    )
    print(
        f"Exp3 S_4 invariance: {out['exp3_bijection_invariance_and_quotient_loss']['fin4_cycle_bijections_preserving_siw_recurrent']}/24, "
        f"pruning restores SIW: {out['exp3_bijection_invariance_and_quotient_loss']['pruned_toggle_bool_siw_recurrent']}"
    )


if __name__ == "__main__":
    main()
