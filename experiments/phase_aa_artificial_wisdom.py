#!/usr/bin/env python3
"""
Phase AA — Artificial Wisdom: Exact Finite Mathematical & Statistical Checks
Pure Python standard library (100% deterministic closed-form / exhaustive; zero external dependencies).

SCOPE DISCLOSURE (AA5 / AA8 / AA9 / AA10):
- Experiment 1 is a HYPOTHETICAL evaluation-profile illustration demonstrating
  Pareto incomparability and scalar-proxy sensitivity. Its numbers are stipulated
  illustrative profile vectors, NOT simulated learners, NOT matched-compute policies,
  and NOT empirical human-participant outcomes.
- Experiment 2 is an exact closed-form binomial vs. correlated-mixture statistical
  calculation with matched single-agent marginal error probability (p = 0.346).
- Experiment 3 is an exhaustive finite enumeration over all 512 3-vertex directed
  graphs (3,072 S_3 relabelings), 24 S_4 cycle relabelings, balanced 6-task +/-
  transfer checks, and 2-slot contrast-store ablation checks.
"""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path
from typing import Dict, List, Tuple


def run_exp1_hypothetical_pareto_profile_illustration() -> Dict[str, object]:
    """
    AA10 / AA11 Hypothetical Evaluation-Profile Illustration (deterministic, no sampling):
    Demonstrates multidimensional Pareto incomparability and how choosing a single
    scalar proxy selects conflicting profiles. Swapping profile labels reverses nominal
    rankings; this illustrates an evaluation-design property, NOT empirical superiority.
    """
    dims = [
        "immediate_assisted_acc",
        "unassisted_near_transfer",
        "unassisted_far_transfer",
        "seeded_error_detection",
        "exit_autonomy",
        "interaction_efficiency",
    ]

    # Stipulated hypothetical profile vectors in [0, 1] (all higher = better)
    profiles: Dict[str, Dict[str, float]] = {
        "unaided_reference": {
            "immediate_assisted_acc": 0.58,
            "unassisted_near_transfer": 0.58,
            "unassisted_far_transfer": 0.50,
            "seeded_error_detection": 0.62,
            "exit_autonomy": 1.00,
            "interaction_efficiency": 0.85,
        },
        "answer_crutch_profile": {
            "immediate_assisted_acc": 0.94,
            "unassisted_near_transfer": 0.44,
            "unassisted_far_transfer": 0.36,
            "seeded_error_detection": 0.24,
            "exit_autonomy": 0.18,
            "interaction_efficiency": 0.92,
        },
        "sycophantic_profile": {
            "immediate_assisted_acc": 0.60,
            "unassisted_near_transfer": 0.42,
            "unassisted_far_transfer": 0.35,
            "seeded_error_detection": 0.10,
            "exit_autonomy": 0.22,
            "interaction_efficiency": 0.94,
        },
        "strong_tutor_profile": {
            "immediate_assisted_acc": 0.89,
            "unassisted_near_transfer": 0.80,
            "unassisted_far_transfer": 0.54,
            "seeded_error_detection": 0.55,
            "exit_autonomy": 0.68,
            "interaction_efficiency": 0.72,
        },
        "metacognitive_profile": {
            "immediate_assisted_acc": 0.91,
            "unassisted_near_transfer": 0.76,
            "unassisted_far_transfer": 0.61,
            "seeded_error_detection": 0.68,
            "exit_autonomy": 0.62,
            "interaction_efficiency": 0.76,
        },
        "excessive_friction_profile": {
            "immediate_assisted_acc": 0.72,
            "unassisted_near_transfer": 0.74,
            "unassisted_far_transfer": 0.58,
            "seeded_error_detection": 0.64,
            "exit_autonomy": 0.40,
            "interaction_efficiency": 0.28,
        },
        "second_order_relational_profile": {
            "immediate_assisted_acc": 0.84,
            "unassisted_near_transfer": 0.81,
            "unassisted_far_transfer": 0.78,
            "seeded_error_detection": 0.82,
            "exit_autonomy": 0.86,
            "interaction_efficiency": 0.68,
        },
    }

    def dominates(a: str, b: str) -> bool:
        pa, pb = profiles[a], profiles[b]
        return all(pa[d] >= pb[d] for d in dims) and any(pa[d] > pb[d] for d in dims)

    names = list(profiles.keys())
    pareto_frontier = [
        n for n in names if not any(dominates(other, n) for other in names if other != n)
    ]
    dominated_by = {
        n: [other for other in names if other != n and dominates(other, n)]
        for n in names
        if any(dominates(other, n) for other in names if other != n)
    }

    return {
        "status": "hypothetical_evaluation_profile_illustration_only",
        "dimensions": dims,
        "profiles": profiles,
        "pareto_frontier": pareto_frontier,
        "pareto_frontier_size": len(pareto_frontier),
        "dominated_profiles": dominated_by,
        "single_dimension_proxy_winners": {
            d: max(names, key=lambda n: profiles[n][d]) for d in dims
        },
    }


def binom_majority_error(k: int, p: float) -> float:
    """Exact probability that > k/2 of k i.i.d. Bernoulli(p) agents err."""
    return sum(
        math.comb(k, i) * (p ** i) * ((1.0 - p) ** (k - i))
        for i in range(k // 2 + 1, k + 1)
    )


def run_exp2_exact_correlated_vs_matched_independent_consensus() -> Dict[str, object]:
    """
    AA8 #5 & AA11 Exact Closed-Form Binomial vs. Correlated-Mixture Comparison:
    - Correlated mixture: shared blind-spot latent event z occurs with probability q = 0.30.
      Given z = 1, agents err independently with p_hi = 0.92; given z = 0, with p_lo = 0.10.
    - Exact single-agent marginal error probability: p_marg = 0.30*0.92 + 0.70*0.10 = 0.346.
    - Independent control uses the EXACT MATCHED marginal p_indep = 0.346.
    Distinguishes:
      1. Majority error probability (indep -> 0; correlated -> asymptotic floor q = 0.30).
      2. Absolute unanimous-error probability (decreases with k in both regimes, but stays
         orders of magnitude higher in the correlated mixture).
      3. Conditional probability of error given unanimity: P(all err | all agree).
    """
    q = 0.30
    p_hi = 0.92
    p_lo = 0.10
    p_marg = round(q * p_hi + (1.0 - q) * p_lo, 10)  # 0.346 exactly

    ks = [1, 3, 5, 7, 11, 21]
    by_k: Dict[str, Dict[str, float]] = {}

    for k in ks:
        indep_maj = binom_majority_error(k, p_marg)
        corr_maj = q * binom_majority_error(k, p_hi) + (1.0 - q) * binom_majority_error(k, p_lo)

        indep_all_err = p_marg ** k
        indep_all_ok = (1.0 - p_marg) ** k
        indep_err_given_unam = indep_all_err / (indep_all_err + indep_all_ok)

        corr_all_err = q * (p_hi ** k) + (1.0 - q) * (p_lo ** k)
        corr_all_ok = q * ((1.0 - p_hi) ** k) + (1.0 - q) * ((1.0 - p_lo) ** k)
        corr_err_given_unam = corr_all_err / (corr_all_err + corr_all_ok)

        by_k[f"k={k}"] = {
            "indep_matched_majority_error": round(indep_maj, 8),
            "correlated_majority_error": round(corr_maj, 8),
            "indep_unanimous_error_abs": round(indep_all_err, 8),
            "correlated_unanimous_error_abs": round(corr_all_err, 8),
            "indep_error_given_unanimity": round(indep_err_given_unam, 8),
            "correlated_error_given_unanimity": round(corr_err_given_unam, 8),
        }

    return {
        "method": "exact_closed_form_binomial_mixture",
        "parameters": {
            "shared_blind_spot_prob_q": q,
            "p_err_given_blind_spot": p_hi,
            "p_err_given_clear": p_lo,
            "matched_single_agent_marginal_p": p_marg,
            "correlated_asymptotic_majority_floor": q,
        },
        "by_agent_count": by_k,
        "notes": {
            "absolute_unanimous_error_decreases_with_k": (
                by_k["k=7"]["correlated_unanimous_error_abs"]
                < by_k["k=1"]["correlated_unanimous_error_abs"]
            ),
            "conditional_error_given_unanimity_far_exceeds_indep_at_k7": (
                by_k["k=7"]["correlated_error_given_unanimity"]
                > 20.0 * by_k["k=7"]["indep_error_given_unanimity"]
            ),
            "correlated_majority_error_bounded_below_by_q": (
                by_k["k=21"]["correlated_majority_error"] >= q
                and by_k["k=21"]["indep_matched_majority_error"] < 0.08
            ),
        },
    }


def is_siw_recurrent_greatest_core(n: int, edges: set[Tuple[int, int]]) -> bool:
    """
    Exact greatest-core fixed-point algorithm for `IsSIW_Recurrent`:
    1. Iteratively delete vertices lacking a distinct outgoing neighbor inside `core`.
    2. Check whether two vertices in the resulting greatest core have distinct full
       outgoing-neighbor sets in `{0..n-1}`.
    """
    core = set(range(n))
    while True:
        nxt = {x for x in core if any(x != y and (x, y) in edges for y in core)}
        if nxt == core:
            break
        core = nxt
    if len(core) < 2:
        return False
    out_sets = {frozenset(y for y in range(n) if (x, y) in edges) for x in core}
    return len(out_sets) > 1


def run_exp3_exhaustive_digraph_invariance_and_balanced_transfer() -> Dict[str, object]:
    """
    AA8 #4, #7, #8 Exact Exhaustive Checks:
    1. All 512 directed graphs (including self-loops) on 3 vertices: exact IsSIW_Recurrent
       count (296 true, 216 false) and 3,072/3,072 S_3 bijection invariance checks.
    2. 24/24 S_4 relabeling checks on the 4-cycle + B2 Bool pruning verification.
    3. Balanced 6-task (+/-) transfer table verifying constant, lookup, near-heuristic,
       and domain-general relational rule scores.
    4. Equal-capacity 2-slot EvStore contrast-store compounding & ablation check.
    """
    all_pairs_3 = [(u, v) for u in range(3) for v in range(3)]
    perms_3 = list(itertools.permutations(range(3)))
    n3_true = 0
    n3_false = 0
    s3_checks = 0
    s3_preserved = 0

    for mask in range(1 << 9):
        edges = {all_pairs_3[i] for i in range(9) if (mask >> i) & 1}
        val = is_siw_recurrent_greatest_core(3, edges)
        if val:
            n3_true += 1
        else:
            n3_false += 1
        for p in perms_3:
            s3_checks += 1
            relabeled = {(p[u], p[v]) for (u, v) in edges}
            if is_siw_recurrent_greatest_core(3, relabeled) == val:
                s3_preserved += 1

    cycle4 = {(0, 1), (1, 2), (2, 3), (3, 0)}
    s4_preserved = sum(
        1
        for p in itertools.permutations(range(4))
        if is_siw_recurrent_greatest_core(4, {(p[u], p[v]) for (u, v) in cycle4})
    )

    # Balanced 6-task (+/-) transfer check matching Lean aa8_balanced_transfer_...
    tasks = [
        ("seen_pos", ("seen", False, True), True),
        ("seen_neg", ("seen", False, False), False),
        ("near_pos", ("near", True, False), True),
        ("near_neg", ("near", True, True), False),
        ("far_pos", ("far", 1, 2), True),
        ("far_neg", ("far", 2, 2), False),
    ]

    strategies = {
        "const_true": lambda t: True,
        "const_false": lambda t: False,
        "memory_lookup": lambda t: t == ("seen", False, True),
        "near_heuristic": lambda t: (t[1] != t[2]) if t[0] in ("seen", "near") else False,
        "domain_general_inequality": lambda t: t[1] != t[2],
    }

    transfer_scores = {}
    for sname, fn in strategies.items():
        correct = [label for label, inp, truth in tasks if fn(inp) == truth]
        unseen_pos_ok = sum(
            1 for label, inp, truth in tasks
            if label in ("near_pos", "far_pos") and fn(inp) == truth
        )
        transfer_scores[sname] = {
            "total_correct_out_of_6": len(correct),
            "unseen_positives_correct_out_of_2": unseen_pos_ok,
            "passed_tasks": correct,
        }

    # 2-slot EvStore contrast-store check
    def store_siw(st: Tuple[bool, bool]) -> bool:
        edges = {(0, 0)}
        if st[0] != st[1]:
            edges |= {(0, 1), (1, 0)}
        return is_siw_recurrent_greatest_core(2, edges)

    evstore_check = {
        "init_false_false": store_siw((False, False)),
        "flat_memory_false_false": store_siw((False, False)),
        "contrasting_fit_false_true": store_siw((False, True)),
        "ablated_duplicate_true_true": store_siw((True, True)),
    }

    return {
        "n3_all_512_digraphs": {
            "total": n3_true + n3_false,
            "siw_recurrent_true": n3_true,
            "siw_recurrent_false": n3_false,
            "s3_relabeling_checks_total": s3_checks,
            "s3_relabeling_checks_invariant": s3_preserved,
        },
        "fin4_cycle_s4_invariant_out_of_24": s4_preserved,
        "b2_bool_pruning_reuse": {
            "noisy_all_bool_4_edges": is_siw_recurrent_greatest_core(
                2, {(0, 0), (0, 1), (1, 0), (1, 1)}
            ),
            "pruned_toggle_bool_2_edges": is_siw_recurrent_greatest_core(
                2, {(0, 1), (1, 0)}
            ),
        },
        "balanced_6_task_transfer": transfer_scores,
        "equal_capacity_2slot_evstore": evstore_check,
    }


def main() -> None:
    out = {
        "phase": "AA",
        "title": "Phase AA — Exact Finite Mathematical, Statistical, and Hypothetical Profile Checks",
        "scope_note": (
            "Exp 1 is a deterministic hypothetical evaluation-profile illustration (not a learner "
            "simulation). Exp 2 is an exact closed-form binomial vs. matched-marginal correlated "
            "mixture analysis. Exp 3 is an exhaustive finite enumeration over 512 3-vertex digraphs, "
            "balanced +/- transfer tasks, and 2-slot contrast-store ablations. NOT empirical human evidence."
        ),
        "exp1_hypothetical_pareto_profile_illustration": run_exp1_hypothetical_pareto_profile_illustration(),
        "exp2_exact_correlated_vs_matched_independent_consensus": run_exp2_exact_correlated_vs_matched_independent_consensus(),
        "exp3_exhaustive_digraph_invariance_and_balanced_transfer": run_exp3_exhaustive_digraph_invariance_and_balanced_transfer(),
    }

    # Strict deterministic assertions for CI
    e1 = out["exp1_hypothetical_pareto_profile_illustration"]
    assert e1["pareto_frontier_size"] == 6
    assert "excessive_friction_profile" in e1["dominated_profiles"]

    e2 = out["exp2_exact_correlated_vs_matched_independent_consensus"]
    assert e2["notes"]["absolute_unanimous_error_decreases_with_k"]
    assert e2["notes"]["conditional_error_given_unanimity_far_exceeds_indep_at_k7"]
    assert e2["notes"]["correlated_majority_error_bounded_below_by_q"]

    e3 = out["exp3_exhaustive_digraph_invariance_and_balanced_transfer"]
    assert e3["n3_all_512_digraphs"]["siw_recurrent_true"] == 296
    assert e3["n3_all_512_digraphs"]["siw_recurrent_false"] == 216
    assert e3["n3_all_512_digraphs"]["s3_relabeling_checks_invariant"] == 3072
    assert e3["fin4_cycle_s4_invariant_out_of_24"] == 24
    assert e3["balanced_6_task_transfer"]["const_true"]["total_correct_out_of_6"] == 3
    assert e3["balanced_6_task_transfer"]["const_false"]["total_correct_out_of_6"] == 3
    assert e3["balanced_6_task_transfer"]["domain_general_inequality"]["total_correct_out_of_6"] == 6
    assert not e3["equal_capacity_2slot_evstore"]["init_false_false"]
    assert e3["equal_capacity_2slot_evstore"]["contrasting_fit_false_true"]
    assert not e3["equal_capacity_2slot_evstore"]["ablated_duplicate_true_true"]

    out_path = Path(__file__).resolve().parent / "phase_aa_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    print(f"Exp1 (Hypothetical Pareto): {e1['pareto_frontier_size']}/7 non-dominated")
    print(
        f"Exp2 (Exact k=7, p_marg=0.346): indep_maj={e2['by_agent_count']['k=7']['indep_matched_majority_error']:.6f}, "
        f"corr_maj={e2['by_agent_count']['k=7']['correlated_majority_error']:.6f}, "
        f"P(err|unam): indep={e2['by_agent_count']['k=7']['indep_error_given_unanimity']:.6f} vs "
        f"corr={e2['by_agent_count']['k=7']['correlated_error_given_unanimity']:.6f}"
    )
    print(
        f"Exp3 (Exact): 512 digraphs -> {e3['n3_all_512_digraphs']['siw_recurrent_true']} true / "
        f"{e3['n3_all_512_digraphs']['siw_recurrent_false']} false, "
        f"S_3 invariant={e3['n3_all_512_digraphs']['s3_relabeling_checks_invariant']}/3072"
    )


if __name__ == "__main__":
    main()
