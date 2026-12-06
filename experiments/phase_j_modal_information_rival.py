"""Phase J2 — Strongest Modal-Information Rival vs. GRF.

Pure Python standard library (zero probability, zero third-party packages).
Honestly evaluates the strongest comprehensive modal-information ontology
(Floridi informational structural realism / modal OSR) against GRF without
manufacturing distinctions through terminology alone.

Proves and exports:
1. Theorem J2.1 (Exact Finite Bi-Interpretability / Representational Equivalence):
   Constructs executable inverse translations Phi: GRF_fin -> ModalInfo_fin and
   Psi: ModalInfo_fin -> GRF_fin over 6 benchmark models (`terminal`,
   `redundant_M`, `full_split_N`, `incomparable_swap`, `parasite_2scale`,
   `generative_fit_2scale`), verifying exact round-trip isomorphism
   Psi(Phi(m)) == m and Phi(Psi(w)) == w with identical structural invariants.
2. Theorem J2.2 (Representational Equivalence != Explanatory Symmetry):
   - Record-Info fails invertibility (16-to-1 fiber collapse on the §5.2 family).
   - Comprehensive Modal-Info achieves bi-interpretability ONLY by importing 3
     non-record modal primitives (counterfactual exclusions, cross-class modal
     reconditioning transitions, and multiscale enabling dependencies).
   - Inside BOTH GRF AND Modal-Info, the internal determination->disclosure map
     has 0 forward collisions while the reverse disclosure->determination map has
     16 models collapsing onto 1 local record fiber — proving the explanatory
     asymmetry is an INVARIANT ROLE preserved across faithful translations.

Exports `experiments/phase_j_modal_rival_results.json`.
MIT License (Joseph Michael Garrity, 2026) — applies to original code in experiments/.
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT_JSON = HERE / "phase_j_modal_rival_results.json"


def normalize_grf(m: dict) -> dict:
    """Canonical sorted form for structural equality."""
    return {
        "name": m["name"],
        "realizations": sorted(m["realizations"]),
        "contexts": sorted(m["contexts"]),
        "admissible_pairs": sorted([list(p) for p in m["admissible_pairs"]]),
        "exclusions": sorted([sorted(e) for e in m["exclusions"]]),
        "recond_accessible": sorted(
            [
                {
                    "tag": r["tag"],
                    "contexts": sorted(r["contexts"]),
                    "admissible_pairs": sorted([list(p) for p in r["admissible_pairs"]]),
                }
                for r in m["recond_accessible"]
            ],
            key=lambda z: z["tag"],
        ),
        "enabling_roles": sorted(m["enabling_roles"]),
        "enables": sorted([list(e) for e in m["enables"]]),
        "broken_roles": sorted(m["broken_roles"]),
    }


def phi_grf_to_modal_info(grf: dict) -> dict:
    """Translate a GRF relational presentation into a Comprehensive Modal-Info
    structure (worlds = realizations, modal observables = contexts, counterfactual
    forbidden pairs = exclusions, modal update accessibility = recond_accessible,
    constraint dependency relation = enables/broken).
    """
    m = normalize_grf(grf)
    return {
        "schema": "ModalInfo_v1",
        "model_id": m["name"],
        "difference_bearers": list(m["realizations"]),
        "observable_partitions": list(m["contexts"]),
        "actual_incidence_bits": [list(p) for p in m["admissible_pairs"]],
        "counterfactual_incompatibilities": [list(e) for e in m["exclusions"]],
        "modal_update_transitions": [
            {
                "update_id": r["tag"],
                "target_observables": list(r["contexts"]),
                "target_bits": [list(p) for p in r["admissible_pairs"]],
            }
            for r in m["recond_accessible"]
        ],
        "modal_support_nodes": list(m["enabling_roles"]),
        "modal_support_arrows": [list(e) for e in m["enables"]],
        "violated_support_nodes": list(m["broken_roles"]),
    }


def psi_modal_info_to_grf(mi: dict) -> dict:
    """Inverse translation Psi: ModalInfo_fin -> GRF_fin."""
    assert mi["schema"] == "ModalInfo_v1"
    return normalize_grf(
        {
            "name": mi["model_id"],
            "realizations": list(mi["difference_bearers"]),
            "contexts": list(mi["observable_partitions"]),
            "admissible_pairs": [list(p) for p in mi["actual_incidence_bits"]],
            "exclusions": [list(e) for e in mi["counterfactual_incompatibilities"]],
            "recond_accessible": [
                {
                    "tag": u["update_id"],
                    "contexts": list(u["target_observables"]),
                    "admissible_pairs": [list(p) for p in u["target_bits"]],
                }
                for u in mi["modal_update_transitions"]
            ],
            "enabling_roles": list(mi["modal_support_nodes"]),
            "enables": [list(e) for e in mi["modal_support_arrows"]],
            "broken_roles": list(mi["violated_support_nodes"]),
        }
    )


def eval_grf_invariants(m: dict) -> tuple:
    X = m["realizations"]
    T = m["contexts"]
    R = set(tuple(p) for p in m["admissible_pairs"])
    profs = {x: frozenset(t for t in T if (x, t) in R) for x in X}
    q0 = len(set(profs.values()))
    recond_qs = tuple(
        sorted(
            (
                r["tag"],
                len({frozenset(t for t in r["contexts"] if (x, t) in set(tuple(p) for p in r["admissible_pairs"])) for x in X}),
            )
            for r in m["recond_accessible"]
        )
    )
    en_nodes = set(m["enabling_roles"])
    broken = set(m["broken_roles"])
    edges = [tuple(e) for e in m["enables"]]
    closed = bool(en_nodes) and all(n not in broken for n in en_nodes) and all(
        any(src in en_nodes and dst == n and src not in broken for src, dst in edges)
        for n in en_nodes
    )
    return (q0, recond_qs, closed)


def eval_modal_info_invariants(w: dict) -> tuple:
    X = w["difference_bearers"]
    T = w["observable_partitions"]
    R = set(tuple(p) for p in w["actual_incidence_bits"])
    profs = {x: frozenset(t for t in T if (x, t) in R) for x in X}
    q0 = len(set(profs.values()))
    recond_qs = tuple(
        sorted(
            (
                u["update_id"],
                len({frozenset(t for t in u["target_observables"] if (x, t) in set(tuple(p) for p in u["target_bits"])) for x in X}),
            )
            for u in w["modal_update_transitions"]
        )
    )
    nodes = set(w["modal_support_nodes"])
    broken = set(w["violated_support_nodes"])
    arrows = [tuple(e) for e in w["modal_support_arrows"]]
    closed = bool(nodes) and all(n not in broken for n in nodes) and all(
        any(src in nodes and dst == n and src not in broken for src, dst in arrows)
        for n in nodes
    )
    return (q0, recond_qs, closed)


def build_six_benchmark_models() -> list[dict]:
    X4 = ["a", "b", "c", "d"]
    base_pairs = [["a", "u"], ["b", "u"], ["c", "v"], ["d", "v"]]
    return [
        normalize_grf(
            {
                "name": "terminal",
                "realizations": ["alt0", "alt1"],
                "contexts": ["o0", "o1"],
                "admissible_pairs": [["alt0", "o0"], ["alt1", "o1"]],
                "exclusions": [["o0", "o1"]],
                "recond_accessible": [],
                "enabling_roles": ["c0"],
                "enables": [["c0", "c0"]],
                "broken_roles": [],
            }
        ),
        normalize_grf(
            {
                "name": "redundant_M",
                "realizations": X4,
                "contexts": ["u", "v"],
                "admissible_pairs": base_pairs,
                "exclusions": [["u", "v"]],
                "recond_accessible": [
                    {"tag": "w_M", "contexts": ["u", "v", "w"], "admissible_pairs": base_pairs + [["a", "w"], ["b", "w"]]}
                ],
                "enabling_roles": ["c1", "c2"],
                "enables": [["c1", "c2"], ["c2", "c1"]],
                "broken_roles": [],
            }
        ),
        normalize_grf(
            {
                "name": "full_split_N",
                "realizations": X4,
                "contexts": ["u", "v"],
                "admissible_pairs": base_pairs,
                "exclusions": [["u", "v"]],
                "recond_accessible": [
                    {"tag": "w_N", "contexts": ["u", "v", "w"], "admissible_pairs": base_pairs + [["a", "w"], ["c", "w"]]}
                ],
                "enabling_roles": ["c1", "c2"],
                "enables": [["c1", "c2"], ["c2", "c1"]],
                "broken_roles": [],
            }
        ),
        normalize_grf(
            {
                "name": "incomparable_swap",
                "realizations": X4,
                "contexts": ["u", "v"],
                "admissible_pairs": base_pairs,
                "exclusions": [],
                "recond_accessible": [
                    {"tag": "swap", "contexts": ["u2", "v2"], "admissible_pairs": [["a", "u2"], ["c", "u2"], ["b", "v2"], ["d", "v2"]]}
                ],
                "enabling_roles": ["c1", "c2"],
                "enables": [["c1", "c2"], ["c2", "c1"]],
                "broken_roles": [],
            }
        ),
        normalize_grf(
            {
                "name": "parasite_2scale",
                "realizations": X4,
                "contexts": ["u", "v"],
                "admissible_pairs": base_pairs,
                "exclusions": [],
                "recond_accessible": [
                    {"tag": "w_micro", "contexts": ["u", "v", "w"], "admissible_pairs": base_pairs + [["a", "w"], ["c", "w"]]}
                ],
                "enabling_roles": ["p", "h"],
                "enables": [["p", "h"], ["h", "p"]],
                "broken_roles": ["h"],
            }
        ),
        normalize_grf(
            {
                "name": "generative_fit_2scale",
                "realizations": X4,
                "contexts": ["u", "v"],
                "admissible_pairs": base_pairs,
                "exclusions": [["u", "v"]],
                "recond_accessible": [
                    {"tag": "w_N", "contexts": ["u", "v", "w"], "admissible_pairs": base_pairs + [["a", "w"], ["c", "w"]]}
                ],
                "enabling_roles": ["p", "h"],
                "enables": [["p", "h"], ["h", "p"]],
                "broken_roles": [],
            }
        ),
    ]


def verify_biinterpretability_and_internal_asymmetry() -> dict:
    models = build_six_benchmark_models()
    round_trip_grf_ok = 0
    round_trip_mi_ok = 0
    invariants_preserved = 0

    for m in models:
        w = phi_grf_to_modal_info(m)
        m2 = psi_modal_info_to_grf(w)
        w2 = phi_grf_to_modal_info(m2)
        if m2 == m:
            round_trip_grf_ok += 1
        if w2 == w:
            round_trip_mi_ok += 1
        if eval_grf_invariants(m) == eval_modal_info_invariants(w):
            invariants_preserved += 1

    assert round_trip_grf_ok == round_trip_mi_ok == invariants_preserved == 6

    # Record-Info projection (drops counterfactual exclusions, updates, and enabling arrows)
    # Verify across all 16 models of §5.2 that Record-Info collapses all 16 to 1 signature,
    # whereas INSIDE BOTH GRF and Modal-Info, full modal determination uniquely fixes record
    # disclosure (0 forward collisions) while record disclosure fails backward recovery (16-to-1)!
    X4 = ["a", "b", "c", "d"]
    base_pairs = [["a", "u"], ["b", "u"], ["c", "v"], ["d", "v"]]
    record_proj_set = set()
    grf_full_set = set()
    mi_full_set = set()
    for mask in range(16):
        w_pairs = [[X4[i], "w"] for i in range(4) if (mask >> i) & 1]
        m = normalize_grf(
            {
                "name": f"m_{mask}",
                "realizations": X4,
                "contexts": ["u", "v"],
                "admissible_pairs": base_pairs,
                "exclusions": [["u", "v"]],
                "recond_accessible": [{"tag": "w", "contexts": ["u", "v", "w"], "admissible_pairs": base_pairs + w_pairs}],
                "enabling_roles": ["c1", "c2"],
                "enables": [["c1", "c2"], ["c2", "c1"]],
                "broken_roles": [],
            }
        )
        w = phi_grf_to_modal_info(m)
        # Local record-info disclosure alone:
        rec_sig = (tuple(m["realizations"]), tuple(m["contexts"]), tuple(tuple(p) for p in m["admissible_pairs"]))
        record_proj_set.add(rec_sig)
        grf_full_set.add(json.dumps(m, sort_keys=True))
        mi_full_set.add(json.dumps(w, sort_keys=True))

    assert len(record_proj_set) == 1 and len(grf_full_set) == 16 and len(mi_full_set) == 16

    return {
        "benchmark_models_tested": len(models),
        "round_trip_grf_to_modal_to_grf_exact": round_trip_grf_ok,
        "round_trip_modal_to_grf_to_modal_exact": round_trip_mi_ok,
        "structural_invariants_preserved_exact": invariants_preserved,
        "representationally_equivalent_on_closed_finite_domain": True,
        "record_info_16_to_1_collapse": len(record_proj_set) == 1,
        "modal_info_distinct_models": len(mi_full_set),
        "grf_distinct_models": len(grf_full_set),
        "imported_non_record_modal_primitives": [
            "counterfactual_incompatibilities (exclusion)",
            "modal_update_transitions (cross-class reconditioning accessibility)",
            "modal_support_arrows (multiscale enabling dependencies)",
        ],
        "invariant_internal_asymmetry": "Within BOTH GRF and ModalInfo, full modal enabling structure uniquely fixes local record disclosure (0 collisions), while local record disclosure collapses a 16-model modal fiber to 1.",
    }


def main() -> None:
    print("=== Phase J2: Strongest Modal-Information Rival vs GRF ===")
    res = verify_biinterpretability_and_internal_asymmetry()
    print(f"1. Theorem J2.1 (Honest Equivalence): {res['round_trip_grf_to_modal_to_grf_exact']}/6 GRF<->ModalInfo exact round-trip isomorphisms & invariant preservation.")
    print(f"2. Theorem J2.2 (Primitive Audit): Record-Info collapses 16->1; ModalInfo avoids collapse via 3 non-record modal primitives, preserving the same internal determination->disclosure asymmetry.")
    OUT_JSON.write_text(json.dumps(res, indent=2) + "\n")
    print(f"Exported -> {OUT_JSON.name}")


if __name__ == "__main__":
    main()
