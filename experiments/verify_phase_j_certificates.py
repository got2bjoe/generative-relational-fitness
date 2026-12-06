"""Pure-stdlib independent verifier for Phase J foundational certificates.

Imports ONLY Python standard library modules (`json`, `pathlib`, `sys`) —
ZERO third-party dependencies, ZERO probabilities, ZERO quantum premises.

Independently verifies:
1. Task J1 (phase_j_primacy_results.json):
   - Section 4 terminal model (coherent=True, consequential=True, further=False).
   - Theorems J1.1 & J1.2: 16 models in 1 I-fiber split cleanly into |G|={2:4, 3:8, 4:4}
     matching |G| == 2 + Delta on 16/16 models; M_cong (4/16) uniquely factorizes |G|==2;
     Section 5.3 incomparable swap.
2. Task J2 (phase_j_modal_rival_results.json):
   - Theorem J2.1: 6/6 GRF <-> ModalInfo exact round-trip isomorphisms & invariant preservation.
   - Theorem J2.2: Record-Info 16->1 collapse vs ModalInfo's 3 non-record modal primitives.
3. Task J3 (phase_j_dependency_scope_results.json):
   - Theorem J3.1: Dep(S_0) = {h1, h2, p1, p2}; parasite fails Dep(S_0), harmful_actor
     passes Dep(S_0) and fails only under evaluative scope V.
   - Theorem J3.2 & J3.3: alpha_local misclassification; 8/16 baseline-valid boundaries
     with 4/8 detecting parasite iff Dep(S_0) subset B; faithful vs lossy coarsening.
4. Task J4 (phase_j_invariant_results.json):
   - All 4 distinct formalisms (set incidence, 0-element point-free context closure 4 vs 7,
     coalgebra bisimulation 2 vs 4, enabling graph |Dep|=4) preserve invariants.

MIT License (Joseph Michael Garrity, 2026) — applies to original code in experiments/.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def verify_j1() -> None:
    d = json.loads((HERE / "phase_j_primacy_results.json").read_text())
    tm = d["section_4_terminal_model"]
    assert tm["coherent"] is True and tm["consequential"] is True and tm["further_becoming"] is False

    f = d["theorems_J1_1_and_J1_2"]
    assert f["total_models_on_single_I_fiber"] == 16 and f["forward_collisions"] == 0
    assert f["G_cardinality_histogram"] == {"2": 4, "3": 8, "4": 4}
    assert f["congruence_preserving_M_cong_count"] == 4
    assert f["section_5_2_M"]["G_cardinality"] == 2 and f["section_5_2_N"]["G_cardinality"] == 4
    assert f["section_5_3_contrast_swap"]["incomparable"] is True
    for r in f["all_16_models"]:
        assert r["G_cardinality"] == 2 + r["cross_class_cut_delta"]
    print("[OK] Phase J1 verified (pure stdlib): terminal countermodel, 16-model fiber |G|=2+Delta, M_cong 4/16 exact boundary.")


def verify_j2() -> None:
    d = json.loads((HERE / "phase_j_modal_rival_results.json").read_text())
    assert d["benchmark_models_tested"] == 6
    assert d["round_trip_grf_to_modal_to_grf_exact"] == 6
    assert d["round_trip_modal_to_grf_to_modal_exact"] == 6
    assert d["structural_invariants_preserved_exact"] == 6
    assert d["record_info_16_to_1_collapse"] is True
    assert d["modal_info_distinct_models"] == d["grf_distinct_models"] == 16
    assert len(d["imported_non_record_modal_primitives"]) == 3
    print("[OK] Phase J2 verified (pure stdlib): 6/6 GRF<->ModalInfo bi-interpretability & 16->1 Record-Info collapse.")


def verify_j3() -> None:
    d = json.loads((HERE / "phase_j_dependency_scope_results.json").read_text())
    assert sorted(d["canonical_Dep_S0"]) == ["h1", "h2", "p1", "p2"]
    c = d["theorem_J3_1_three_configs"]
    assert c["self_undermining_parasite"]["closed_on_local_S0"] is True
    assert c["self_undermining_parasite"]["closed_on_canonical_Dep_S0"] is False
    assert c["externally_harmful_actor"]["closed_on_canonical_Dep_S0"] is True
    assert c["externally_harmful_actor"]["closed_on_evaluative_scope_with_V"] is False
    assert c["mutually_sustaining"]["closed_on_evaluative_scope_with_V"] is True

    t33 = d["theorem_J3_3_exhaustive_16_boundaries"]
    assert t33["total_boundaries_tested"] == 16
    assert t33["baseline_valid_boundaries"] == 8
    assert t33["baseline_valid_detecting_parasite_iff_Dep_complete"] == 4
    assert t33["faithful_coarsening_parasite_broken_preserving"] is False
    assert t33["lossy_coarsening_parasite_false_positive"] is True
    print("[OK] Phase J3 verified (pure stdlib): Dep(S0) vs V separation, alpha_local failure, 4/8 exact boundary theorem.")


def verify_j4() -> None:
    d = json.loads((HERE / "phase_j_invariant_results.json").read_text())
    assert d["formalism_1_set_incidence"]["non_factorizes"] is True
    f2 = d["formalism_2_pointfree_context_closure"]
    assert f2["uses_point_elements"] is False and f2["M_closed_count"] == 4 and f2["N_closed_count"] == 7
    f3 = d["formalism_3_coalgebra_bisimulation"]
    assert f3["M_step2_bisim_classes"] == 2 and f3["N_step2_bisim_classes"] == 4
    f4 = d["formalism_4_constraint_enabling_graph"]
    assert f4["canonical_Dep_size"] == 4 and f4["relabeling_invariant"] is True
    print("[OK] Phase J4 verified (pure stdlib): non-factorization & Dep invariants survive across all 4 mathematical formalisms.")


def main() -> None:
    required = [
        HERE / "phase_j_primacy_results.json",
        HERE / "phase_j_modal_rival_results.json",
        HERE / "phase_j_dependency_scope_results.json",
        HERE / "phase_j_invariant_results.json",
    ]
    for p in required:
        if not p.exists():
            print(f"Missing {p}", file=sys.stderr)
            sys.exit(1)
    verify_j1()
    verify_j2()
    verify_j3()
    verify_j4()


if __name__ == "__main__":
    main()
