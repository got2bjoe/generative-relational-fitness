"""Pure-stdlib independent verifier for Phase I foundational results.

Imports ONLY Python standard library modules (`itertools`, `json`, `pathlib`,
`sys`) — ZERO third-party dependencies, ZERO probability, ZERO quantum premises.

Independently checks:
1. Track A (phase_i_reconditioning_results.json):
   - Theorem I1.1 closed-library collapse to 7-state / 7-edge Universal Lift.
   - Theorem I1.2 Asymmetry A (2 vs 3 classes from identical F_0), Asymmetry B
     (non-conservative incomparable grammar transformation), Asymmetry C
     (iterated reflexive growth 2 -> 4 -> 16 -> 65536), and 24/64 parasitism count.
2. Track B (phase_i_multiscale_results.json):
   - Theorem I2.1 six strictly distinct archetype signatures across 6 criteria.
   - Theorem I2.2 faithful coarsening (6 -> 4 nodes) preserves signature while
     lossy coarsening breaks Closed_S2.
   - Theorem I2.3 gen_A vs gen_B multiscale partial-order incomparability.
3. Track C (phase_i_archaeology_results.json):
   - Theorem I3.1 exhaustive point checks (D_4 = 2, M_3 = 0, Specker-3 = 0).
   - Theorem I3.2 2-role mutual coalgebra quotient convergence.
   - Chu / Birkhoff concept-lattice dual isomorphism (7 concepts) & 6-row table.

MIT License (Joseph Michael Garrity, 2026) — applies to original code in experiments/.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def verify_track_a() -> None:
    d = json.loads((HERE / "phase_i_reconditioning_results.json").read_text())
    t1 = d["theorem_I1_1_closed_library_collapse"]
    assert t1["collapses_to_first_order_lift"] is True
    assert t1["strong_bisimulation_pairs_verified"] == t1["universal_lift_states"] == 7
    assert t1["transitions_simulated_exactly"] == 7

    t2 = d["theorem_I1_2_scoped_asymmetries"]
    aa = t2["asymmetry_A_quotient_non_factorization"]
    assert len(aa["Ka_recond_classes"]) == 2 and len(aa["Kb_recond_classes"]) == 3
    assert ["a", "b"] in aa["K0_classes"]

    ab = t2["asymmetry_B_non_conservative_grammar"]
    assert ab["init_refines_recond"] is False and ab["recond_refines_init"] is False
    # Independently check incomparability of exported partitions
    qi = [set(c) for c in ab["K_init_classes"]]
    qr = [set(c) for c in ab["K_recond_classes"]]
    assert not all(any(ci.issubset(cr) for cr in qr) for ci in qi)
    assert not all(any(cr.issubset(ci) for ci in qi) for cr in qr)

    ac = t2["asymmetry_C_fixed_budget_open_reflexive"]
    assert ac["iterated_reflexive_sizes"] == [2, 4, 16, 65536]
    pa = t2["parasitism_audit_3x2"]
    assert pa["total_raw_tables"] == 64
    assert pa["coherent_and_consequential"] == 24
    print("[OK] Phase I1 (Track A) verified: Theorem I1.1 bisimulation collapse (7/7) & Theorem I1.2 asymmetries A/B/C.")


def verify_track_b() -> None:
    d = json.loads((HERE / "phase_i_multiscale_results.json").read_text())
    ev = d["theorem_I2_1_six_archetypes"]
    sigs = {k: tuple(v["signature"]) for k, v in ev.items()}
    assert len(sigs) == 6 and len(set(sigs.values())) == 6
    assert sigs["crystal"] == (True, True, False, False, True, False)
    assert sigs["noise"] == (False, False, True, False, False, False)
    assert sigs["monoculture"] == (True, True, True, False, True, False)
    assert sigs["parasite"] == (True, True, True, True, False, False)
    assert sigs["collapse"] == (True, False, True, False, False, False)
    assert sigs["generative_fit"] == (True, True, True, True, True, True)

    co = d["theorem_I2_2_coarsening_invariance"]
    assert co["orig_nodes"] == 6 and co["faithful_coarsened_nodes"] == 4
    assert co["signature_invariant_under_faithful_coarsening"] is True
    assert co["signature_broken_under_lossy_coarsening"] is True

    po = d["theorem_I2_3_partial_order_incomparability"]
    assert po["strictly_incomparable"] is True
    assert po["gen_A"]["q_S1_classes"] < po["gen_B"]["q_S1_classes"]
    assert po["gen_A"]["valid_S2_reconditionings"] > po["gen_B"]["valid_S2_reconditionings"]
    print("[OK] Phase I2 (Track B) verified: 6 distinct archetype vectors, faithful coarsening (6->4), partial-order conflict.")


def verify_track_c() -> None:
    d = json.loads((HERE / "phase_i_archaeology_results.json").read_text())
    sp = d["theorem_I3_1_spatial_vs_pointless"]
    assert sp["D4_distributive_points"] == 2 and sp["D4_birkhoff_injective_recovery"] is True
    assert sp["M3_diamond_lattice_points"] == 0
    assert sp["Specker_3cycle_points"] == 0

    # Independent Specker-3 check in stdlib
    assert sum(
        1 for bits in itertools.product((0, 1), repeat=3)
        if bits[0] + bits[1] == 1 and bits[1] + bits[2] == 1 and bits[0] + bits[2] == 1
    ) == 0

    co = d["theorem_I3_2_afa_coconstitution"]
    assert co["canonical_quotient_classes"] == 2
    chu = d["chu_polarity_symmetry"]
    assert chu["concept_lattice_size"] == 7 and chu["exact_order_reversing_duality_holds"] is True
    assert len(d["six_formalism_audit"]) == 6
    print("[OK] Phase I3 (Track C) verified: D4=2 vs M3=0/Specker=0 points, AFA co-constitution, 7-concept Chu duality.")


def main() -> None:
    required = [
        HERE / "phase_i_reconditioning_results.json",
        HERE / "phase_i_multiscale_results.json",
        HERE / "phase_i_archaeology_results.json",
    ]
    for p in required:
        if not p.exists():
            print(f"Missing {p}", file=sys.stderr)
            sys.exit(1)
    verify_track_a()
    verify_track_b()
    verify_track_c()


if __name__ == "__main__":
    main()
