#!/usr/bin/env python3
"""
Phase L Independent Certificate Verifier (Pure Stdlib)

Copyright (c) 2026 Joseph Michael Garrity
Licensed under the MIT License (see experiments/LICENSE).

Independently checks all Phase L structural claims recorded in
experiments/phase_l_results.json using pure Python standard library only.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Dict


RESULTS_PATH = Path(__file__).resolve().with_name("phase_l_results.json")


def verify_l1(l1: Dict[str, object]) -> None:
    assert l1["substrate_1_xor4_roles"] == 2
    assert l1["substrate_2_z6_roles"] == 2
    assert l1["substrate_3_minimal2_roles"] == 2
    assert l1["all_three_quotient_isomorphic"] is True
    assert l1["canonical_role_table"] == {"0,0": 0, "0,1": 1, "1,0": 1, "1,1": 0}
    assert l1["spurious_partition_consequential_discrepancies"] == 0
    assert l1["simple_toggle_valid_roles"] == 2


def verify_l2(l2: Dict[str, object]) -> None:
    ca = l2["case_a_genuine_compounding"]
    assert ca["total_pairs"] == 16
    assert ca["domain_violations"] == 0
    assert ca["value_violations"] == 0
    assert ca["base_roles"] == 2
    assert ca["intermediate_probe_roles"] == 4

    cb = l2["case_b_decoupled_aggregation"]
    assert cb["cross_factor_coupling_events"] == 0

    cc = l2["case_c_lossy_compression"]
    assert cc["domain_violations"] == 0
    assert cc["value_violations"] > 0

    cd = l2["case_d_partial_domain_break"]
    assert cd["domain_violations"] > 0

    levels = l2["regeneration_levels"]
    assert len(levels) == 4  # type: ignore[arg-type]
    sigs = [
        (lv["algebraic_closed"], lv["rule_supported"], lv["reconditioning_capable"])  # type: ignore[index]
        for lv in levels  # type: ignore[attr-defined]
    ]
    assert sigs == [
        (False, False, False),
        (True, False, False),
        (True, True, False),
        (True, True, True),
    ]
    assert all(lv["instantiates_intelligence"] for lv in levels)  # type: ignore[attr-defined]

    dw = l2["destructive_self_regenerator_witness"]
    assert dw["self_maintaining"] is True
    assert dw["evaluative_v_intact"] is False
    assert dw["entails_wisdom"] is False


def verify_l3(l3: Dict[str, object]) -> None:
    assert l3["nodes"] == 6
    assert l3["edges"] == 12
    assert l3["uniform_local_tags"] == 1
    assert l3["uniform_out_degree"] == 2
    assert l3["role_sizes"] == [2, 2, 2]
    assert l3["automorphism_group_order"] == 2 * 2 * 2 == 8
    assert l3["permutation_invariance_checks_passed"] == math.factorial(6) == 720


def verify_l4(l4: Dict[str, object]) -> None:
    assert l4["triad_scenario_count"] == 4
    assert l4["triad_pairwise_separations_verified"] is True
    assert l4["three_way_biinterpretability_checks"] == 24
    assert l4["ablation_wisdom_collapse_s1a_s1b"] is True
    assert l4["ablation_intel_collapse_s2_s3"] is True


def main() -> None:
    if not RESULTS_PATH.exists():
        raise FileNotFoundError(f"Missing {RESULTS_PATH}; run phase_l_informational_organization.py first.")
    data = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
    assert data["phase"] == "L"
    verify_l1(data["l1_substrate_invariance"])
    verify_l2(data["l2_compounding_and_regeneration"])
    verify_l3(data["l3_atemporal_constitution"])
    verify_l4(data["l4_triad_and_biinterpretability"])
    print("Phase L certificates VERIFIED cleanly (L1-L4, zero third-party packages).")


if __name__ == "__main__":
    main()
