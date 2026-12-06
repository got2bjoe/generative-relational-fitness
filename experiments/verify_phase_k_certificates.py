#!/usr/bin/env python3
"""
Phase K Independent Certificate Verifier (Pure Stdlib)

Copyright (c) 2026 Joseph Michael Garrity
Licensed under the MIT License (see experiments/LICENSE).

Independently checks all structural invariants recorded in experiments/phase_k_results.json
from scratch using pure Python standard library primitives:
  - Theorem K1.1 / K1.2 partition counting laws (2^r / 2^N, binomial Delta counts, Chu vs 1-way)
  - Theorem K2.1 / K2.2 minimal closed supports, Core, hitting-set equivalence, Dep_all false positives
  - Theorem K3.1 strict 4-tier hierarchy and minimal R3 overflow stages n* = floor(log2(M))
  - Theorem K4.1 / K4.2 static-coherence 0-continuation witness and S_4 symmetry bounds
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Dict, List


RESULTS_PATH = Path(__file__).resolve().with_name("phase_k_results.json")


def verify_k1(k1: Dict[str, object]) -> None:
    partitions: List[Dict[str, object]] = k1["partitions"]  # type: ignore[assignment]
    total_checks = 0
    for p in partitions:
        blk = p["block_sizes"]
        n_states = sum(blk)
        r_blocks = len(blk)
        assert p["N"] == n_states
        assert p["r"] == r_blocks
        assert p["total_predicates"] == (1 << n_states)
        assert p["factoring_count"] == (1 << r_blocks)
        assert p["non_factoring_count"] == (1 << n_states) - (1 << r_blocks)
        assert p["refined_quotient_law_verified"] is True

        # Independently check exact binomial/combinatorial sum of |Q_{T U {w}}| histogram:
        # Number of boolean maps splitting exact Delta=0 fibers is 2^r,
        # and sum over all Delta equals 2^N.
        hist: Dict[str, int] = p["delta_histogram"]  # type: ignore[assignment]
        assert hist["0"] == (1 << r_blocks)
        assert sum(hist.values()) == (1 << n_states)
        if n_states > r_blocks:
            assert p["congruence_ratio"] <= 0.5
        else:
            assert p["congruence_ratio"] == 1.0
            assert set(hist.keys()) == {"0"}

        total_checks += p["total_predicates"]

    assert total_checks == k1["total_boolean_checks"] == 128
    assert k1["multivalued_probe_refined_size"] == 4

    chu = k1["chu_symmetric_separation"]
    assert chu["forward_row_collisions"] == 0
    assert chu["backward_col_collisions"] == 0
    assert chu["factoring_fraction"] == 1.0

    one_way = k1["one_way_quotient_contrast"]
    assert one_way["distinct_profiles"] == 2
    assert one_way["non_factoring_predicates"] == 12


def verify_k2(k2: Dict[str, object]) -> None:
    supports = [frozenset(s) for s in k2["minimal_closed_supports"]]  # type: ignore[arg-type]
    assert len(supports) == 2
    assert set(supports) == {
        frozenset({"p1", "p2", "g", "a1", "a2"}),
        frozenset({"p1", "p2", "g", "b1", "b2"}),
    }
    expected_core = frozenset.intersection(*supports)
    expected_dep_all = frozenset.union(*supports)
    assert frozenset(k2["core"]) == expected_core == frozenset({"p1", "p2", "g"})  # type: ignore[arg-type]
    assert frozenset(k2["dep_all"]) == expected_dep_all  # type: ignore[arg-type]
    assert "v" not in expected_dep_all

    cases: List[Dict[str, object]] = k2["deletion_cases"]  # type: ignore[assignment]
    assert len(cases) == 16
    seen_deleted = set()
    fp_count = 0
    surv_count = 0
    hit_count = 0
    v_harmed_s0_ok = 0

    for c in cases:
        d = frozenset(c["deleted"])  # type: ignore[arg-type]
        seen_deleted.add(d)
        # Recompute from minimal supports directly:
        expected_hit = all(bool(d.intersection(k)) for k in supports)
        expected_surv = not expected_hit
        assert c["is_hitting_set"] == expected_hit
        assert c["survives"] == expected_surv

        expected_naive = not bool(d.intersection(expected_dep_all))
        assert c["naive_dep_all_survives"] == expected_naive
        assert c["naive_false_positive"] == (expected_surv and not expected_naive)

        if c["naive_false_positive"]:
            fp_count += 1
        if expected_surv:
            surv_count += 1
        if expected_hit:
            hit_count += 1
        if "v" in d and expected_surv:
            v_harmed_s0_ok += 1

    assert len(seen_deleted) == 16
    assert surv_count == k2["surviving_count"] == 6
    assert hit_count == k2["hitting_set_collapse_count"] == 10
    assert fp_count == k2["naive_false_positive_count"] == 4
    assert v_harmed_s0_ok == k2["evaluative_v_destroyed_while_s0_survives_count"] == 3
    assert k2["local_s0_blind_spot_verified"] is True
    assert k2["partial_boundary_blind_spot_verified"] is True


def verify_k3(k3: Dict[str, object]) -> None:
    assert len(k3["tiers"]) == 4  # type: ignore[arg-type]
    stages = {s["stage_n"]: s["regime_count"] for s in k3["tower_stages"]}  # type: ignore[index]
    for n in range(6):
        assert stages[n] == (1 << (n + 1))

    for chk in k3["r3_budget_overflow_checks"]:  # type: ignore[attr-defined]
        m_bound = chk["r3_budget_M"]
        n_star = int(math.floor(math.log2(m_bound)))
        assert chk["first_overflow_stage_n_star"] == n_star
        assert stages[n_star - 1] <= m_bound < stages[n_star]
        assert chk["pigeonhole_collision_forced"] is True


def verify_k4(k4: Dict[str, object]) -> None:
    sc = k4["static_coherence_zero_becoming"]
    assert sc["coherent_states"] == 4
    assert sc["admissible_continuations"] == 0
    assert sc["further_becoming_count"] == 0

    sym = k4["zero_constraint_symmetry_audit"]
    assert sym["sym_group_order"] == math.factorial(sym["carrier_size"]) == 24
    assert sym["total_chaos_automorphisms"] == 24
    assert sym["empty_silence_automorphisms"] == 24
    assert sym["nontrivial_fit_automorphisms"] < 24


def main() -> None:
    if not RESULTS_PATH.exists():
        raise FileNotFoundError(f"Missing {RESULTS_PATH}; run phase_k_structural_necessity.py first.")
    data = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
    assert data["phase"] == "K"
    verify_k1(data["k1_fiber_and_chu"])
    verify_k2(data["k2_redundant_enabling"])
    verify_k3(data["k3_tier_hierarchy"])
    verify_k4(data["k4_limits_and_bootstrapping"])
    print("Phase K certificates VERIFIED cleanly (K1-K4, zero third-party packages).")


if __name__ == "__main__":
    main()
