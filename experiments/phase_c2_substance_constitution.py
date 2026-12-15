#!/usr/bin/env python3
"""
Phase C2 — The Constitution of Substance: Exhaustive Finite Search & Witness Verification
(Pure Python Standard Library Only)

Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path
from typing import Dict, List, Set, Tuple


Pair = Tuple[int, int]
Triple = Tuple[int, int, int]


class FiniteRPFrame:
    def __init__(self, n: int, fit: Set[Pair], art: Set[Triple]) -> None:
        self.n = n
        self.fit = fit
        self.art = art
        for a, b, _s in art:
            if (a, b) not in fit:
                raise ValueError(f"Soundness violation: art contains {(a, b, _s)} outside fit")

    def rp_indist(self, x: int, y: int) -> bool:
        for z in range(self.n):
            if ((x, z) in self.fit) != ((y, z) in self.fit):
                return False
            if ((z, x) in self.fit) != ((z, y) in self.fit):
                return False
            for s in range(self.n):
                if ((x, z, s) in self.art) != ((y, z, s) in self.art):
                    return False
                if ((z, x, s) in self.art) != ((z, y, s) in self.art):
                    return False
        return True

    def rp_apart(self, x: int, y: int) -> bool:
        return not self.rp_indist(x, y)

    def has_genesis(self, s: int) -> bool:
        return any((a, b) in self.fit and (a, b, s) in self.art for a in range(self.n) for b in range(self.n))

    def satisfies_congruence(self, s: int) -> bool:
        indist_pairs = [(u, v) for u in range(self.n) for v in range(self.n) if self.rp_indist(u, v)]
        indist_set = set(indist_pairs)
        for a in range(self.n):
            for b in range(self.n):
                if (a, b, s) not in self.art:
                    continue
                for a2 in range(self.n):
                    if (a, a2) not in indist_set:
                        continue
                    for b2 in range(self.n):
                        if (b, b2) not in indist_set:
                            continue
                        for s2 in range(self.n):
                            if (a2, b2, s2) in self.art and not self.rp_indist(s, s2):
                                return False
        return True

    def has_nontrivial_profile(self, s: int) -> bool:
        return any(self.rp_apart(s, y) for y in range(self.n))

    def is_constituted_substance(self, s: int) -> bool:
        return self.has_genesis(s) and self.satisfies_congruence(s) and self.has_nontrivial_profile(s)

    def is_idempotent(self, s: int) -> bool:
        return (s, s, s) in self.art

    def is_processually_passive(self, s: int) -> bool:
        return not any(
            (s, z, t) in self.art or (z, s, t) in self.art
            for z in range(self.n)
            for t in range(self.n)
        )

    def diagonal_predicate(self) -> Tuple[bool, ...]:
        return tuple((x, x) not in self.fit for x in range(self.n))

    def diagonal_is_unrealized(self) -> bool:
        diag = self.diagonal_predicate()
        for s in range(self.n):
            prof = tuple((s, x) in self.fit for x in range(self.n))
            if prof == diag:
                return False
        return True


def verify_exhaustive_n2() -> Dict[str, object]:
    n = 2
    all_pairs = [(a, b) for a in range(n) for b in range(n)]
    total_frames = 0
    frames_with_substance = 0
    total_substances = 0
    non_idempotent_substances = 0
    passive_substances = 0
    fit_only_substance_failures = 0
    universal_uniform_failures = 0
    diagonal_counterexamples = 0

    for fit_mask in range(1 << (n * n)):
        fit = {all_pairs[i] for i in range(4) if (fit_mask >> i) & 1}
        fit_list = sorted(fit)
        # All subsets of fit_list x {0, 1} give ALL sound n=2 RPFrames (sum_k C(4,k)*4^k = 625)
        allowed_triples = [(a, b, s) for (a, b) in fit_list for s in range(n)]
        for art_mask in range(1 << len(allowed_triples)):
            art = {allowed_triples[j] for j in range(len(allowed_triples)) if (art_mask >> j) & 1}
            frame = FiniteRPFrame(n, fit, art)
            total_frames += 1

            if not frame.diagonal_is_unrealized():
                diagonal_counterexamples += 1

            subs = [s for s in range(n) if frame.is_constituted_substance(s)]
            if subs:
                frames_with_substance += 1
                total_substances += len(subs)
                for s in subs:
                    if not frame.is_idempotent(s):
                        non_idempotent_substances += 1
                    if frame.is_processually_passive(s):
                        passive_substances += 1

            if not art and subs:
                fit_only_substance_failures += 1
            if len(fit) == n * n and len(art) == n * n * n and subs:
                universal_uniform_failures += 1

    return {
        "n": n,
        "total_frames_enumerated": total_frames,
        "expected_exact_count_5_pow_4": 5**4,
        "frames_with_constituted_substance": frames_with_substance,
        "total_constituted_substances": total_substances,
        "non_idempotent_substances": non_idempotent_substances,
        "passive_substances": passive_substances,
        "fit_only_substance_counterexamples": fit_only_substance_failures,
        "universal_uniform_counterexamples": universal_uniform_failures,
        "diagonal_non_totality_counterexamples": diagonal_counterexamples,
    }


def verify_exhaustive_n3_fit_sweep() -> Dict[str, object]:
    n = 3
    all_pairs = [(a, b) for a in range(n) for b in range(n)]
    fit_only_counterexamples = 0
    uniform_full_art_substances = 0
    diagonal_counterexamples = 0
    selective_deterministic_frames = 0
    selective_frames_with_substance = 0
    total_selective_substances = 0
    non_idempotent_substances = 0
    passive_substances = 0

    for fit_mask in range(1 << (n * n)):
        fit = {all_pairs[i] for i in range(n * n) if (fit_mask >> i) & 1}

        # 1. Fit-only frame (empty articulation)
        f_only = FiniteRPFrame(n, fit, set())
        if not f_only.diagonal_is_unrealized():
            diagonal_counterexamples += 1
        if any(f_only.is_constituted_substance(s) for s in range(n)):
            fit_only_counterexamples += 1

        # 2. Uniformly total multi-valued articulation on fitting pairs: (a, b, s) for all s in 0..2
        if fit:
            art_uniform = {(a, b, s) for (a, b) in fit for s in range(n)}
            f_unif = FiniteRPFrame(n, fit, art_uniform)
            uniform_full_art_substances += sum(
                1 for s in range(n) if f_unif.is_constituted_substance(s)
            )

        # 3. Canonical single-target articulation rule for each non-empty fit matrix (target = 2 if (0,1) in fit else (a+b+1)%3)
        if fit:
            art_det = {(a, b, (a + 2 * b + 1) % n) for (a, b) in fit}
            f_det = FiniteRPFrame(n, fit, art_det)
            selective_deterministic_frames += 1
            subs = [s for s in range(n) if f_det.is_constituted_substance(s)]
            if subs:
                selective_frames_with_substance += 1
                total_selective_substances += len(subs)
                for s in subs:
                    if not f_det.is_idempotent(s):
                        non_idempotent_substances += 1
                    if f_det.is_processually_passive(s):
                        passive_substances += 1

    return {
        "n": n,
        "total_fit_relations": 1 << (n * n),
        "fit_only_substance_counterexamples": fit_only_counterexamples,
        "uniform_full_art_constituted_substances": uniform_full_art_substances,
        "diagonal_non_totality_counterexamples": diagonal_counterexamples,
        "selective_deterministic_frames_checked": selective_deterministic_frames,
        "selective_frames_with_substance": selective_frames_with_substance,
        "total_selective_substances": total_selective_substances,
        "non_idempotent_substances": non_idempotent_substances,
        "passive_substances": passive_substances,
    }


def verify_lean_witnesses() -> Dict[str, object]:
    # CE121: passiveFrame (Fin 3)
    passive = FiniteRPFrame(
        3,
        fit={(0, 1), (0, 2)},
        art={(0, 1, 2)},
    )
    ce121 = {
        "substance_2": passive.is_constituted_substance(2),
        "idempotent_2": passive.is_idempotent(2),
        "passive_2": passive.is_processually_passive(2),
        "diagonal_unrealized": passive.diagonal_is_unrealized(),
    }
    assert ce121["substance_2"] and not ce121["idempotent_2"] and ce121["passive_2"] and ce121["diagonal_unrealized"]

    # CE122: fitOnlyFrame and unselectiveFrame (Bool)
    fit_only = FiniteRPFrame(2, fit={(0, 1), (1, 0)}, art=set())
    unselective = FiniteRPFrame(
        2,
        fit={(a, b) for a in range(2) for b in range(2)},
        art={(a, b, s) for a in range(2) for b in range(2) for s in range(2)},
    )
    ce122 = {
        "fit_only_apart_0_1": fit_only.rp_apart(0, 1),
        "fit_only_substances": [s for s in range(2) if fit_only.is_constituted_substance(s)],
        "unselective_apart_pairs": [(x, y) for x in range(2) for y in range(2) if unselective.rp_apart(x, y)],
        "unselective_substances": [s for s in range(2) if unselective.is_constituted_substance(s)],
    }
    assert ce122["fit_only_apart_0_1"]
    assert ce122["fit_only_substances"] == []
    assert ce122["unselective_apart_pairs"] == []
    assert ce122["unselective_substances"] == []

    # CE123: derivPartFrame (Fin 4)
    deriv_part = FiniteRPFrame(
        4,
        fit={(0, 1), (0, 2), (0, 3)},
        art={(0, 1, 2), (0, 2, 3)},
    )
    ce123 = {
        "substance_2": deriv_part.is_constituted_substance(2),
        "substance_3": deriv_part.is_constituted_substance(3),
        "idempotent_2": deriv_part.is_idempotent(2),
        "direct_0_1_to_3": (0, 1, 3) in deriv_part.art,
        "direct_1_0_to_3": (1, 0, 3) in deriv_part.art,
        "diagonal_unrealized": deriv_part.diagonal_is_unrealized(),
    }
    assert (
        ce123["substance_2"]
        and ce123["substance_3"]
        and not ce123["idempotent_2"]
        and not ce123["direct_0_1_to_3"]
        and not ce123["direct_1_0_to_3"]
        and ce123["diagonal_unrealized"]
    )

    # CE124: Two-sorted Fin 3 -> Fin 2 injective re-entry impossibility (all 2^3 = 8 maps)
    all_fin3_to_fin2 = list(itertools.product(range(2), repeat=3))
    injective_count = sum(1 for f in all_fin3_to_fin2 if len(set(f)) == 3)
    ce124 = {
        "total_maps_fin3_to_fin2": len(all_fin3_to_fin2),
        "injective_maps_fin3_to_fin2": injective_count,
    }
    assert injective_count == 0

    # CE125: ambigFrame (Fin 4)
    ambig = FiniteRPFrame(
        4,
        fit={(0, 1), (0, 2)},
        art={(0, 1, 2), (0, 1, 3)},
    )
    ce125 = {
        "apart_2_3": ambig.rp_apart(2, 3),
        "substance_2": ambig.is_constituted_substance(2),
        "substance_3": ambig.is_constituted_substance(3),
    }
    assert ce125["apart_2_3"] and not ce125["substance_2"] and not ce125["substance_3"]

    return {
        "CE121_passiveFrame": ce121,
        "CE122_joint_necessity": ce122,
        "CE123_derivPartFrame": ce123,
        "CE124_reentry_pigeonhole": ce124,
        "CE125_ambigFrame": ce125,
    }


def main() -> None:
    payload = {
        "phase": "C2",
        "title": "The Constitution of Substance",
        "exhaustive_n2": verify_exhaustive_n2(),
        "exhaustive_n3_fit_sweep": verify_exhaustive_n3_fit_sweep(),
        "lean_witness_verification": verify_lean_witnesses(),
    }
    out_path = Path(__file__).resolve().parent / "phase_c2_results.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
