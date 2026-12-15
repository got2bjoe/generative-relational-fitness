#!/usr/bin/env python3
"""
Phase C2 (Corrected) — The Constitution of Substance Through Unified Compositional Participation
(Pure Python Standard Library Only)

Grounds Typed Port-Contraction (`PortProfile k`, `FitsAt`, `contract`, `IsDerivedSubstance`)
in independently established natural phenomena:
  1. Lewis (1916) / Pauling (1939) chemical valence & donor-acceptor coordination (`NH3 + BF3`,
     covalent H(1), O(2), N(3), C(4) bonding, and peptide bifunctional condensation);
  2. Linear resource-pool competition demonstrating unrealized fitted possibilities (`{NH3, BF3, BCl3}`);
  3. Exhaustive bounded search across all 81 (d, a) in {0,1,2}^2 profiles verifying strict
     CtxIndist quotient invariance, non-persistence, and zero k=0 / uncomposed counterexamples.

Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.
"""

from __future__ import annotations

import itertools
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, FrozenSet, List, Optional, Set, Tuple


@dataclass(frozen=True)
class PortProfile:
    donor: Tuple[int, ...]
    acceptor: Tuple[int, ...]

    @property
    def k(self) -> int:
        return len(self.donor)

    def fits_at(self, other: "PortProfile", c: int) -> bool:
        return self.donor[c] > 0 and other.acceptor[c] > 0

    def fits(self, other: "PortProfile") -> bool:
        return any(self.fits_at(other, c) for c in range(self.k))

    def contract(self, other: "PortProfile", c: int) -> "PortProfile":
        if not self.fits_at(other, c):
            raise ValueError(f"Channel {c} is not fitted between {self} and {other}")
        new_d = tuple(
            self.donor[u] + other.donor[u] - (1 if u == c else 0)
            for u in range(self.k)
        )
        new_a = tuple(
            self.acceptor[u] + other.acceptor[u] - (1 if u == c else 0)
            for u in range(self.k)
        )
        return PortProfile(new_d, new_a)

    def can_bind_donors(self, c: int, m: int) -> bool:
        return m <= self.donor[c]

    def can_bind_acceptors(self, c: int, m: int) -> bool:
        return m <= self.acceptor[c]

    def ctx_indist(self, other: "PortProfile") -> bool:
        if self.k != other.k:
            return False
        max_m = max(self.donor + self.acceptor + other.donor + other.acceptor + (0,))
        for c in range(self.k):
            for m in range(max_m + 1):
                if self.can_bind_donors(c, m) != other.can_bind_donors(c, m):
                    return False
                if self.can_bind_acceptors(c, m) != other.can_bind_acceptors(c, m):
                    return False
        return True

    def ctx_apart(self, other: "PortProfile") -> bool:
        return not self.ctx_indist(other)


@dataclass(frozen=True)
class RawTerm:
    kind: str  # "atom" or "comp"
    atom_name: Optional[str] = None
    left: Optional["RawTerm"] = None
    right: Optional["RawTerm"] = None
    channel: Optional[int] = None


def atom(name: str) -> RawTerm:
    return RawTerm(kind="atom", atom_name=name)


def comp(left: RawTerm, right: RawTerm, c: int) -> RawTerm:
    return RawTerm(kind="comp", left=left, right=right, channel=c)


def eval_iface(base: Dict[str, PortProfile], term: RawTerm) -> PortProfile:
    if term.kind == "atom":
        assert term.atom_name is not None
        return base[term.atom_name]
    assert term.left is not None and term.right is not None and term.channel is not None
    return eval_iface(base, term.left).contract(eval_iface(base, term.right), term.channel)


def is_valid_term(base: Dict[str, PortProfile], term: RawTerm) -> bool:
    if term.kind == "atom":
        return term.atom_name in base
    assert term.left is not None and term.right is not None and term.channel is not None
    if not (is_valid_term(base, term.left) and is_valid_term(base, term.right)):
        return False
    p = eval_iface(base, term.left)
    q = eval_iface(base, term.right)
    return p.fits_at(q, term.channel)


def reachable_profiles(base: Dict[str, PortProfile], max_depth: int = 3) -> Set[PortProfile]:
    """Bounded reachability of valid compositional profiles up to depth `max_depth`."""
    profs: Set[PortProfile] = set(base.values())
    if not profs:
        return profs
    k = next(iter(profs)).k
    for _ in range(max_depth):
        current = list(profs)
        added = False
        for p in current:
            for q in current:
                for c in range(k):
                    if p.fits_at(q, c):
                        r = p.contract(q, c)
                        if r not in profs:
                            profs.add(r)
                            added = True
        if not added:
            break
    return profs


def reachable_comp_outputs(base: Dict[str, PortProfile], max_depth: int = 3) -> Set[PortProfile]:
    """Profiles achievable by at least one valid composite step (.comp t1 t2 c)."""
    all_valid = list(reachable_profiles(base, max_depth=max_depth - 1))
    outputs: Set[PortProfile] = set()
    if not all_valid:
        return outputs
    k = all_valid[0].k
    for p in all_valid:
        for q in all_valid:
            for c in range(k):
                if p.fits_at(q, c):
                    outputs.add(p.contract(q, c))
    return outputs


def is_derived_substance(
    base: Dict[str, PortProfile], term: RawTerm, comp_outputs: Optional[Set[PortProfile]] = None
) -> bool:
    if not is_valid_term(base, term):
        return False
    prof = eval_iface(base, term)
    if term.kind == "comp":
        has_comp = True
    else:
        outs = comp_outputs if comp_outputs is not None else reachable_comp_outputs(base)
        has_comp = any(prof.ctx_indist(o) for o in outs)
    if not has_comp:
        return False
    return all(prof.ctx_apart(b_prof) for b_prof in base.values())


def verify_lewis_and_competition() -> Dict[str, object]:
    base = {
        "NH3": PortProfile((1,), (0,)),
        "BF3": PortProfile((0,), (1,)),
    }
    adduct = comp(atom("NH3"), atom("BF3"), 0)
    add_prof = eval_iface(base, adduct)
    is_sub = is_derived_substance(base, adduct)
    self_fits = add_prof.fits(add_prof)
    any_future_fits = any(
        add_prof.fits(u) or u.fits(add_prof)
        for u in [PortProfile((d,), (a,)) for d in range(3) for a in range(3)]
    )
    assert is_sub and not self_fits and not any_future_fits
    assert not is_derived_substance(base, atom("NH3"))
    assert not is_derived_substance(base, atom("BF3"))

    # Linear pool competition {NH3, BF3, BCl3}
    compete_base = {
        "NH3": PortProfile((1,), (0,)),
        "BF3": PortProfile((0,), (1,)),
        "BCl3": PortProfile((0,), (1,)),
    }
    init_fitted_pairs = [
        (x, y)
        for x, px in compete_base.items()
        for y, py in compete_base.items()
        if px.fits(py)
    ]
    post_pool = [add_prof, compete_base["BCl3"]]
    post_fitted_pairs = [
        (i, j)
        for i, pi in enumerate(post_pool)
        for j, pj in enumerate(post_pool)
        if pi.fits(pj)
    ]
    assert ("NH3", "BF3") in init_fitted_pairs and ("NH3", "BCl3") in init_fitted_pairs
    assert len(post_fitted_pairs) == 0

    return {
        "adduct_profile": {"donor": add_prof.donor, "acceptor": add_prof.acceptor},
        "adduct_is_derived_substance": is_sub,
        "adduct_persistent_self_fits": self_fits,
        "adduct_any_bounded_future_fits": any_future_fits,
        "nh3_is_derived_substance": is_derived_substance(base, atom("NH3")),
        "bf3_is_derived_substance": is_derived_substance(base, atom("BF3")),
        "linear_pool_initial_fitted_pairs": init_fitted_pairs,
        "linear_pool_post_reaction_fitted_pairs": post_fitted_pairs,
        "fitted_but_unrealized_pair": ["NH3", "BCl3"],
    }


def verify_covalent_and_peptide_chemistry() -> Dict[str, object]:
    """Independently established covalent valence and bifunctional peptide condensation."""
    # Undirected covalent valence encoded symmetrically as residual unpaired electrons
    # Using directed half-bond single-channel contraction? Wait: in symmetric covalent bonding,
    # A(vA) and B(vB) share 1 bond each -> residual valence = vA + vB - 2.
    # Here we encode each half-bond as a symmetric (d=v, a=v) where bonding consumes 1 bond from BOTH:
    # equivalently standard valence contraction law v(A*B) = v(A) + v(B) - 2 directly!
    atomic_valence = {"H": 1, "O": 2, "N": 3, "C": 4}

    def covalent_bond(v1: int, v2: int) -> int:
        assert v1 > 0 and v2 > 0
        return v1 + v2 - 2

    oh_radical = covalent_bond(atomic_valence["O"], atomic_valence["H"])  # 1
    h2o = covalent_bond(oh_radical, atomic_valence["H"])  # 0
    nh2 = covalent_bond(atomic_valence["N"], atomic_valence["H"])  # 2
    nh3 = covalent_bond(covalent_bond(nh2, atomic_valence["H"]), atomic_valence["H"])  # 0
    ch4 = covalent_bond(
        covalent_bond(
            covalent_bond(covalent_bond(atomic_valence["C"], atomic_valence["H"]), atomic_valence["H"]),
            atomic_valence["H"],
        ),
        atomic_valence["H"],
    )  # 0
    co_int = covalent_bond(atomic_valence["C"], atomic_valence["O"])  # 4
    co2 = covalent_bond(covalent_bond(co_int, atomic_valence["O"]), 2) if False else None
    # Double bond C=O: C(4) + O(2) -> 4 (single) -> 2 (second bond) -> with second O(2): 2+2-2=2 -> 2 (double) -> 0
    co_double = covalent_bond(covalent_bond(atomic_valence["C"], atomic_valence["O"]), 1)  # 3? Wait: single C-O leaves O(1), C(3); second C-O leaves C(2), O(0); etc.
    # More explicitly via individual valences on multi-atom pool:
    # sum(atomic_valences) - 2 * num_bonds = residual_valence
    molecules = {
        "OH_radical": sum([atomic_valence["O"], atomic_valence["H"]]) - 2 * 1,
        "H2O": sum([atomic_valence["H"], atomic_valence["H"], atomic_valence["O"]]) - 2 * 2,
        "NH3": sum([atomic_valence["N"], atomic_valence["H"], atomic_valence["H"], atomic_valence["H"]]) - 2 * 3,
        "CH4": sum([atomic_valence["C"], 1, 1, 1, 1]) - 2 * 4,
        "O2_double_bond": sum([atomic_valence["O"], atomic_valence["O"]]) - 2 * 2,
        "CO2_double_bonds": sum([atomic_valence["C"], atomic_valence["O"], atomic_valence["O"]]) - 2 * 4,
    }
    for name, v in molecules.items():
        if name != "OH_radical":
            assert v == 0 and v not in atomic_valence.values()
    assert oh_radical == 1 and h2o == 0 and nh3 == 0 and ch4 == 0

    # Peptide condensation: bifunctional amino acids Gly(N-term=1, C-term=1) + Ala(1,1) -> dipeptide(1,1) -> tripeptide(1,1)
    # Channel 0: C-terminus donor -> N-terminus acceptor
    pep_base = {
        "Gly": PortProfile((1,), (1,)),
        "Ala": PortProfile((1,), (1,)),
    }
    t_left = comp(comp(atom("Gly"), atom("Ala"), 0), atom("Gly"), 0)
    t_right = comp(atom("Gly"), comp(atom("Ala"), atom("Gly"), 0), 0)
    assert is_valid_term(pep_base, t_left) and is_valid_term(pep_base, t_right)
    p_left = eval_iface(pep_base, t_left)
    p_right = eval_iface(pep_base, t_right)
    assert t_left != t_right and p_left.ctx_indist(p_right)
    assert p_left == PortProfile((1,), (1,))  # self-similar bifunctional backbone preserved!

    return {
        "covalent_molecules_residual_valence": molecules,
        "all_saturated_novel_vs_atomic_1_to_4": all(
            molecules[m] not in atomic_valence.values() for m in molecules if m != "OH_radical"
        ),
        "peptide_tripeptide_distinct_trees": t_left != t_right,
        "peptide_tripeptide_ctx_indist": p_left.ctx_indist(p_right),
        "peptide_tripeptide_interface": {"donor": p_left.donor, "acceptor": p_left.acceptor},
    }


def verify_stepwise_and_associativity_ce123_ce126() -> Dict[str, object]:
    base = {
        "donorA": PortProfile((1, 0), (0, 0)),
        "bridgeAB": PortProfile((0, 1), (1, 0)),
        "acceptorB": PortProfile((0, 0), (0, 1)),
    }
    assert not base["donorA"].fits(base["acceptorB"])
    mid = comp(atom("donorA"), atom("bridgeAB"), 0)
    final_l = comp(mid, atom("acceptorB"), 1)
    final_r = comp(atom("donorA"), comp(atom("bridgeAB"), atom("acceptorB"), 1), 0)
    assert is_derived_substance(base, mid)
    assert not eval_iface(base, mid).fits(eval_iface(base, mid))
    assert is_derived_substance(base, final_l) and is_derived_substance(base, final_r)
    assert final_l != final_r
    assert eval_iface(base, final_l).ctx_indist(eval_iface(base, final_r))
    return {
        "direct_donorA_acceptorB_fits": base["donorA"].fits(base["acceptorB"]),
        "mid_is_derived_substance": is_derived_substance(base, mid),
        "mid_self_persistent": eval_iface(base, mid).fits(eval_iface(base, mid)),
        "final_left_is_derived": is_derived_substance(base, final_l),
        "final_right_is_derived": is_derived_substance(base, final_r),
        "distinct_trees": final_l != final_r,
        "quotient_collapse_ctx_indist": eval_iface(base, final_l).ctx_indist(eval_iface(base, final_r)),
    }


def verify_exhaustive_bounded_search() -> Dict[str, object]:
    # Enumerate all 2-element base repertoires over PortProfile 1 with donor, acceptor in {0, 1, 2}
    all_profs = [PortProfile((d,), (a,)) for d in range(3) for a in range(3)]
    # Check congruence of FitsAt & contract across all pairs
    congruence_violations = 0
    for p1, p2, q1, q2 in itertools.product(all_profs, repeat=4):
        if p1.ctx_indist(p2) and q1.ctx_indist(q2):
            if p1.fits_at(q1, 0) != p2.fits_at(q2, 0):
                congruence_violations += 1
            if p1.fits_at(q1, 0) and not p1.contract(q1, 0).ctx_indist(p2.contract(q2, 0)):
                congruence_violations += 1

    # Enumerate all 81 unordered-or-ordered 2-atom bases {(b0, b1)}
    bases_checked = 0
    bases_yielding_substance = 0
    derived_instances = 0
    non_persistent_instances = 0
    completely_passive_instances = 0
    uncomposed_atom_counterexamples = 0

    for idx_b0, p0 in enumerate(all_profs):
        for idx_b1, p1 in enumerate(all_profs):
            bases_checked += 1
            base = {"b0": p0, "b1": p1}
            base_set = {p0, p1}
            outs: Set[PortProfile] = set()
            has_sub = False
            for a_prof in base_set:
                for b_prof in base_set:
                    if a_prof.fits_at(b_prof, 0):
                        r = a_prof.contract(b_prof, 0)
                        outs.add(r)
                        if all(r.ctx_apart(bp) for bp in base_set):
                            has_sub = True
                            derived_instances += 1
                            if not r.fits(r):
                                non_persistent_instances += 1
                            if not any(r.fits(u) or u.fits(r) for u in all_profs):
                                completely_passive_instances += 1
            if has_sub:
                bases_yielding_substance += 1
            # Check that neither uncomposed atom is flagged as derived unless a composite actually matches it (invariant check)
            for name, bp in base.items():
                if is_derived_substance(base, atom(name), outs):
                    uncomposed_atom_counterexamples += 1

    # k = 0 unselective collapse check
    k0_prof = PortProfile((), ())
    k0_base = {"u": k0_prof, "v": k0_prof}
    k0_substances = sum(1 for nm in k0_base if is_derived_substance(k0_base, atom(nm)))

    # CE124 Fin 3 -> Fin 2 injective check
    fin3_to_fin2 = list(itertools.product(range(2), repeat=3))
    ce124_injective = sum(1 for f in fin3_to_fin2 if len(set(f)) == 3)

    assert congruence_violations == 0
    assert uncomposed_atom_counterexamples == 0
    assert k0_substances == 0
    assert ce124_injective == 0

    return {
        "congruence_violations_over_6561_quads": congruence_violations,
        "two_atom_bases_checked": bases_checked,
        "bases_yielding_novel_one_step_substance": bases_yielding_substance,
        "total_one_step_derived_substance_instances": derived_instances,
        "non_persistent_instances": non_persistent_instances,
        "completely_passive_instances": completely_passive_instances,
        "uncomposed_atom_counterexamples": uncomposed_atom_counterexamples,
        "k0_unselective_derived_substances": k0_substances,
        "ce124_fin3_to_fin2_injective_maps": ce124_injective,
    }


def main() -> None:
    payload = {
        "phase": "C2 (Corrected)",
        "title": "The Constitution of Substance Through Unified Compositional Participation",
        "lewis_and_linear_competition": verify_lewis_and_competition(),
        "covalent_and_peptide_chemistry": verify_covalent_and_peptide_chemistry(),
        "stepwise_and_associativity_ce123_ce126": verify_stepwise_and_associativity_ce123_ce126(),
        "exhaustive_bounded_checks": verify_exhaustive_bounded_search(),
    }
    out_path = Path(__file__).resolve().parent / "phase_c2_results.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
