#!/usr/bin/env python3
"""
Lean 4 Formal Verification, Counterexample & Dependency Audit Script (Pure Stdlib)

Copyright (c) 2026 Joseph Michael Garrity
Licensed under the MIT License (see lean/LICENSE).

Features:
  1. Scans all `.lean` files under `lean/` (excluding `.lake/`) for forbidden tokens
     (`sorry`, `admit`, `axiom`, `opaque`, `constant`) outside comments & string literals.
  2. Runs `lake build` (`-DwarningAsError=true`).
  3. Runs `lake env lean GRF/AxiomAudit.lean` -> exports `lean/axiom_audit.json`.
  4. Runs `lake env lean GRF/DependencyExport.lean` -> builds kernel-extracted
     `lean/dependency_registry.json` with forward/transitive dependencies,
     reverse-dependent reverification triggers, `CE1-CE30` refuted-claim records,
     and strict isolation of Stage-2 Mathlib targets & open conjectures.
  5. Supports `--impact <DeclarationName>` to list every downstream theorem/definition
     triggered for reverification when `<DeclarationName>` is edited.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path
from typing import Dict, List, Set


LEAN_ROOT = Path(__file__).resolve().parent.parent
AUDIT_OUT = LEAN_ROOT / "axiom_audit.json"
REGISTRY_OUT = LEAN_ROOT / "dependency_registry.json"
STANDARD_AXIOMS: Set[str] = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_PATTERN = re.compile(r"\b(sorry|admit|axiom|opaque|constant)\b")


REFUTED_ORIGINALS: List[Dict[str, object]] = [
    {
        "id": "CE1",
        "phase_ref": "K2.1 (unqualified)",
        "original_statement": "Every coherent enabling system with a maintenance-closed support admits a minimal closed support, and hitting all minimal supports characterizes collapse.",
        "counterexample_theorem": "GRF.CounterexampleAudit.ce1_infinite_enabling_no_minimal_support",
        "corrected_theorem": "GRF.RedundantSupports.exact_minimal_supports_k1_k2",
        "missing_assumption": "Finiteness / well-foundedness of carrier V (needed for closed supports to bottom out at minimal elements).",
        "philosophical_consequence": "On infinite/open carriers, survivability cannot rely on minimal closed supports alone and must use direct existence of a surviving closed support.",
    },
    {
        "id": "CE2",
        "phase_ref": "K1.1 (unqualified)",
        "original_statement": "Fiber constancy (q x = q y -> w x = w y) alone suffices for w to factor through Q.",
        "counterexample_theorem": "GRF.CounterexampleAudit.ce2_nonsurjective_factorization_fails",
        "corrected_theorem": "GRF.FiberFactorization.fiber_factorization_quot",
        "missing_assumption": "IsSurjective q (which brings Classical.choice) OR canonical quotient target Quot (KernelRel q) (which needs zero choice and no surjectivity).",
        "philosophical_consequence": "Observational distinctions determine properties only over the operative quotient image itself, not arbitrary unpopulated target labels.",
    },
    {
        "id": "CE3",
        "phase_ref": "L2.1 / Manuscript §5 (weak partial rule)",
        "original_statement": "Value-only congruence on defined pairs suffices for a partial composition to induce a role-level partial operation.",
        "counterexample_theorem": "GRF.CounterexampleAudit.ce3_weak_partial_congruence_insufficient",
        "corrected_theorem": "GRF.InformationalOrganization.l2_strong_partial_congruence_quot",
        "missing_assumption": "Domain compatibility (C1): q-equivalent realizations must agree on whether composition is defined.",
        "philosophical_consequence": "Compounding into higher-order operational unities requires compatibility of applicability boundaries, not merely matching output values when defined.",
    },
    {
        "id": "CE4",
        "phase_ref": "L3.1 (forward-only bisimulation)",
        "original_statement": "Forward-only output bisimulation constitutes the three operational roles on the unlabeled 6-node graph.",
        "counterexample_theorem": "GRF.CounterexampleAudit.ce4_forward_only_bisimulation_collapses",
        "corrected_theorem": "GRF.InformationalOrganization.l3_unlabeled_fin6_fixed_point",
        "missing_assumption": "Bidirectional (out AND in) participation equivalence.",
        "philosophical_consequence": "First-order identity is doubly constituted by what an entity affects AND what sustains/feeds into it, rather than output fan-out alone.",
    },
    {
        "id": "CE5",
        "phase_ref": "K4.1 (one-sided retraction)",
        "original_statement": "A left retraction (g (f x) = x) suffices for bidirectional predicate symmetry across representations.",
        "counterexample_theorem": "GRF.CounterexampleAudit.ce5_one_sided_retraction_breaks_dual_symmetry",
        "corrected_theorem": "GRF.CounterexampleAudit.k4_1_full_bi_interpretability_dual_symmetry",
        "missing_assumption": "Both two-sided inverses (f (g y) = y AND g (f x) = x).",
        "philosophical_consequence": "Asymmetric embeddings strictly separate predictive encoding from lossless mutual bi-interpretability.",
    },
    {
        "id": "CE6",
        "phase_ref": "M1 (arbitrary participation identity)",
        "original_statement": "Every participation inside an objectless associative composition constitutes an emergent operational identity.",
        "counterexample_theorem": "GRF.ConstitutivePriority.m1_ce6_non_idempotent_fails_identity_role",
        "corrected_theorem": "GRF.ConstitutivePriority.m1_karoubi_identity_emergence",
        "missing_assumption": "Relational idempotence (e ∘ e = e) and inhabited participation carrier.",
        "philosophical_consequence": "Operational identities are stabilized self-reproducing relational roles (idempotents), not arbitrary transitions.",
    },
    {
        "id": "CE7",
        "phase_ref": "M2 (finite closed endogenous novelty)",
        "original_statement": "Endogenous self-modification of organizing rules over a finite closed carrier can generate unbounded novel organization.",
        "counterexample_theorem": "GRF.OrganizationOfOrganization.m2_ce7_finite_closed_endogenous_must_cycle",
        "corrected_theorem": "GRF.OrganizationOfOrganization.m2_open_carrier_unbounded_novelty",
        "missing_assumption": "Unbounded/open generative carrier or ongoing external coupling beyond any fixed finite N.",
        "philosophical_consequence": "Reflexive rule-transformation strictly beats fixed-rule ceilings locally, yet unbounded novelty requires open/unbounded generative media.",
    },
    {
        "id": "CE8",
        "phase_ref": "M3 (1-step projections vs. sequential compatibility & G reconstruction)",
        "original_statement": "Candidate formal hypothesis: 1-step admissibility and discrimination projections (FitProj, ArticDistinguishes) uniquely determine sequential composition compatibility (OrgCompatible) or reconstruct the full ternary transition relation G.",
        "counterexample_theorem": "GRF.WisdomLogosPolarity.m3_ce8_articulation_not_equivalent_to_organization",
        "corrected_theorem": "GRF.WisdomLogosPolarity.m3_triad_co_instantiated_without_hierarchy",
        "missing_assumption": "Explicit multi-step compositional compatibility (OrgCompatible) and full ternary transition data beyond 1-step admissibility/discrimination.",
        "philosophical_consequence": "Formal predicate separation only: distinguishes provisional 1-step discrimination/continuation predicates from sequential composition compatibility over GenRel without equating intelligence with wisdom/Logos or asserting ontological irreducibility.",
    },
    {
        "id": "CE9",
        "phase_ref": "M4 (isomorphism = ontological uniqueness)",
        "original_statement": "Lossless representational isomorphism / bi-interpretability fixes which ontological interpretation of the substrate is uniquely fundamental.",
        "counterexample_theorem": "GRF.FoundationalInvariance.m4_ce9_representational_equiv_not_ontological_uniqueness",
        "corrected_theorem": "GRF.FoundationalInvariance.m4_full_triad_transport_invariance",
        "missing_assumption": "Extra-formal ontological specification beyond structure-preserving isomorphism.",
        "philosophical_consequence": "Structural invariants survive across arbitrary isomorphic realizations, separating formal invariance from ontological priority claims.",
    },
    {
        "id": "CE10",
        "phase_ref": "N1 (relational differentiation = standalone individual identity)",
        "original_statement": "Relational differentiation between two participants requires at least one automorphism-breaking intrinsic monadic property distinguishing them.",
        "counterexample_theorem": "GRF.ConstitutiveDifferentiation.n1_ce10_weak_discernibility_without_automorphism_individuation",
        "corrected_theorem": "GRF.ConstitutiveDifferentiation.n1_quotient_is_already_separated",
        "missing_assumption": "Asymmetric external labeling / rigid automorphism-free structure beyond symmetric opposition (Quine/Saunders weak discernibility).",
        "philosophical_consequence": "Consequential relational differentiation can be constituted purely by irreflexive opposition without presupposing pre-existing individual labels.",
    },
    {
        "id": "CE11",
        "phase_ref": "N2 (every nonseparable relation is cut-invariant)",
        "original_statement": "Any binary relation that fails product factorization in one coordinate presentation remains nonseparable under arbitrary global bijections of the product space.",
        "counterexample_theorem": "GRF.RelationalNonseparability.n2_ce11_cut_relative_nonseparability_r_diag",
        "corrected_theorem": "GRF.RelationalNonseparability.n2_absolute_nonseparability_r_nand",
        "missing_assumption": "Intrinsic prime-cardinality / cut-invariant obstruction across all global bijections (e.g., 3-of-4 R_nand), rather than cut-relative diagonal correlation.",
        "philosophical_consequence": "Distinguishes representation-relative correlation (which vanishes under global coordinate rotation) from genuine cut-invariant relational nonseparability.",
    },
    {
        "id": "CE12",
        "phase_ref": "N3 (closed compatibility uniquely deduces priority)",
        "original_statement": "Formal compatibility on a closed deterministic system uniquely establishes asymmetric explanatory priority between admissibility-first relation G and organizing law op.",
        "counterexample_theorem": "GRF.ConstitutiveDependence.n3_ce12_fitness_vs_organization_underdetermined_on_closed_system",
        "corrected_theorem": "GRF.ExplanatoryPowerLimits.n4_law_alone_underdetermines_continuation",
        "missing_assumption": "Openness / further-continuation asymmetry beyond closed static compatibility.",
        "philosophical_consequence": "On fixed closed compatible systems, relational admissibility and organizing law are mutually inter-definable; asymmetry emerges only around continuation / selective boundary presuppositions.",
    },
    {
        "id": "CE13",
        "phase_ref": "O2 (unrestricted 1->2 symmetric Bob-extension vs. C-QT)",
        "original_statement": "Demanding unrestricted 1->2 symmetric no-signaling copy extension (P-O2) excludes post-quantum correlations while preserving legitimate complex quantum correlations.",
        "counterexample_theorem": "GRF.PhysicalDiscrimination.o2_ce13_symmetric_bob_extension_forces_chsh_le_two",
        "corrected_theorem": "GRF.PhysicalDiscrimination.o2_quantum_tsirelson_and_pr_exclude_sym_bob_ext",
        "missing_assumption": "Separating shareability/monogamy (which excludes quantum entanglement and PR alike) from projective/quantum compositional closure (RCA-1 + RCA-2/3).",
        "philosophical_consequence": "Excessively strong symmetric copy-extension collapses legitimate quantum correlations back to classical CHSH <= 2 (Terhal-Doherty-Spedalieri / Toner Bell monogamy).",
    },
    {
        "id": "CE14",
        "phase_ref": "O3 (qualitative fitness excludes PR box)",
        "original_statement": "Qualitative relational fitness (coherence + continuation FitProj + differentiation HasArticulation) suffices without quantitative axioms to exclude post-quantum PR correlations.",
        "counterexample_theorem": "GRF.ExplanatoryNecessity.o3_ce14_qualitative_fitness_admits_pr_box",
        "corrected_theorem": "GRF.ExplanatoryNecessity.o3_qualitative_fitness_requires_independent_quantitative_premises",
        "missing_assumption": "Independent quantitative probabilistic frame valuation and convex/inner-product positivity (e.g. Gram/RCA-3 or Information Causality).",
        "philosophical_consequence": "Qualitative relational fitness admits both Tsirelson and PR support relations alike; excluding PR requires independent quantitative postulates.",
    },
    {
        "id": "CE15",
        "phase_ref": "O3 (possibilistic Boolean fitness detects NRH)",
        "original_statement": "Possibilistic / Boolean relational fitness can detect and exclude Ghostworld / Almost-Quantum No-Restriction violations (W < 0).",
        "counterexample_theorem": "GRF.ExplanatoryNecessity.o3_ce15_boolean_fitness_blind_to_nrh_obstruction",
        "corrected_theorem": "GRF.ExplanatoryNecessity.o3_qualitative_fitness_requires_independent_quantitative_premises",
        "missing_assumption": "Non-idempotent additive conservation in R_>=0 beyond idempotent Boolean (||/&&) compatibility.",
        "philosophical_consequence": "Proves Ghostworld and Almost-Quantum NRH obstructions rely fundamentally on probabilistic conservation rather than qualitative logic alone.",
    },
    {
        "id": "CE16",
        "phase_ref": "P1 (weak monotonicity forces quantitative conservation)",
        "original_statement": "A qualitative ordered monoid of relational distinctions satisfying weak right-monotonicity (x <= y -> x + z <= y + z) automatically excludes idempotent collapse and forces unique complements.",
        "counterexample_theorem": "GRF.QuantitativeConstitution.p1_ce16_weak_monotonicity_admits_idempotent_collapse",
        "corrected_theorem": "GRF.QuantitativeConstitution.p1_strict_monotonicity_forces_non_idempotent_accumulation",
        "missing_assumption": "Strict right-monotonicity (x < y -> x + z < y + z) or cancellation (a + x = a + y -> x = y).",
        "philosophical_consequence": "Distinguishability plus weak monotone aggregation admits Boolean saturation; deriving non-idempotent quantitative counting requires strict consequential difference under composition.",
    },
    {
        "id": "CE17",
        "phase_ref": "P1 (strict monotonicity + cancellation force real-valued embedding)",
        "original_statement": "Strict monotonicity and additive cancellation in an ordered monoid suffice without further assumptions to force real-valued quantitative representation.",
        "counterexample_theorem": "GRF.QuantitativeConstitution.p1_ce17_strict_cancellative_admits_non_archimedean",
        "corrected_theorem": "GRF.QuantitativeConstitution.p1_strict_monotonicity_forces_non_idempotent_accumulation",
        "missing_assumption": "Archimedean comparability (Holder-Aczel condition ruling out infinitesimals bounded below another scale).",
        "philosophical_consequence": "Strict additive conservation derives an injective counting scale (N -> alpha) constructively, while embedding into the reals R requires independent Archimedean comparability.",
    },
    {
        "id": "CE18",
        "phase_ref": "P3 (PO3 + PO4 + PO5 + SSD uniquely select irreducible C-QT)",
        "original_statement": "Satisfying compositional NRH (PO3/RCA-1), reversible entangling (PO4/RCA-2), local tomography (PO5/RCA-4), and Strong Self-Duality (RCA-3) uniquely selects irreducible Complex Quantum Theory without a global pure-state or purification postulate.",
        "counterexample_theorem": "GRF.AdversarialReconstruction.p3_ce18_superselected_cqt_beats_po3_po4_po5_and_ssd",
        "corrected_theorem": "GRF.PrincipleConstitution.p2_jordan_local_tomography_iff_complex",
        "missing_assumption": "Sector-irreducibility / connected pure-state transitivity (RCA-5) or global Purification (CDP).",
        "philosophical_consequence": "Block-superselected C-QT_super = M_2(C)_+ (+) M_2(C)_+ satisfies quantitative conservation, NRH, SSD, local tomography, and reversible entangling while failing cross-sector purification.",
    },
    {
        "id": "CE19",
        "phase_ref": "P3 (local tomography + discrete CNOT suffice for NRH and SSD)",
        "original_statement": "Local tomography combined with a discrete reversible entangling gate preserving epistemic states guarantees No-Restriction closure and Strong Self-Duality.",
        "counterexample_theorem": "GRF.AdversarialReconstruction.p3_ce19_restricted_effect_octahedron_breaks_nrh_and_ssd",
        "corrected_theorem": "GRF.PrincipleConstitution.p2_jordan_local_tomography_iff_complex",
        "missing_assumption": "Operational No-Restriction Hypothesis (NRH: E = C_st*) and continuous connected symmetric cones.",
        "philosophical_consequence": "Spekkens' restricted-effect octahedron model is locally tomographic with reversible CNOT entangling, yet violates NRH via dual cube corners and fails SSD (6 != 8 rays).",
    },
    {
        "id": "CE20",
        "phase_ref": "Q2 (closed second-order meta-dynamics vs larger predetermined state space)",
        "original_statement": "Any second-order rule-reconditioning dynamics automatically transcends representation as first-order transitions over a larger predetermined carrier.",
        "counterexample_theorem": "GRF.SecondOrderConstitution.q2_ce20_closed_second_order_flattens_to_first_order",
        "corrected_theorem": "GRF.SecondOrderConstitution.q2_second_order_non_markovian_on_base_carrier",
        "missing_assumption": "Open variable-carrier generation (beyond finite fixed W x Phi) or projection to base carrier W alone.",
        "philosophical_consequence": "Closed predetermined second-order systems flatten losslessly onto W x Phi, yet yield genuine non-Markovianity relative to base W and escape fixed conservation when open.",
    },
    {
        "id": "CE21",
        "phase_ref": "Q2/Q3 (open generative GRF World implies static conservation)",
        "original_statement": "Indefinite viability and continuation in GRF World automatically preserve a fixed conserved quantity across participations.",
        "counterexample_theorem": "GRF.SecondOrderConstitution.q2_ce21_open_reconditioning_breaks_static_conservation",
        "corrected_theorem": "GRF.QuantitativeConstitution.p1_strict_monotonicity_forces_non_idempotent_accumulation",
        "missing_assumption": "Explicit fixed-total closure or additive balance normalization over bounded alternatives.",
        "philosophical_consequence": "Open carrier-generating worlds sustain indefinite viability while violating every fixed static total; conservation laws are additional structural conditions.",
    },
    {
        "id": "CE22",
        "phase_ref": "Q4 (relational fitness vs persistence, maximal growth, or information gain)",
        "original_statement": "Relational fitness reduces without loss to indefinite persistence, maximal relational connectivity, or immediate consequential differentiation.",
        "counterexample_theorem": "GRF.GRFWorldDynamics.q4_ce22_persistence_and_max_growth_fail_relational_fitness",
        "corrected_theorem": "GRF.GRFWorldCore.q1_reconditioning_enlarges_restricts_and_sustains",
        "missing_assumption": "Joint satisfaction of viability kernel persistence, differentiated non-triviality (role multiplicity >= 2), and coherent further continuation.",
        "philosophical_consequence": "Separates generative relational fitness strictly from dead loops (W_dead), collapsed cliques (W_clique), and self-undermining greedy extraction (W_parasite).",
    },
    {
        "id": "CE23",
        "phase_ref": "Q5 (GRF World vs static fixed-effect no-signaling GPTs)",
        "original_statement": "Active reconditioning systems in GRF World always satisfy fixed-effect no-signaling commutativity and the static Tsirelson CHSH bound.",
        "counterexample_theorem": "GRF.GRFWorldDynamics.q5_ce23_grf_world_separates_from_static_gpt_and_non_commutes",
        "corrected_theorem": "GRF.PrincipleConstitution.p2_jordan_local_tomography_iff_complex",
        "missing_assumption": "Commuting static measurement contexts, no-signaling parameter invariance, and complex quantum GPT postulates.",
        "philosophical_consequence": "GRF World natively exhibits non-commuting causal order asymmetry, admissibility reconditioning, many-to-one irreversibility, and deterministic CHSH = 4 outside static GPTs.",
    },
    {
        "id": "CE24",
        "phase_ref": "R1 (individual viability implies coupled composition viability)",
        "original_statement": "Individually viable configurations automatically compose into a viable coupled system whenever product components are viable.",
        "counterexample_theorem": "GRF.CompositionalViability.r1_ce24_individually_viable_fails_coupled_composition",
        "corrected_theorem": "GRF.CompositionalViability.r1_coupled_viability_iff_shared_witness",
        "missing_assumption": "Compatibility of shared interface witnesses (existing joint participation satisfying C p1 p2 inside R) or uncoupled parallel product.",
        "philosophical_consequence": "Compositional viability requires reciprocal fit across the interface, not merely isolated individual survivability.",
    },
    {
        "id": "CE25",
        "phase_ref": "R1 (weak viability suffices for robust invariance under interventions)",
        "original_statement": "Existence of a viable continuation path implies robustness under arbitrary external interventions or invariance of the viable domain.",
        "counterexample_theorem": "GRF.CompositionalViability.r1_ce25_weak_viability_fails_independent_intervention",
        "corrected_theorem": "GRF.CompositionalViability.r1_robust_viability_strict_hierarchy",
        "missing_assumption": "Universal quantifier over disturbances (DiscrimViable) and closure across all admissible participations (RobustInv).",
        "philosophical_consequence": "Distinguishes opportunistic survival (WeakViable) from Aubin-Cardaliaguet discriminating adaptation and unconditional robust invariance.",
    },
    {
        "id": "CE26",
        "phase_ref": "R3/S1 (intermediate correlated noisy-PR threshold is closed under wirings)",
        "original_statement": "An intermediate non-signaling cutoff (e.g. CHSH <= 2*sqrt(2)) on the correlated noisy-PR family P_eps = eps * PR + (1-eps) * L_corr is closed under local wirings.",
        "counterexample_theorem": "GRF.DistillationAndSymmetry.s1_bs09_symmetric_distillation_exact",
        "corrected_theorem": "GRF.EmergentCorrelationBounds.r3_inner_product_forbids_positive_correlated_facet",
        "missing_assumption": "Euclidean inner-product / Tsirelson Hilbert geometry preventing nonzero weight on the correlated PR facet. (Phase S1 note: published BS09 symmetric P_C obeys eps' = eps*(3-eps)/2, whereas eps*(2-eps) in CE26 arises on biased P_{11} with flipped wiring, see s1_biased_p11_flipped_wiring_realizes_two_minus_eps.)",
        "philosophical_consequence": "Wiring distillation drives any nonzero correlated PR weight above Tsirelson's bound toward 4 unless blocked by inner-product positivity.",
    },
    {
        "id": "CE27",
        "phase_ref": "R2 (1-step RoleQuot ObsEquiv preserves viability kernels)",
        "original_statement": "Two configurations sharing identical 1-step operational admissibility (ObsEquiv in RoleQuot) necessarily share identical long-run viability.",
        "counterexample_theorem": "GRF.OperationalQuotientSensitivity.r2_ce27_coarse_quotient_breaks_viability_invariance",
        "corrected_theorem": "GRF.OperationalQuotientSensitivity.r2_bisimulation_preserves_viability_kernel",
        "missing_assumption": "Full relational bisimulation preserving admissible transitions step-by-step rather than 1-step admissibility alone.",
        "philosophical_consequence": "Immediate admissibility equivalence collapses future-bearing loops with dead-end traps unless upgraded to dynamical bisimulation.",
    },
    {
        "id": "CE28",
        "phase_ref": "S3 (arbitrary lexicographic probe is representation-independent)",
        "original_statement": "A deterministic probe picking the lexicographically first eligible vertex pair yields isomorphism-equivariant outcomes across relabeled configurations.",
        "counterexample_theorem": "GRF.DistillationAndSymmetry.s3_ce28_lex_probe_breaks_relabeling_invariance",
        "corrected_theorem": "GRF.DistillationAndSymmetry.s3_symmetry_obstruction_no_equivariant_choice",
        "missing_assumption": "Simultaneous closure (AllClose) or symmetry-preserving distribution (SymProbe); arbitrary order breaks symmetry unless replaced by intrinsic equivariant operations.",
        "philosophical_consequence": "Arbitrary vertex numbering creates false operational differences (0 vs 1 on 0<->2 swap); true relational physics must be representation-invariant.",
    },
    {
        "id": "CE29",
        "phase_ref": "S4 (multi-role viable region preserves differentiation)",
        "original_statement": "Having >= 2 distinct ObsEquiv roles inside a ViableKernel guarantees that differentiation is preserved along continuing participations.",
        "counterexample_theorem": "GRF.StructuralViabilityTheory.s4_ce29_multi_role_viable_region_need_not_preserve_differentiation",
        "corrected_theorem": "GRF.StructuralViabilityTheory.s4_full_bisim_preserves_guar_viable_and_coupled_congruence",
        "missing_assumption": "Sustained local differentiation across every state in S (SustainedDiffViable), not merely initial role multiplicity inside S.",
        "philosophical_consequence": "Distinguishes transient multi-role regions that collapse into homogenous viable loops from genuinely sustained differentiated viability.",
    },
    {
        "id": "CE30",
        "phase_ref": "S6 (bidirectional cross-scale constitution reduces to one-way aggregation)",
        "original_statement": "Macro-level configurations merely summarize micro-level admissibility passively without reciprocally reconditioning which micro transitions are possible.",
        "counterexample_theorem": "GRF.EmergentGenerativeCapacity.s6_cross_scale_constitution_vs_one_way_aggregation",
        "corrected_theorem": "GRF.StructuralViabilityTheory.s4_full_bisim_preserves_guar_viable_and_coupled_congruence",
        "missing_assumption": "Additive one-way state projection without downward contextual reconditioning.",
        "philosophical_consequence": "Separates genuinely reciprocal cross-scale constitution from passive bottom-up aggregation.",
    },
    {
        "id": "CE31",
        "phase_ref": "U1 (dissipative compositional catalysis vs. cross-inhibition poisoning)",
        "original_statement": "Under support-gated enabling, organizational viability composes additively from individual pool viability (preserving viable components and failing on non-viable ones).",
        "counterexample_theorem": "GRF.DissipativeCatalysis.u1_ce31_compositional_catalysis_vs_poisoning_duality",
        "corrected_theorem": "GRF.DissipativeCatalysis.u1_closed_org_iff_dissipative_viable_singleton",
        "missing_assumption": "Cross-pool catalytic closure and absence of reciprocal inhibitory conflicts.",
        "philosophical_consequence": "In dissipative systems, composition is doubly non-additive: dead pools co-catalyze to life while individually viable pools poison each other under incompatible interfaces.",
    },
    {
        "id": "CE32",
        "phase_ref": "U2 (static ViableKernel captures all continuing generative renewal)",
        "original_statement": "Indefinite differentiated persistence requires a revisited state or bounded invariant subset ViableKernel.",
        "counterexample_theorem": "GRF.TransformativeRenewal.u2_ce32_static_viability_misses_turnover_renewal",
        "corrected_theorem": "GRF.TransformativeRenewal.u2_four_way_renewal_separation",
        "missing_assumption": "Role-level FullBisim equivalence across strict concrete turnover rather than static state-set invariance.",
        "philosophical_consequence": "Separates transformative generative renewal (every local realization turns over and dissolves while relational roles persist and expand) from static stagnation.",
    },
    {
        "id": "CE33",
        "phase_ref": "U3 (local 1-step survival detects asymmetric parasitic extraction)",
        "original_statement": "Local survival admissibility suffices without checking reciprocal dependency closure to distinguish mutualistic cooperation from one-way extraction.",
        "counterexample_theorem": "GRF.EndogenousBoundaries.u3_ce33_local_viability_blind_to_asymmetric_extraction",
        "corrected_theorem": "GRF.EndogenousBoundaries.u3_endogenous_closure_detects_self_undermining_parasite",
        "missing_assumption": "Reciprocal inclusion in endogenous dependency closure (InDepClosure) rather than incoming-only local safety.",
        "philosophical_consequence": "Resolves part of the Boundary Selection Problem structurally: asymmetric extraction fails mutual enabling closure without stipulating an arbitrary outer scope S2.",
    },
    {
        "id": "CE34",
        "phase_ref": "U3 (endogenous structural closure absorbs all evaluative harm)",
        "original_statement": "Endogenous enabling dependency closure alone detects every downstream harm caused by a self-maintaining actor.",
        "counterexample_theorem": "GRF.EndogenousBoundaries.u3_ce34_insulated_external_harm_proves_irreducible_evaluative_horizon",
        "corrected_theorem": "GRF.EndogenousBoundaries.u3_endogenous_closure_detects_self_undermining_parasite",
        "missing_assumption": "Coupled dependency path connecting the harmed party into the actor's enabling loop.",
        "philosophical_consequence": "Establishes the permanent formal boundary between structural self-undermining (catchable endogenously) and harm to insulated external bystanders (requiring situated evaluative discernment).",
    },
    {
        "id": "CE35",
        "phase_ref": "T2 (state-transition diamond captures true concurrency vs. conflict)",
        "original_statement": "Sequential state-transition interleaving (GRFSpace W P W) captures all operational distinctions between concurrent event co-occurrence and mutual exclusion.",
        "counterexample_theorem": "GRF.CompetingEpistemologies.t2_ce35_sequential_state_world_flattens_true_concurrency",
        "corrected_theorem": "GRF.CompetingEpistemologies.t2_world_comparison_non_collapse_theorem",
        "missing_assumption": "Explicit concurrency / independence or mutual-exclusion relation over occurrences (EventWorld), rather than sequential trace interleaving.",
        "philosophical_consequence": "Noun-verb state-transition formalisms flatten independent co-occurrence and racing conflict onto identical interleaving diamonds.",
    },
    {
        "id": "CE36",
        "phase_ref": "T2 (binary exclusion-first worlds capture co-catalytic synergy)",
        "original_statement": "Any survivability predicate over active role selections can be represented by a binary ExclusionWorld (pairwise forbidden co-articulations).",
        "counterexample_theorem": "GRF.CompetingEpistemologies.t2_ce36_exclusion_world_blind_to_path_turnover",
        "corrected_theorem": "GRF.GrammarAndReification.t3_re_description_vs_genuine_expansion_criterion",
        "missing_assumption": "Non-hereditary enabling prerequisites (synergySys) rather than downward-closed binary exclusion alone.",
        "philosophical_consequence": "Exclusion-first worlds enforce universal heredity (subsets survive automatically) and cannot express non-hereditary co-catalytic emergence.",
    },
    {
        "id": "CE37",
        "phase_ref": "T4 (pairwise relational signature suffices for multi-way bounds)",
        "original_statement": "Pairwise (2-place / subject-object) admissibility predicates suffice without auxiliary nodes to capture multi-way compatibility or exclusion.",
        "counterexample_theorem": "GRF.GrammarAndReification.t4_ce37_svo_signature_forces_auxiliary_reification",
        "corrected_theorem": "GRF.GrammarAndReification.t3_re_description_vs_genuine_expansion_criterion",
        "missing_assumption": "Higher-arity predicates, non-pairwise hyperedges, or reified auxiliary carrier nodes.",
        "philosophical_consequence": "Proves mathematically how binary relational grammar restricts what can be stated directly and pressures models into inventing auxiliary reified objects.",
    },
    {
        "id": "CE38",
        "phase_ref": "T5 (epistemologically assumption-free formalization in typed Lean 4)",
        "original_statement": "Switching primitives (from states to occurrences, exclusions, or processes) removes all inherited carrier, equality, and scarcity presuppositions.",
        "counterexample_theorem": "GRF.SecondOrderSelfAudit.t5_ce38_no_assumption_free_formal_world",
        "corrected_theorem": "GRF.SecondOrderSelfAudit.t5_verification_vs_comparative_epistemology_boundary",
        "missing_assumption": "Explicit audit of residual carrier inhabitation (Nonempty X), equality (=), and scarcity/contrast premises across Worlds A-E.",
        "philosophical_consequence": "Second-order self-audit confirms that formal mathematics never achieves zero presuppositions; honest inquiry maps and compares what each premise enables and obscures.",
    },
    {
        "id": "CE39",
        "phase_ref": "T6 (global vertex IDs & node-unary properties suffice over obviative/interval structures)",
        "original_statement": "Fixed numeric vertex indexing and unary vertex attributes preserve relational equivalence and capture situational structural propensity without loss.",
        "counterexample_theorem": "GRF.CrossCulturalEpistemologies.t6_ce39_obviative_invariance_and_interval_propensity",
        "corrected_theorem": "GRF.CrossCulturalEpistemologies.t6_instrumental_primitives_vs_ontological_commitment",
        "missing_assumption": "Deictic proximate-obviative focus indexing and constitutive interval propensity beyond fixed node labels and unary traits.",
        "philosophical_consequence": "Non-English relational grammars (proximate/obviative discourse focus; interval propensity ma/shi) resolve label artifacts and capture structural configurations invisible to node-unary models, while cleanly separating instrumental formal primitives from substance commitments.",
    },
    {
        "id": "CE40",
        "phase_ref": "T7 (locally invertible focus shifts induce global standalone node assignments)",
        "original_statement": "When every relational transition preserves or invertibly transforms stances locally, the system admits a global standalone assignment g assigning each node an intrinsic invariant state.",
        "counterexample_theorem": "GRF.CrossCulturalEpistemologies.t7_ce40_deictic_focus_holonomy_obstruction",
        "corrected_theorem": "GRF.CrossCulturalEpistemologies.t6_instrumental_primitives_vs_ontological_commitment",
        "missing_assumption": "Zero holonomy / trivial cohomological twist around closed focus-shift cycles (analogous to Mobius / sheaf non-gluing).",
        "philosophical_consequence": "Interrupting fixed standalone-node ontology uncovers genuine mathematical holonomy (0/8 global sections on mobiusFocus despite 3/3 local involutions), bridging deictic perspective-shifting with contextuality obstructions.",
    },
    {
        "id": "CE41",
        "phase_ref": "T8 (static standalone noun factorization & voice-order commutativity)",
        "original_statement": "Mutual relational articulation factorizes into independent standalone unary noun viabilities, and generative voice modulations (reflexive, reciprocal, causative) commute or flatten onto voice-blind state transitions.",
        "counterexample_theorem": "GRF.RootModulationAlgebra.t8_ce41_voice_modulation_non_factorizable_and_non_commutative",
        "corrected_theorem": "GRF.RootModulationAlgebra.t8_voice_modulation_bijection_invariance_and_idempotence",
        "missing_assumption": "Explicit non-factorizable relational voice operators (ModVoiceProp) tracking order-sensitive composition of mediated enabling (causative) with reflexive and reciprocal articulation.",
        "philosophical_consequence": "Formalizes root-and-template process modulation purely algebraically: self-coherence (reflexive) and indirect reciprocity (reciprocal) can emerge strictly through mediated causative alterity where standalone self-identity and direct reciprocity are both empty.",
    },
    {
        "id": "CE42",
        "phase_ref": "V1 (statistical rarity vs. explanatory relational fitness)",
        "original_statement": "Increasing structural selectivity or statistical rarity in viability kernels automatically yields higher relational fitness and greater explanatory power.",
        "counterexample_theorem": "GRF.StructuralSelectivity.v1_ce42_rarity_is_not_explanatory_fitness",
        "corrected_theorem": "GRF.StructuralSelectivity.v1_emergent_scarcity_and_four_tier_separation",
        "missing_assumption": "Consequential differentiation and mutual reconditioning capacity across Possible -> Coherent -> Differentiated -> GenerativelyFit tiers, rather than mere exclusion rarity.",
        "philosophical_consequence": "Statistical rarity can arise from degenerate singleton traps (RareTrap w0) with zero differentiation or becoming; relational scarcity can emerge from mutual incompatibility without stipulating exogenous decay.",
    },
    {
        "id": "CE43",
        "phase_ref": "V2 (change alone & rigid higher-order preservation suffice for becoming)",
        "original_statement": "Continuous concrete change guarantees transformative becoming, and preserving a higher-order invariant regime always advances relational fitness.",
        "counterexample_theorem": "GRF.AtemporalRenewal.v2_ce43_change_alone_and_rigid_macro_fail_becoming",
        "corrected_theorem": "GRF.AtemporalRenewal.v2_productive_dissonance_vs_destructive_incompatibility",
        "missing_assumption": "Irreversible horizon expansion and openness to productive local dissolution rather than repetitive state churn (churnRel) or rigid macro-locking (RigidMacroRel).",
        "philosophical_consequence": "Distinguishes blind change-as-churn and oppressive macro-stagnation from clock-free transformative renewal and productive dissonance.",
    },
    {
        "id": "CE44",
        "phase_ref": "V3 (intrinsic participant classification: catalyst vs. parasite)",
        "original_statement": "Participants possess intrinsic context-independent properties partitioning them cleanly into inherently catalytic/beneficial or inherently parasitic/destructive kinds.",
        "counterexample_theorem": "GRF.CompositionalCatalysisTheory.v3_ce44_contextual_ambivalence_refutes_intrinsic_labels",
        "corrected_theorem": "GRF.CompositionalCatalysisTheory.v3_endogenous_vs_exogenous_food_collapse",
        "missing_assumption": "Contextual relational evaluation relative to partner pools and compositional consequences rather than context-free participant predicates.",
        "philosophical_consequence": "The exact same participant rescues {a} via co-catalysis while poisoning {b}; fittingness is contextual and consequential, never an intrinsic noun label.",
    },
    {
        "id": "CE45",
        "phase_ref": "V3 (scalar fitness ranking & maximal activity)",
        "original_statement": "Generative relational capacity reduces to a universal total scalar score or maximal outward transition breadth/activity.",
        "counterexample_theorem": "GRF.CompositionalCatalysisTheory.v3_ce45_non_scalar_generative_capacity_and_activity_separation",
        "corrected_theorem": "GRF.CompositionalCatalysisTheory.v3_endogenous_vs_exogenous_food_collapse",
        "missing_assumption": "Partial-order structural comparability distinguishing non-comparable cycles (Cycle2Rel vs Cycle3Rel) and coherence-preserving sparsity over self-terminating hyperactivity.",
        "philosophical_consequence": "Separates generative relational capacity from scalar complexity scores, growth, and blind activity.",
    },
    {
        "id": "CE46",
        "phase_ref": "V4 (naive MayEnable dependency closure & fixed boundaries)",
        "original_statement": "Possible-enabling reachability accurately identifies necessary system boundaries and remains invariant across ongoing participation.",
        "counterexample_theorem": "GRF.RelationalDiscernment.v4_ce46_naive_closure_over_inclusion_and_dynamic_boundary_shift",
        "corrected_theorem": "GRF.RelationalDiscernment.v4_joint_identity_boundary_dependency_coconstitution",
        "missing_assumption": "Distinction between disjunctive redundant supports (MayEnable vs MustEnable / minimal hitting sets) and participatory reconditioning of boundary structure.",
        "philosophical_consequence": "Distinguishes interchangeable from indispensable dependencies and shows identity, boundary, and dependency co-constitute dynamically.",
    },
    {
        "id": "CE47",
        "phase_ref": "V5 (qualitative enabling equivalence implies full mechanistic equivalence)",
        "original_statement": "Matching qualitative support/inhibition vocabularies across chemical/Petri networks and multi-agent policy environments establishes full dynamical equivalence.",
        "counterexample_theorem": "GRF.CrossDomainInvariance.v5_ce47_stoichiometric_rivalry_and_rule_agency_break_isomorphism",
        "corrected_theorem": "GRF.CrossDomainInvariance.v5_shared_enabling_invariant_across_domains",
        "missing_assumption": "Domain-specific resource rivalry (stoichiometric consumption vs non-rival broadcast) and rule-reconditioning agency (empty Petri siphon vs policy switch).",
        "philosophical_consequence": "Establishes honest cross-domain methodology: shares qualitative enabling invariants where warranted while proving concrete mechanistic divergences where token conservation or adaptive agency intervenes.",
    },
    {
        "id": "CE48",
        "phase_ref": "W2 (momentary information constitutively requires full wisdom)",
        "original_statement": "Every consequential informational differentiation presupposes full threefold relational fitness (coherence, consequentiality, AND further becoming).",
        "counterexample_theorem": "GRF.WisdomAndInformation.w2_ce48_terminal_information_refutes_full_wisdom_constitutive_priority",
        "corrected_theorem": "GRF.WisdomAndInformation.w2_sustained_information_requires_generative_wisdom",
        "missing_assumption": "Indefinitely sustained informational trajectories (SustainedInfo) rather than momentary or terminal 1-shot transitions.",
        "philosophical_consequence": "Distinguishes momentary/terminal information (possible without further becoming) from sustained informational generation (which constitutively requires full threefold generative wisdom).",
    },
    {
        "id": "CE49",
        "phase_ref": "W2 (one-way reduction between selective compatibility and binary information)",
        "original_statement": "Bare relational coherence already yields information, OR binary informational contrast strictly derives selective compatibility one-way without mutual constitution.",
        "counterexample_theorem": "GRF.WisdomAndInformation.w2_ce49_selective_contrast_and_information_mutually_constitutive",
        "corrected_theorem": "GRF.WisdomAndInformation.w2_sustained_information_requires_generative_wisdom",
        "missing_assumption": "Separation between bare coherence (strictly weaker than information) and non-trivial selective compatibility (mutually constitutive iff with binary contrast).",
        "philosophical_consequence": "Prevents trivial renaming of bare coherence as wisdom while establishing exact mutual constitution between minimal selective contrast and binary differentiation.",
    },
    {
        "id": "CE50",
        "phase_ref": "W3 (bare intelligence constitutively entails full wisdom)",
        "original_statement": "Every genuine manifestation of intelligence (organization of information) constitutively satisfies full generative relational fitness including further becoming.",
        "counterexample_theorem": "GRF.WisdomAndIntelligence.w3_ce50_intelligence_does_not_constitutively_require_full_wisdom",
        "corrected_theorem": "GRF.WisdomAndIntelligence.w3_evaluative_vs_constitutive_priority_separation",
        "missing_assumption": "Distinction between minimal organizing compatibility (constitutively required by all InfoOrg) and full wisdom (evaluatively separating destructive from transformative intelligences, constitutively required by enduring InfoOrg).",
        "philosophical_consequence": "Preserves the thresholdless invariant definition of intelligence across pathological/stagnant/destructive cases while pinpointing exact evaluative vs constitutive roles of wisdom.",
    },
    {
        "id": "CE51",
        "phase_ref": "W4 (lossy projection vs. complete modal-information bi-interpretability)",
        "original_statement": "Underdetermination by restricted 1-step observational information establishes one-way ontological priority of GRFSpace over complete modal-information structures.",
        "counterexample_theorem": "GRF.ExplanatoryAsymmetry.w4_ce51_complete_modal_info_recovers_fitness_while_restricted_obs_fails",
        "corrected_theorem": "GRF.ExplanatoryAsymmetry.w4_six_competing_foundations_matrix",
        "missing_assumption": "Explicit distinction between lossy restricted observations (loopGRF vs deadGRF) and lossless CompleteModalInfo.",
        "philosophical_consequence": "Prevents mistaking projection loss for ontological priority while honestly acknowledging formal bi-interpretability at the level of complete counterfactual modal descriptions.",
    },
    {
        "id": "CE52",
        "phase_ref": "W8 (substrate independence implies contextual independence)",
        "original_statement": "If wisdom is substrate-independent across non-isomorphic realizations, then relational fittingness of an element must also be context-independent across partner environments.",
        "counterexample_theorem": "GRF.SubstrateIndependentWisdom.w8_ce52_substrate_independence_does_not_imply_contextual_independence",
        "corrected_theorem": "GRF.SubstrateIndependentWisdom.w8_independent_substrate_realizations_of_wisdom",
        "missing_assumption": "Explicit separation between substrate invariance (preserving IsSIW across Cycle3Rel, ChemExch, TreeStep) and within-substrate contextual relativity (AmbivSys).",
        "philosophical_consequence": "Establishes substrate-independent wisdom as a genuinely universal cross-realization relational principle whose concrete manifestations remain contextually constituted.",
    },
    {
        "id": "CE53",
        "phase_ref": "W+1 (weak IsSIW loop+dot loophole)",
        "original_statement": "Weak IsSIW excludes stagnant self-loop + isolated bystander systems without requiring differentiation inside the continuing viable core.",
        "counterexample_theorem": "GRF.FormalHardening.wplus_ce53_weak_siw_admits_stagnant_loop_refuted_by_strong_siw",
        "corrected_theorem": "GRF.FormalHardening.wplus_ce53_weak_siw_admits_stagnant_loop_refuted_by_strong_siw",
        "missing_assumption": "Core-internal differentiation and non-trivial transitions inside the continuing invariant core (IsSIW_Strong).",
        "philosophical_consequence": "Closes the stagnant LoopDot loophole while re-establishing non-isomorphic realizations (Cycle3Rel, ChemExch, TreeStep) and universal bijection invariance under the hardened criterion.",
    },
    {
        "id": "CE54",
        "phase_ref": "W+2 (depth-existential SustainedInfo vs continuing trajectory)",
        "original_statement": "Differentiation reachable at every finite depth n unconditionally yields an infinite continuing trajectory or ViableKernel.",
        "counterexample_theorem": "GRF.FormalHardening.wplus_ce54_depth_existential_allows_dying_branches_vs_trajectory",
        "corrected_theorem": "GRF.FormalHardening.wplus_ce54_depth_existential_allows_dying_branches_vs_trajectory",
        "missing_assumption": "Existence of a single unending history (TrajectorySustainedInfo) rather than unboundedly long terminating branches (dyingGRF).",
        "philosophical_consequence": "Distinguishes arbitrary finite-depth branching from genuine infinite continuation, proving TrajectorySustainedInfo constructs an active differentiated ViableKernel.",
    },
    {
        "id": "CE55",
        "phase_ref": "W+3 (uncoupled InfoOrg & boundary compounding)",
        "original_statement": "Any InfoOrg with differentiated probes and a defined operation makes operative use of probe distinctions (and compounds without domain compatibility).",
        "counterexample_theorem": "GRF.FormalHardening.wplus_ce55_uncoupled_infoorg_vs_coupled_infoorg_and_boundary_compounding",
        "corrected_theorem": "GRF.FormalHardening.wplus_ce55_uncoupled_infoorg_vs_coupled_infoorg_and_boundary_compounding",
        "missing_assumption": "Output-to-probe coupling (IsCoupledInfoOrg) plus Phase L2 boundary compatibility (C1) for compounding.",
        "philosophical_consequence": "Tightens intelligence analysis to coupled organization while showing coupled intelligence can still be destructive (coupledDestIntel) and needs (C1) relational fitting to compound.",
    },
    {
        "id": "CE56",
        "phase_ref": "W+4 (fixed-rule infinite trees vs condition-expanding renewal)",
        "original_statement": "Acyclic infinite tree branching expands operational role classes rather than unrolling bounded roles under a fixed rule.",
        "counterexample_theorem": "GRF.FormalHardening.wplus_ce56_fixed_rule_tree_bounded_roles_vs_rule_emergent_renewal",
        "corrected_theorem": "GRF.FormalHardening.wplus_hardened_synthesis_bridge",
        "missing_assumption": "Unbounded expansion of newly admissible participations across stages (ruleEmergGRF: j < k -> not Admissible j k).",
        "philosophical_consequence": "Distinguishes fixed-rule syntactic branching (3 TreeSameRole classes forever) from clock-free transformative renewal that genuinely expands the conditions of possibility.",
    },
    {
        "id": "CE57",
        "phase_ref": "X4 (equal marginal entropy suffices for musical organization)",
        "original_statement": "Equal marginal frequency distributions / Shannon entropy determine whether a musical transition system is structurally organized or generative.",
        "counterexample_theorem": "GRF.MusicalInformationAndNoise.x4_ce57_equal_entropy_underdetermines_musical_organization",
        "corrected_theorem": "GRF.MusicalInformationAndNoise.x3_contextual_pitch_role_constitution",
        "missing_assumption": "Relational structural compatibility differentiating transitions beyond uniform marginal frequency counts.",
        "philosophical_consequence": "Separates undifferentiated uniform noise (equal marginal counts, zero differentiation) from structured Lewin cadence having identical marginal entropy.",
    },
    {
        "id": "CE58",
        "phase_ref": "X4 (fixed pattern reproduction suffices for generative invariance)",
        "original_statement": "Exact verbatim reproduction of an organized musical sequence equals possessing its generative relational principles.",
        "counterexample_theorem": "GRF.MusicalInformationAndNoise.x4_ce58_fixed_reproduction_fails_generative_transposition",
        "corrected_theorem": "GRF.MusicTransformationalTheory.x2_lewin_theorem_2_3_2_identity_and_inverse",
        "missing_assumption": "Transposition-covariant GIS relational law preserving intervals across arbitrary shifts k.",
        "philosophical_consequence": "Memorized surface reproduction fails transposition covariance, whereas GIS interval laws sustain structural invariance across keys.",
    },
    {
        "id": "CE59",
        "phase_ref": "X5 (musical compounding reduces to harmonic class value matching)",
        "original_statement": "Harmonic progression compounding lifts cleanly to equivalence classes whenever output harmonic classes agree on defined transitions.",
        "counterexample_theorem": "GRF.MusicalCompoundingAndIsomorphism.x5_ce59_musical_compounding_requires_boundary_compatibility",
        "corrected_theorem": "GRF.InformationalOrganization.l2_strong_partial_congruence_quot",
        "missing_assumption": "Voice-leading domain compatibility (C1) across equivalent chord realizations.",
        "philosophical_consequence": "Musical syntax compounding inherits the same (C1) boundary-of-applicability requirement proved for general informational organization.",
    },
    {
        "id": "CE60",
        "phase_ref": "X6 (unconstrained GIS is automatically selectively wise)",
        "original_statement": "Every non-trivial Generalized Interval System automatically supplies selective relational fitness without external boundary constraints.",
        "counterexample_theorem": "GRF.MusicalCompoundingAndIsomorphism.x6_ce60_gis_embeds_in_grf_but_symmetry_causes_permissive_triviality",
        "corrected_theorem": "GRF.MusicalCompoundingAndIsomorphism.x6_ce60_gis_embeds_in_grf_but_symmetry_causes_permissive_triviality",
        "missing_assumption": "Cadential / harmonic selectivity restrictions breaking unrestricted group invertibility.",
        "philosophical_consequence": "Shows group-theoretic reversibility makes unrestricted GIS spaces universally viable yet permissively blind without cadential boundaries.",
    },
    {
        "id": "CE61",
        "phase_ref": "X8 (local consonance guarantees global harmonic closure)",
        "original_statement": "Locally consonant fifths and major thirds close simultaneously into a globally flat 5-limit tuning system without dissonance.",
        "counterexample_theorem": "GRF.HarmonicSelectivityAndObstruction.x8_ce61_comma_loop_holonomy_and_generative_dissonance",
        "corrected_theorem": "GRF.HarmonicProportionsAndClosure.x2_pythagorean_and_syntonic_comma_obstructions",
        "missing_assumption": "Temperament, bounded octave reduction, or structural resolution of the 81 != 80 comma holonomy defect.",
        "philosophical_consequence": "Establishes a quantitative harmonic parallel to CE40 focus holonomy and shows generative dissonance breaks stagnant equilibrium loops.",
    },
    {
        "id": "CE62",
        "phase_ref": "X9 (total permissiveness preserves selective relational differentiation)",
        "original_statement": "Unbounded expansion of admissible transitions / tonal possibilities preserves or enhances selective relational differentiation.",
        "counterexample_theorem": "GRF.HarmonicSelectivityAndObstruction.x9_ce62_permissiveness_selectivity_collapse_unification",
        "corrected_theorem": "GRF.HarmonicSelectivityAndObstruction.x9_ce62_permissiveness_selectivity_collapse_unification",
        "missing_assumption": "Boundary selectivity (not every pair permitted) preventing collapse of Differentiates and IsSIW_Strong.",
        "philosophical_consequence": "Unifies McClain's 5-limit comma crowding, GRF Phases U-V permissive saturation, and uniform noise under one exact selectivity collapse theorem.",
    },
    {
        "id": "CE63",
        "phase_ref": "Y1 (universality of CE37 binary impossibility)",
        "original_statement": "CE37 proves that no binary representation of any kind can faithfully capture Borromean or synergistic 3-way constraints.",
        "counterexample_theorem": "GRF.CollectiveRepresentabilityAudit.y1_ce63_ce37_is_signature_specific_not_universal_binary_impossibility",
        "corrected_theorem": "GRF.CollectiveRepresentabilityAudit.y1_ce63_ce37_is_signature_specific_not_universal_binary_impossibility",
        "missing_assumption": "Restriction to PairwiseAdmits R on the base carrier alone; bipartite vertex-hyperedge incidence Inc encodes 3-way co-incidence by relocating it onto an auxiliary hyperedge witness.",
        "philosophical_consequence": "Prevents overclaiming CE37 while proving that binary bipartite encodings relocate rather than eliminate irreducible multi-way incidence.",
    },
    {
        "id": "CE64",
        "phase_ref": "Y2 (pairwise determinism entails single-body factorization)",
        "original_statement": "Whenever pairwise Newtonian laws deterministically fix the full 3-body trajectory from full state, the dynamics decompose into independent subsystem laws or closed-form integrability.",
        "counterexample_theorem": "GRF.CollectiveRepresentabilityAudit.y2_ce64_pairwise_determinism_vs_non_factorizable_collective",
        "corrected_theorem": "GRF.ThreeBodyAndChoreography.y2_newtonian_three_body_conservation_and_determinism",
        "missing_assumption": "Independence / separability of coupling across bodies; well-posed full-state determinism holds even when single-body factorization fails.",
        "philosophical_consequence": "Distinguishes deterministic trajectory evolution from subsystem factorizability and integrability.",
    },
    {
        "id": "CE65",
        "phase_ref": "Y6 (projection loss vs constitutive relational differentiation)",
        "original_statement": "Any disappearance of information under single-subsystem marginal projection proves the relational organization created information ex nihilo.",
        "counterexample_theorem": "GRF.CollectiveInformationAndObstruction.y6_ce65_projection_loss_vs_constitutive_differentiation",
        "corrected_theorem": "GRF.CollectiveInformationAndObstruction.y6_ce65_projection_loss_vs_constitutive_differentiation",
        "missing_assumption": "Comparing marginal projection of an already-fixed joint map (XOR) against varying the relational admissibility boundary itself on identical carriers.",
        "philosophical_consequence": "Separates lossless/synergistic joint recovery from genuine admissibility-constituted differentiation.",
    },
    {
        "id": "CE66",
        "phase_ref": "Y7 (uniformity of all local-to-global obstructions)",
        "original_statement": "Every local-to-global gap (sheaf contextuality, Borromean binding, focus holonomy) reduces to a single order-isomorphic obstruction pattern.",
        "counterexample_theorem": "GRF.CollectiveInformationAndObstruction.y7_ce66_obstruction_classes_are_structurally_distinct",
        "corrected_theorem": "GRF.CollectiveInformationAndObstruction.y7_local_to_global_obstruction_common_interface",
        "missing_assumption": "Preserving structural polarity (downward-hereditary sheaf frustration vs upward-emergent Borromean binding).",
        "philosophical_consequence": "Establishes a shared obstruction interface while rigorously forbidding collapse of incompatible obstruction classes.",
    },
    {
        "id": "CE67",
        "phase_ref": "Y8 (periodicity, binding, or synchronization suffices for wisdom)",
        "original_statement": "Achieving periodic stability, Borromean ground-state binding, or phase-locked synchrony guarantees full substrate-independent wisdom (IsSIW_Strong).",
        "counterexample_theorem": "GRF.CollectiveWisdomAndIntegration.y8_ce67_periodicity_binding_and_sync_do_not_entail_full_wisdom",
        "corrected_theorem": "GRF.CollectiveWisdomAndIntegration.y8_ce68_collective_organization_without_central_organizer",
        "missing_assumption": "Non-stagnant internal differentiation (x != y transitions inside the viable core) required for further becoming.",
        "philosophical_consequence": "Separates stability, binding, and synchronization cleanly from full generative relational fitness.",
    },
    {
        "id": "CE68",
        "phase_ref": "Y8 (collective organization requires a privileged center or guarantees viability)",
        "original_statement": "Decentralized collectives without a central organizer cannot sustain IsSIW_Strong, or conversely any coherent collective bond sustains further becoming.",
        "counterexample_theorem": "GRF.CollectiveWisdomAndIntegration.y8_ce68_collective_organization_without_central_organizer",
        "corrected_theorem": "GRF.CollectiveWisdomAndIntegration.y8_ce68_collective_organization_without_central_organizer",
        "missing_assumption": "Distinguishing symmetric cyclic choreography (choreoGRF) from coherent yet self-terminating organization (destCollGRF).",
        "philosophical_consequence": "Proves decentralized collective wisdom is constructively possible without privileging a central controller.",
    },
    {
        "id": "CE69",
        "phase_ref": "X6 / X+2 (CE60 GIS selectivity loss attributed to group symmetry rather than label erasure)",
        "original_statement": "Embedding a Generalized Interval System (GIS) directly into GRF destroys all selective differentiation because musical symmetry itself eliminates contrast.",
        "counterexample_theorem": "GRF.PhaseXHardening.xplus_ce69_labeled_gis_preserves_differentiation_vs_unlabeled_collapse",
        "corrected_theorem": "GRF.PhaseXHardening.xplus_ce69_labeled_gis_preserves_differentiation_vs_unlabeled_collapse",
        "missing_assumption": "Distinguishing unlabelled binary state-reachability projection gisRel (which erases interval labels i) from labelled ternary incidence gisToGRF (which preserves Differentiates for every i != j).",
        "philosophical_consequence": "Clarifies CE60 as a projection/label-erasure and state-saturation sensitivity rather than an obstruction from musical group symmetry.",
    },
    {
        "id": "CE70",
        "phase_ref": "X9 / X+2 (harmonic crowding/density automatically destroys operational selectivity)",
        "original_statement": "Once octave-reduced harmonic fifth ratios become arbitrarily crowded (< 1/M gaps at all M >= 1), the pitch space necessarily collapses to permissive selectivity loss.",
        "counterexample_theorem": "GRF.PhaseXHardening.xplus_ce70_crowded_pitch_space_retains_selective_wisdom",
        "corrected_theorem": "GRF.PhaseXHardening.xplus_ce70_crowded_pitch_space_retains_selective_wisdom",
        "missing_assumption": "Separating geometric pitch-set density/crowding from total permissiveness (forgetting relational bounds); fifthStepRel sustains full IsSIW_Strong on the exact crowded fifth carrier.",
        "philosophical_consequence": "Prevents conflating dense harmonic availability with total relational permissiveness or acoustic noise.",
    },
    {
        "id": "CE71",
        "phase_ref": "Y4 / Y+2 (cubic Borromean energy toy vs pairwise-only bounded ground state)",
        "original_statement": "Modeling Borromean binding with an explicit 3-body cubic term (x^2 + y^2 + z^2 - 4xyz) accurately captures physical Borromean binding without pairwise interactions.",
        "counterexample_theorem": "GRF.PhaseYHardening.yplus_ce71_pairwise_borromean_refutes_cubic_necessity_and_unbounded_artifact",
        "corrected_theorem": "GRF.PairwiseBorromeanAndSheafPresheaf.yplus_pairwise_only_borromean_bounded_ground_state",
        "missing_assumption": "Requiring a genuine bounded-below ground state (Rayleigh bound -2*||v||^2 <= Q) with strictly pairwise interactions and zero unbound cubic runaway (3t^2 - 4t^3 -> -infinity).",
        "philosophical_consequence": "Demonstrates collective Borromean binding arises coherently from strictly pairwise couplings without inserting a 3-body cubic force or sacrificing ground-state stability.",
    },
    {
        "id": "CE72",
        "phase_ref": "Y7 / Y+2 (bare logical conjunction vs functorial presheaf restriction and CSW exclusivity)",
        "original_statement": "A bare logical conjunction (universal local realization paired with global failure) captures the mathematical content of Abramsky-Brandenburger sheaf contextuality and suffices to bridge contextuality with Borromean binding.",
        "counterexample_theorem": "GRF.PhaseYHardening.yplus_ce72_presheaf_restriction_vs_bare_conjunction_and_csw_bridge",
        "corrected_theorem": "GRF.PairwiseBorromeanAndSheafPresheaf.yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction",
        "missing_assumption": "Functorial restriction maps E(V) -> E(U), overlap compatibility, exclusivity packing invariants (alpha < alpha* on C_5), and preserving structural non-isomorphism across CE66 obstruction classes.",
        "philosophical_consequence": "Establishes source-faithful presheaf and exclusivity-graph foundations without erasing class boundaries.",
    },
    {
        "id": "CE73",
        "phase_ref": "X3 / X++2 (Sethares timbre x interval role reversal vs intrinsic interval/timbre consonance)",
        "original_statement": "Consonance and harmonic stability are intrinsic properties of an isolated frequency ratio or isolated timbre alone, independent of spectrum-interval co-constitution.",
        "counterexample_theorem": "GRF.PhaseXSourceHardening.xpp_ce73_consonance_not_intrinsic_to_interval_or_timbre_alone",
        "corrected_theorem": "GRF.ToposOfTriadsAndTimbreDuality.xpp_sethares_timbre_scale_role_reversal",
        "missing_assumption": "Co-constituted partial alignment between spectral partials (TimbreKind) and interval structure (IntervalKind): neither interval-only nor timbre-only classifiers match setharesStable.",
        "philosophical_consequence": "Demonstrates mathematically via Sethares sensory dissonance that relational fitness resides in spectrum-scale fitting rather than isolated object essences.",
    },
    {
        "id": "CE74",
        "phase_ref": "X6 / X++2 (Noll non-invertible triadic monoid A({0,1,4}) vs invertible GIS group saturation)",
        "original_statement": "Musical transformational closure requires an invertible group action (GIS), or conversely transformational closure necessarily flattens triad selectivity across Z_12.",
        "counterexample_theorem": "GRF.PhaseXSourceHardening.xpp_ce74_noll_noninvertible_monoid_vs_gis_group_selectivity",
        "corrected_theorem": "GRF.ToposOfTriadsAndTimbreDuality.xpp_noll_triadic_stabilizer_monoid_and_discordance",
        "missing_assumption": "Replacing total group invertibility with Noll's 8-element non-invertible affine stabilizer monoid A({0,1,4}), preserving 3/12 triad selectivity while achieving IsSIW_Strong.",
        "philosophical_consequence": "Bridges transformational music theory to asymmetric GenVoice operators (CE41) via Noll's monoidal self-perspectives.",
    },
    {
        "id": "CE75",
        "phase_ref": "X2 / X3 (Berry-Fiore hexatonic voice-leading smoothness independent of acoustic consonance)",
        "original_statement": "Musical relational fitness reduces strictly to a single acoustic frequency-ratio criterion rather than sustaining independent smooth transition structure.",
        "counterexample_theorem": "GRF.HexatonicAndBraidHardening.x_ce75_hexatonic_smoothness_independent_of_acoustic_consonance",
        "corrected_theorem": "GRF.HexatonicAndBraidOrbits.x_berry_fiore_hexatonic_smoothness_and_duality",
        "missing_assumption": "Distinguishing maximal 1-semitone voice-leading smoothness (PL-group on HexTriad achieving IsSIW_Strong) from spectrum-dependent acoustic fifth/tritone consonance.",
        "philosophical_consequence": "Establishes irreducible multidimensionality inside musical relational fitness (smooth transition fitness alongside acoustic fit).",
    },
    {
        "id": "CE76",
        "phase_ref": "Y3 (Suvakov-Dmitrasinovic free-group braid topology vs metrical dynamical period)",
        "original_statement": "Identifying a collisionless three-body orbit's free-group topological word uniquely determines its physical period and dynamical trajectory scale.",
        "counterexample_theorem": "GRF.HexatonicAndBraidHardening.y_ce76_braid_topology_underdetermines_dynamics_while_avoiding_collision",
        "corrected_theorem": "GRF.HexatonicAndBraidOrbits.y_suvakov_dmitrasinovic_braid_word_symmetry_classes",
        "missing_assumption": "Separating reduced F_2 word combinatorics (non-backtracking transitions noBacktrackStep, assuming collisionless orbits on the 3-punctured shape sphere per Y-F3) and conjugacy class ((ab)^2(AB)^2 shared by Butterfly I/II) from quantitative periods (T = 6.2356 vs 7.0039).",
        "philosophical_consequence": "Distinguishes invariant symbolic word organization from continuous metrical/temporal realization and physical collision dynamics.",
    },
    {
        "id": "CE77",
        "phase_ref": "Z3 / Final Ontological Clarification (strict ConstPrior vs mutually constitutive asymmetric roles)",
        "original_statement": "Relational ontology holds strict constitutive priority (ConstPrior Rel Proc) over process ontology even when Relation and Process necessarily coexist and mutually constitute one another.",
        "counterexample_theorem": "GRF.ThreeOntologiesAndAsymmetry.z3_ce77_strict_constprior_fails_on_inseparable_pair_resolved_by_asym_unity",
        "corrected_theorem": "GRF.ThreeOntologiesAndAsymmetry.z3_ce77_strict_constprior_fails_on_inseparable_pair_resolved_by_asym_unity",
        "missing_assumption": "Separating strict one-way existential precedence (ConstPrior) from InseparableAsymPair: MutConst coexistence of distinct explanatory roles paired with joint ConstPrior over derivative HasLiveForm.",
        "philosophical_consequence": "Prevents overclaiming relation-over-process dominance while preserving non-interchangeable explanatory signatures and strict asymmetry toward stabilized form.",
    },
    {
        "id": "CE78",
        "phase_ref": "Z2 / Z10 (strawman substance ontology vs strongest structural atomism and RQM rivals)",
        "original_statement": "Every substance-anchored or relational physical framework either collapses into inert stasis or requires a single observer-independent absolute object background.",
        "counterexample_theorem": "GRF.ThreeOntologiesAndAsymmetry.z2_ce78_esfeld_structural_atomism_and_floridi_isr_rivals_vs_timeless_block",
        "corrected_theorem": "GRF.ThreeOntologiesAndAsymmetry.z2_ce78_esfeld_structural_atomism_and_floridi_isr_rivals_vs_timeless_block",
        "missing_assumption": "Testing Esfeld-Deckert-Oldofredi (Z-F2) dynamical structural atomism and Rovelli (Z-F3) observer-relative QM at full strength (both realize IsSIW_Strong), separating them cleanly from pure static identity (Z-F6 timeless block failing IsSIW_Strong).",
        "philosophical_consequence": "Ensures Phase Z confronts strongest physical rivals rather than attacking weak caricatures of substance ontology.",
    },
    {
        "id": "CE79",
        "phase_ref": "Z5 / Z6 (lossy record reconstruction & external vs internal polarities)",
        "original_statement": "Stabilized records uniquely determine their generative histories, and polarity across the primordial pair is structurally isomorphic to the internal polarity within derivative manifestation.",
        "counterexample_theorem": "GRF.DerivativeSubstanceAndPolarities.z5_ce79_reified_record_loses_generative_history_and_dual_polarities",
        "corrected_theorem": "GRF.DerivativeSubstanceAndPolarities.z5_ce79_reified_record_loses_generative_history_and_dual_polarities",
        "missing_assumption": "Distinguishing non-injective trace projection (collapsing distinct histories to identical records) and separating symmetric PrimPolarity from asymmetric continuation/termination DerivPolarity (0 structure-preserving bijections).",
        "philosophical_consequence": "Formalizes why stabilized traces cannot invert back to living generative history and why the two polarities are structurally distinct.",
    },
    {
        "id": "CE80",
        "phase_ref": "Z7 (origin independence vs Stage-2 recursive indispensability of derivative form)",
        "original_statement": "Because derivative form is unnecessary at origin, it cannot become constitutively indispensable for later embodied continuation (or conversely, Stage-2 indispensability reverses origin priority).",
        "counterexample_theorem": "GRF.DerivativeSubstanceAndPolarities.z7_ce80_derivative_form_recursive_indispensability_without_origin_reversal",
        "corrected_theorem": "GRF.DerivativeSubstanceAndPolarities.z7_ce80_derivative_form_recursive_indispensability_without_origin_reversal",
        "missing_assumption": "Two-stage viability separation: originStep sustains IsSIW_Strong at hasForm = false, while embodiedStep sustains IsSIW_Strong only at hasForm = true (collapsing if form is withdrawn).",
        "philosophical_consequence": "Reconciles relative fundamentality of origin with genuine recursive indispensability of derivative stabilized structures.",
    },
    {
        "id": "CE81",
        "phase_ref": "Z8 / Z9 (source bridges + modal-information bi-interpretability boundary)",
        "original_statement": "Formalizing edge dynamics, contextual magic resources, and closure upgrades resolves modal-information equivalence into a representation-free ontological proof of dominance.",
        "counterexample_theorem": "GRF.InvariantOntologySynthesis.z8_ce81_contextuality_magic_and_modal_info_asymmetry_boundary",
        "corrected_theorem": "GRF.InvariantOntologySynthesis.z8_ce81_contextuality_magic_and_modal_info_asymmetry_boundary",
        "missing_assumption": "Combining Y-F8 edge-native curl IsSIW_Strong, Y-F11 Wigner negativity separation, and X-F8/F9 selective hexatonic expansion alongside exact CE51 CompleteModalInfo round-trip parity.",
        "philosophical_consequence": "Establishes positive generative power across all three source bridges while maintaining strict epistemic honesty regarding CE51 equivalence.",
    },
    {
        "id": "CE82",
        "phase_ref": "Z10 / Z11 (invariant architecture consistency without an ultimate absolute floor)",
        "original_statement": "Unifying relational, processual, and derivative substantial roles requires positing a single absolute well-founded bottom stratum.",
        "counterexample_theorem": "GRF.InvariantOntologySynthesis.z10_ce82_invariant_ontology_adversarial_synthesis_and_limits",
        "corrected_theorem": "GRF.InvariantOntologySynthesis.z10_ce82_invariant_ontology_adversarial_synthesis_and_limits",
        "missing_assumption": "Jointly instantiating MutConst asymmetric unity (CE77), lossy reification (CE79), recursive indispensability (CE80), and full-strength physical rivals (CE78) atop non-well-founded DescendingLayer (W5).",
        "philosophical_consequence": "Demonstrates an invariant three-role ontology can operate coherently without an absolute foundational substance.",
    },
    {
        "id": "CE83",
        "phase_ref": "Z3 / Z+ (derived MutConst on IrreflSys3 vs tautological truth table & non-symmetric fitness)",
        "original_statement": "Mutual constitution between relational compatibility and becoming holds only by truth-table stipulation, or all relational fitness criteria must be symmetric.",
        "counterexample_theorem": "GRF.PhaseZHardening.zplus_ce83_derived_mutual_constitution_and_non_symmetric_fitness",
        "corrected_theorem": "GRF.PhaseZHardening.zplus_ce83_derived_mutual_constitution_and_non_symmetric_fitness",
        "missing_assumption": "Deriving MutConst HasSelectiveCompat HasNontrivialBecoming from structural irreflexivity while separating them on reflexive loopPoint3, paired with strictly asymmetric IsSIW_Strong cycle3AsymStep.",
        "philosophical_consequence": "Demonstrates non-tautological mutual constitution without requiring relational fitness to be symmetric.",
    },
    {
        "id": "CE84",
        "phase_ref": "Z2 / Z+ (full-strength 5-way rivals & dynamic-in-block Tegmark structure)",
        "original_statement": "A static timeless mathematical block structure cannot realize hardened generative fitness IsSIW_Strong, or only simplified 3-cycle proxies have been tested against GRF.",
        "counterexample_theorem": "GRF.PhaseZHardening.zplus_ce84_full_strength_rivals_including_dynamic_block_and_floridi_whitehead",
        "corrected_theorem": "GRF.PhaseZHardening.zplus_ce84_full_strength_rivals_including_dynamic_block_and_floridi_whitehead",
        "missing_assumption": "Testing Esfeld relative-distance DistConfig, Rovelli coupled observer perspectives, Floridi diaphora, Whiteheadian concrescence, AND time-indexed dynamic-in-block tegmarkDynamicBlockStep — all five satisfy IsSIW_Strong, whereas equality-only tegmarkStaticStep fails.",
        "philosophical_consequence": "Distinguishes static identity-only stasis from mathematical block encodings of genuine relational transitions.",
    },
    {
        "id": "CE85",
        "phase_ref": "Z5 / Z6 / Z+ (trajectory record loss, abstract polarities & inert scaffold reuse)",
        "original_statement": "Record non-recoverability requires arbitrary trace labels, polarity separation depends on life/death biology, and inert traces cannot participate in wider continuation.",
        "counterexample_theorem": "GRF.PhaseZHardening.zplus_ce85_trajectory_record_loss_abstract_polarities_and_scaffold_reuse",
        "corrected_theorem": "GRF.PhaseZHardening.zplus_ce85_trajectory_record_loss_abstract_polarities_and_scaffold_reuse",
        "missing_assumption": "Deriving coarse endpointProj loss on actual transition trajectories alongside injective full-history trace, proving ReciprocalPol vs AbsorbingPol non-isomorphism across arbitrary types (A B : Type), and showing coupledScaffoldStep depends on an inert scaffold.",
        "philosophical_consequence": "Grounds polarity separation and record non-invertibility structurally without biological metaphors or dismissing inert scaffolds.",
    },
    {
        "id": "CE86",
        "phase_ref": "Z7 / Z8 / Z9 / Z+ (single genesis architecture & kernel X/Y/Z source integration)",
        "original_statement": "Stage-1 origin and Stage-2 embodied dependence are disconnected regimes forcing universal feedback, and Phase Z has no direct kernel bridges to X/Y source modules.",
        "counterexample_theorem": "GRF.PhaseZHardening.zplus_ce86_single_architecture_form_genesis_intervention_and_xy_integration",
        "corrected_theorem": "GRF.PhaseZHardening.zplus_ce86_single_architecture_form_genesis_intervention_and_xy_integration",
        "missing_assumption": "Unifying origin oscillation, genuine form genesis, recursive dependence, stripForm counterfactual collapse, and a passive non-mandatory branch inside unifiedGenStep, while linking all 6 Fiore-Noll ltL pitches (hex6FullStep), edgeFlowStep, Z[omega] Wigner magic, Kappraff, Berry-Fiore, CSW, and CE51.",
        "philosophical_consequence": "Integrates genetic form emergence with hardened X/Y music, physics, and contextuality sources while keeping CE51 modal equivalence intact.",
    },
    {
        "id": "CE87",
        "phase_ref": "X-MS WP2 (Phase T pivot overlap, finished work scope & IsSIW_Recurrent vs IsSIW_Strong)",
        "original_statement": "Sequential single-tree grammar or IsSIW_Strong cleanly separates genuine ongoing compositional becoming from finite finished tokens and transient tails into stagnant sinks.",
        "counterexample_theorem": "GRF.MultiscaleOrganizationalFitting.x_ms_ce87_phase_t_overlap_flattening_and_completed_work_scope",
        "corrected_theorem": "GRF.MultiscaleOrganizationalFitting.IsSIW_Recurrent",
        "missing_assumption": "Disjoint single-tree syntax drops pivot dual roles; finished token graphs fail IsSIW_Strong while organizational reuse succeeds; and tailIntoStagnant3 (0->1->2->2) passes IsSIW_Strong despite stagnant loop arrest, requiring non-stagnant IsSIW_Recurrent.",
        "philosophical_consequence": "Exposes a real weakness in Phase W+ IsSIW_Strong and prevents confusing finite work completion with exhaustion of compositional becoming.",
    },
    {
        "id": "CE88",
        "phase_ref": "X-MS WP3 (interface composition theorem, matched-local profiles & destructive dissonance)",
        "original_statement": "Local per-vertex step degrees (or local dissonance alone) suffice to determine global compositional continuation and fitness across glued modules.",
        "counterexample_theorem": "GRF.MultiscaleOrganizationalFitting.x_ms_ce88_interface_composition_theorem_and_matched_local_obstruction",
        "corrected_theorem": "GRF.MultiscaleOrganizationalFitting.interface_compatible_gluing_preserves_siw_strong",
        "missing_assumption": "Non-blocking cross-boundary interface gluing (CompatibleGluing) enables globally viable IsSIW_Strong from non-viable halves, whereas matched (out=1, in=1) degree profiles (cycle4Rel vs idLoops4Rel) and destructiveDiss diverge globally.",
        "philosophical_consequence": "Composition preserves or creates organizational fitness via boundary compatibility rather than isolated vertex statistics or indiscriminate dissonance.",
    },
    {
        "id": "CE89",
        "phase_ref": "X-MS WP4 (cross-scale quotient reflection/lifting & forward obstruction CE94)",
        "original_statement": "A coarse-graining or steady-state black-box map that preserves 1-step coherence automatically preserves consequential differentiation and internal becoming.",
        "counterexample_theorem": "GRF.MultiscaleOrganizationalFitting.x_ms_ce89_cross_scale_quotient_preservation_reflection_split",
        "corrected_theorem": "GRF.MultiscaleOrganizationalFitting.cross_scale_quotient_preserves_and_reflects_siw_strong",
        "missing_assumption": "Lifts IsSIW_Strong RQ -> IsSIW_Strong R via surjective transition reflection (hRefl), while CE94 proves forward preservation (IsSIW_Strong R -> IsSIW_Strong RQ) FAILS under those same hypotheses and requires non-collapse witnesses.",
        "philosophical_consequence": "Coherence survival under coarse-graining does not safeguard differentiation or internal catalytic organization.",
    },
    {
        "id": "CE90",
        "phase_ref": "X-MS WP5 (four-level constructed possibilities vs open rule transformation)",
        "original_statement": "Contextual key modulation under a fixed grammar constitutes rule-family innovation, or constructed constituent presets derive a single endogenous mechanism.",
        "counterexample_theorem": "GRF.MultiscaleOrganizationalFitting.x_ms_ce90_four_level_constraint_transformation_hierarchy",
        "corrected_theorem": "GRF.MultiscaleOrganizationalFitting.x_ms_ce90_four_level_constraint_transformation_hierarchy",
        "missing_assumption": "Explicitly separates Levels 0-3 as constructed comparison classes (fixed key, Rule 15/Eq. 18 context shift, predetermined endogRel alternatives, fixed-rule growth vs open rules) without claiming derivation of open-ended rule transformation from one fixed carrier.",
        "philosophical_consequence": "Distinguishes constructed possibility witnesses and parametric modulation from genuinely derived endogenous or open-ended rule evolution.",
    },
    {
        "id": "CE91",
        "phase_ref": "X-MS WP6 (abstract 3-cycle correspondence, uniform closure vs selectivity & CE51 boundary)",
        "original_statement": "Shared 3-cycle dependency establishes domain-level ontological identity, uniform closure suffices for selectivity, or finite witnesses refute CompleteModalInfo.",
        "counterexample_theorem": "GRF.MultiscaleOrganizationalFitting.x_ms_ce91_cross_domain_correspondence_and_rival_obstructions",
        "corrected_theorem": "GRF.MultiscaleCorrectiveAudit.x_corr_ce95_baez_pollard_unrestricted_blackbox_separation_and_independent_3cycle_map",
        "missing_assumption": "Scoping cross-domain mapping to an explicit bijection between mmCycle3.DepOn and independent tonalFuncCycle (discarding timescales, conservation, keys), separating unrestricted Baez-Pollard CatalyticBlackBox (cE=2) vs cE=1, refuting totalRel3, and preserving CE51.",
        "philosophical_consequence": "Distinguishes abstract finite-graph bijection from cross-domain ontological invariance while preserving CE51 priority underdetermination.",
    },
    {
        "id": "CE92",
        "phase_ref": "X-MS -> Y/Z (pivot-cover overlap vs sheaf contextuality & conditional MutConst)",
        "original_statement": "MutConst fails whenever self-loops exist on a finite carrier, or Phase Z lacks conditional reflexive-admitting dynamics and unified interventions.",
        "counterexample_theorem": "GRF.MultiscaleDownstreamYZ.z_ms_ce92_reflexive_admitting_mutconst_and_fourfold_counterfactual",
        "corrected_theorem": "GRF.MultiscaleDownstreamYZ.z_ms_ce92_reflexive_admitting_mutconst_and_fourfold_counterfactual",
        "missing_assumption": "Establishes conditional coextension of HasSelectiveCompat4 and HasNontrivialBecoming4 inside DynamicCoreSys4 (whose coreStep assumption explicitly supplies non-self-loop edges), alongside post-genesis Core_rec separation (CE96).",
        "philosophical_consequence": "Demonstrates conditional mutual coextension with permitted self-loops without claiming unconditional ontological derivation of mutual constitution.",
    },
    {
        "id": "CE93",
        "phase_ref": "Corrective Audit §3 (core recurrence vs stagnant trap branch & acyclic state progression)",
        "original_statement": "Any graph satisfying IsSIW_Recurrent guarantees non-stagnation along every trajectory or requires returning to previously occupied states.",
        "counterexample_theorem": "GRF.MultiscaleCorrectiveAudit.x_corr_ce93_nonstagnant_core_vs_branch_stagnation_and_acyclic_becoming",
        "corrected_theorem": "GRF.MultiscaleCorrectiveAudit.x_corr_ce93_nonstagnant_core_vs_branch_stagnation_and_acyclic_becoming",
        "missing_assumption": "Distinguishing existence of an oscillating non-stagnant core ({0,1} in branchIntoSink3 despite trap 0->1->2->2) from universal per-branch non-stagnation, and non-stagnant continuation (natSuccRel) from state-return recurrence.",
        "philosophical_consequence": "Aligns formal analysis with possibilities that CAN become coherent and further-becoming rather than demanding deterministic exhaustion or state repetition.",
    },
    {
        "id": "CE94",
        "phase_ref": "Corrective Audit §5 (refutation of quotient forward preservation & guarded forward theorem)",
        "original_statement": "Surjectivity, forward preservation, and transition lifting (the hypotheses of cross_scale_quotient_preserves_and_reflects_siw_strong) preserve IsSIW_Strong from source R to quotient RQ.",
        "counterexample_theorem": "GRF.MultiscaleCorrectiveAudit.x_corr_ce94_quotient_forward_preservation_refuted_and_guarded_theorem",
        "corrected_theorem": "GRF.MultiscaleCorrectiveAudit.quotient_forward_preserves_siw_strong_under_noncollapse",
        "missing_assumption": "Explicit non-collapse of a core transition (pi a != pi b) and non-collapse of a core distinction (not RQ (pi x2) (pi y)) on quotient RQ; unitCollapseRel obeys hSurj, hPres, hRefl yet destroys IsSIW_Strong.",
        "philosophical_consequence": "Separates lifting from quotient to fine scale (which holds) from forward coarse-graining preservation (which fails without non-collapse conditions).",
    },
    {
        "id": "CE95",
        "phase_ref": "Corrective Audit §7/§10.2/§10.4 (unrestricted black-box separation, independent 3-cycle & overlap vs contextuality)",
        "original_statement": "Baez-Pollard direct and catalytic black-boxes coincide unconditionally, mmToFuncStep proves full biological-musical correspondence, and Bach pivot overlap equals Abramsky-Brandenburger contextuality.",
        "counterexample_theorem": "GRF.MultiscaleCorrectiveAudit.x_corr_ce95_baez_pollard_unrestricted_blackbox_separation_and_independent_3cycle_map",
        "corrected_theorem": "GRF.MultiscaleCorrectiveAudit.x_corr_ce95_baez_pollard_unrestricted_blackbox_separation_and_independent_3cycle_map",
        "missing_assumption": "Unrestricted catalytic cofactor (cE=2, cC=2, I=2, O=2, cB=0) separates CatalyticBlackBox from DirectBlackBox; explicit bijection maps independent tonalFuncCycle <-> mmCycle3.DepOn only; phrase1/phrase2RoleSec disagree on ctxOne1 whereas sec01/sec12 agree on ctxOne1.",
        "philosophical_consequence": "Enforces strict separation between conditional black-box coincidence, abstract graph isomorphism, overlap role collision, and true local-to-global sheaf contextuality.",
    },
    {
        "id": "CE96",
        "phase_ref": "Corrective Audit §4/§9 (post-genesis embodied core separation & local self-loop observable)",
        "original_statement": "Wait: unifiedCounterfactualStep enabling only witnesses the original origin core, or matched (out=1, in=1) graphs share every local 1-step observable.",
        "counterexample_theorem": "GRF.MultiscaleCorrectiveAudit.x_corr_ce96_post_genesis_embodied_core_separation_and_local_selfloop_observable",
        "corrected_theorem": "GRF.MultiscaleCorrectiveAudit.x_corr_ce96_post_genesis_embodied_core_separation_and_local_selfloop_observable",
        "missing_assumption": "Verifying Core_rec (mode = .recursive, hasForm = true) independently satisfies IsSIW_Recurrent and IsSIW_Strong with stripForm collapse, while HasSelfLoop distinguishes idLoops4Rel from cycle4Rel despite matched vertex degrees.",
        "philosophical_consequence": "Separates post-genesis derivative-form fitting cleanly from origin-only dynamics and scopes degree matching strictly to out/in degree counts.",
    },
    {
        "id": "CE97",
        "phase_ref": "A2.2 / A2.11a (8 substantival categories & identical-origin divergence)",
        "original_statement": "Intrinsic derivative form alone (or identical initial step history) suffices to determine whether a derivative participates in ongoing coherent becoming.",
        "counterexample_theorem": "GRF.A2DerivativeConstitution.a2_ce97_substantival_taxonomy_and_identical_origin_divergence",
        "corrected_theorem": "GRF.A2DerivativeConstitution.a2_ce97_substantival_taxonomy_and_identical_origin_divergence",
        "missing_assumption": "Wider organizational context governing derivShared (active oscillation vs stagnant deadSink trap vs terminal halt) despite bit-identical origin0 -> derivShared step.",
        "philosophical_consequence": "Establishes that substantival participation is context-constituted rather than intrinsic to the origin token.",
    },
    {
        "id": "CE98",
        "phase_ref": "A2.4 / A2.11b / A2.11g (derivative necessity without fundamentality reversal)",
        "original_statement": "If a derivative is strictly necessary for a system's ongoing viability, then the derivative must be constitutively primary (or conversely no non-primary derivative can unlock viability).",
        "counterexample_theorem": "GRF.A2DerivativeConstitution.a2_ce98_derivative_necessity_without_fundamentality_reversal",
        "corrected_theorem": "GRF.A2SourceFoundations.a2_hordijk_steel_dittrich_raf_cot_and_catalyzed_expansion",
        "missing_assumption": "Strict constitutive priority ConstPrior (derivFundFam 0) (derivFundFam 1) alongside emergent catalysis (emergWithDeriv vs emergWithoutDeriv, Hordijk-Steel-Dittrich non-F-generated o2, and unbounded openDerivStep recursion).",
        "philosophical_consequence": "Separates causal/operational indispensability of derivative catalysts from fundamental ontological primacy.",
    },
    {
        "id": "CE99",
        "phase_ref": "A2.5 (two distinct polarities, 6 modes & non-universality of binary polarity)",
        "original_statement": "Binary internal polarity (persistence vs dissolution) is a universal prerequisite across every relationally fit substrate.",
        "counterexample_theorem": "GRF.A2DerivativeConstitution.a2_ce99_two_polarities_six_modes_and_plurality_test",
        "corrected_theorem": "GRF.A2DerivativeConstitution.a2_ce99_two_polarities_six_modes_and_plurality_test",
        "missing_assumption": "Disconnecting non-biological ReciprocalPol vs AbsorbingPol and testing 6 distinct DerivModes against irreducibly 3-ary triModeStep and sink-free monotonic noPolarityStep.",
        "philosophical_consequence": "Shows binary internal polarity is a contingent property of dissipative derivative systems rather than an invariant substrate axiom.",
    },
    {
        "id": "CE100",
        "phase_ref": "A2.11f / A2.12 (high-consequence poisoning derivative)",
        "original_statement": "Any derivative that generates sharp consequential differentiation necessarily supports ongoing further becoming.",
        "counterexample_theorem": "GRF.A2DerivativeConstitution.a2_ce100_high_consequence_poisoning_and_pathology",
        "corrected_theorem": "GRF.A2DerivativeConstitution.a2_ce100_high_consequence_poisoning_and_pathology",
        "missing_assumption": "Non-absorbing continuation: poisonSys discriminates active states 0,1 vs 3 at sink target 2 yet destroys IsSIW_Recurrent, whereas removing 2 restores cleanHostSys.",
        "philosophical_consequence": "Separates sharp consequentiality from constructive relational fitness by formalizing pathological high-information capture.",
    },
    {
        "id": "CE101",
        "phase_ref": "A2.7 / A2.11c (operational vs descriptive records & CE51 boundary)",
        "original_statement": "Bit-for-bit identical static records imply equivalent participatory agency, OR any record failure refutes CompleteModalInfo.",
        "counterexample_theorem": "GRF.A2MediationAndOperationalRecords.a2_ce101_operational_vs_descriptive_records_and_ce51_boundary",
        "corrected_theorem": "GRF.A2MediationAndOperationalRecords.a2_ce101_operational_vs_descriptive_records_and_ce51_boundary",
        "missing_assumption": "Distinguishing static payload equality (sharedRecordDatum in descriptiveRecSys vs operationalRecSys) from full modal transition relations preserved by CE51 CompleteModalInfo.",
        "philosophical_consequence": "Captures operational-versus-descriptive divergence without violating the CE51 formal bi-interpretability boundary.",
    },
    {
        "id": "CE102",
        "phase_ref": "A2.8 / A2.11d-e (Karoubi composite roles, boundary composition & Simon scaling)",
        "original_statement": "Composite roles require pre-existing viable atomic parts, OR Simon/Karoubi composite identities must already act as global identities.",
        "counterexample_theorem": "GRF.A2MediationAndOperationalRecords.a2_ce102_composite_role_emergence_karoubi_and_boundary_composition",
        "corrected_theorem": "GRF.A2SourceFoundations.a2_simon_stable_intermediate_forms_advantage",
        "missing_assumption": "Non-blocking boundary compatibility (GluedModuleRel activeMod derivMod), split-idempotent subsystem closure (roleComp 1 1 = 1), and Simon exponential subassembly survival q^(m*k) < q^k * D^((m-1)*k).",
        "philosophical_consequence": "Grounds emergent composite roles and modular stability in boundary-compatible relational composition.",
    },
    {
        "id": "CE103",
        "phase_ref": "A2.6 / A2.11i-j (endogenous vs external reset & 4 activation directions)",
        "original_statement": "Any externally triggered recovery proves endogenous self-renewal, OR reciprocal activation requires symmetric mutual necessity everywhere.",
        "counterexample_theorem": "GRF.A2MediationAndOperationalRecords.a2_ce103_endogenous_vs_external_reset_and_four_reciprocal_directions",
        "corrected_theorem": "GRF.A2MediationAndOperationalRecords.a2_ce103_endogenous_vs_external_reset_and_four_reciprocal_directions",
        "missing_assumption": "Isolating exogenous trigger extResetSys true vs closed extResetSys false vs endogenous endoRenewalSys, and separating 4 distinct causal activation directions.",
        "philosophical_consequence": "Prevents conflating external cofactor intervention with autonomous endogenous renewal and proves all four activation directions independently.",
    },
    {
        "id": "CE104",
        "phase_ref": "A2.11h (cross-scale derivative lifting vs quotient erasure)",
        "original_statement": "Any cross-scale quotient preserving transition satisfaction automatically preserves derivative viability forward.",
        "counterexample_theorem": "GRF.A2CrossScaleAndRivals.a2_ce104_cross_scale_quotient_derivative_lifting_vs_erasure",
        "corrected_theorem": "GRF.MultiscaleCorrectiveAudit.quotient_forward_preserves_siw_strong_under_noncollapse",
        "missing_assumption": "Non-collapse of derivative transitions and differentiations under macro quotient (pi4to2 -> flip2Rel preserves/reflects, whereas piUnit4 -> unitCollapseRel erases IsSIW_Strong forward).",
        "philosophical_consequence": "Establishes bidirectional scale transfer only up to non-collapsing macro distinctions.",
    },
    {
        "id": "CE105",
        "phase_ref": "A2.9 / A2.12 (Phase T inverse blind spot & 3-way wisdom component split)",
        "original_statement": "Either escaping substance reification into pure undifferentiated flux captures wisdom, or any one of coherence, consequentiality, and non-trapped continuation implies the others.",
        "counterexample_theorem": "GRF.A2CrossScaleAndRivals.a2_ce105_phase_t_inverse_blindspot_and_three_component_wisdom_split",
        "corrected_theorem": "GRF.A2CrossScaleAndRivals.a2_ce105_phase_t_inverse_blindspot_and_three_component_wisdom_split",
        "missing_assumption": "Simultaneous separation of static snapshot (substantivalSnapReduce), indiscriminate flux (pureFluxForgetDeriv), uniform coherence (silentUniformLoop), dead-end differentiation (conseqOnlyOneShot), and trap-branched continuation (branchIntoSink3).",
        "philosophical_consequence": "Prevents trading substance reification for structureless flux and proves non-redundancy of the three wisdom clauses.",
    },
    {
        "id": "CE106",
        "phase_ref": "A2.13 / A2.14 (state augmentation W x D isomorphism & substance-first rival)",
        "original_statement": "Derivative-augmented relational dynamics escapes state-augmentation W x D extensionally, OR no substance-first ontology can realize hardened IsSIW_Strong / IsSIW_Recurrent.",
        "counterexample_theorem": "GRF.A2CrossScaleAndRivals.a2_ce106_honest_state_augmentation_equivalence_and_substance_rival",
        "corrected_theorem": "GRF.A2CrossScaleAndRivals.a2_ce106_honest_state_augmentation_equivalence_and_substance_rival",
        "missing_assumption": "Exact rfl isomorphism DerivAugmentedRel W D <-> PlainStateAugRel W D paired with strong enduring-object substFirstTransition and preserved CE51 modal bi-interpretability.",
        "philosophical_consequence": "Maintains strict ontological honesty: any explanatory advantage of GRF over state augmentation or substance-first accounts rests on constitutive origin/intervention asymmetry rather than bare transition-graph impossibility.",
    },
    {
        "id": "CE107",
        "phase_ref": "A2+ Corrective Audit (quotient polarity factor on noPolarityStep & original 6 A2.5 modes)",
        "original_statement": "noPolarityStep lacks binary alternating polarity structure, cardinality separation Fin 3 vs Fin 2 refutes binary polarity, or custom labels substitute for the original A2.5 modes.",
        "counterexample_theorem": "GRF.A2CorrectiveAudit.a2_corr_ce107_polarity_quotient_factor_and_original_six_modes",
        "corrected_theorem": "GRF.A2CorrectiveAudit.a2_corr_ce107_polarity_quotient_factor_and_original_six_modes",
        "missing_assumption": "Formalizing projPol (n,b)=b as a surjective transition-preserving/lifting quotient from noPolarityStep onto flip2Rel, separating cardinality obstruction from structural polarity, and restoring the original 6 A2.5 modes via evalOrigModeOps.",
        "philosophical_consequence": "Leaves universal binary internal polarity open rather than falsely refuted while grounding mode classification directly in graph-operational behavior.",
    },
    {
        "id": "CE108",
        "phase_ref": "A2+ Corrective Audit (original 8 A2.2 categories & full HSD formation-availability-participation)",
        "original_statement": "Supplemental taxonomy labels suffice for A2.2, pre-outflow (4,3,2) satisfies strict 2v5 > v3 > v4 > v5, or RAF entails catalyst-free bootstrap (CAF) from food alone.",
        "counterexample_theorem": "GRF.A2CorrectiveAudit.a2_corr_ce108_original_eight_categories_and_hsd_formation_intervention",
        "corrected_theorem": "GRF.A2SourceFoundations.a2_hsd_full_food_strict_flux_and_bootstrap_interventions",
        "missing_assumption": "Full Fig. 3 food {0,1,00,01,10,11}, zero CAF from F alone (all n), derived 1100->110->o2 chain, strict flux (0,0,5,4,3) with outflows (1,1,1), seed-removal failure, and restored original 8 A2.2 categories.",
        "philosophical_consequence": "Connects the original 8 substantival distinctions to a complete primary-source bootstrap and intervention test while flagging stipulated vs derived priority.",
    },
    {
        "id": "CE109",
        "phase_ref": "A2+ Corrective Audit (valid roleComp non-identity witness & explicit Karoubi split)",
        "original_statement": "roleComp 1 0 != 1 proves 1 is not an identity element, or claiming an idempotent semigroup without retraction/section suffices for Karoubi role emergence.",
        "counterexample_theorem": "GRF.A2CorrectiveAudit.a2_corr_ce109_valid_nonidentity_witness_and_karoubi_scope",
        "corrected_theorem": "GRF.A2CorrectiveAudit.a2_corr_ce109_valid_nonidentity_witness_and_karoubi_scope",
        "missing_assumption": "Using valid witness roleComp 1 2 = 1 != 2 alongside explicit Karoubi split-idempotent retraction/section (karoubiRetr, karoubiSect) satisfying r(s y) = y and s(r x) = roleComp 1 x.",
        "philosophical_consequence": "Replaces an invalid identity refutation and constructs the exact Karoubi split subobject explicitly without claiming CE88 modules yield independent emergence.",
    },
    {
        "id": "CE110",
        "phase_ref": "A2+ Corrective Audit (A2.6 foundational directional activation & asymmetric failure)",
        "original_statement": "Flipping two Boolean coordinates tests A2.6's directional complementarity between informational organization and relational fitting, or activation must hold symmetrically.",
        "counterexample_theorem": "GRF.A2CorrectiveAudit.a2_corr_ce110_a26_foundational_directions_and_asymmetric_failure",
        "corrected_theorem": "GRF.A2CorrectiveAudit.a2_corr_ce110_a26_foundational_directions_and_asymmetric_failure",
        "missing_assumption": "Independent 4-regime evaluation of HasInfoContrast3 and HasContCore3 across regBothActive3, regNeitherActive3, regInfoWithoutCont3, and boundary-gated regFitGatedStep.",
        "philosophical_consequence": "Tests informational discrimination vs continuing relational fitting asymmetrically without forcing reciprocity or confusing coordinate bits with foundational capacities.",
    },
    {
        "id": "CE111",
        "phase_ref": "B2.2 / B2.10 #1-#2 (six-way possession-vs-participation separation on matched interfaces)",
        "original_statement": "Participation in an enabled capacity collapses to individual exercise, necessity, sufficiency, causal enabling, or consequentiality.",
        "counterexample_theorem": "GRF.B2PossessionAndConstitution.b2_ce111_six_way_possession_participation_separation",
        "corrected_theorem": "GRF.B2PossessionAndConstitution.b2_ce111_six_way_possession_participation_separation",
        "missing_assumption": "Separating IndepExercises, ParticipatesIn, EnablesRealization, IsNecessaryFor, IsSufficientFor, and IsConsequentialIn over uniform MatchedRole Fin 4 interfaces plus passive zero-step actorStepCat catalyst and mismatchRoles blocker.",
        "philosophical_consequence": "Distinguishes participatory constitution from possession without arity asymmetry or magical causal claims.",
    },
    {
        "id": "CE112",
        "phase_ref": "B2.3 / B2.10 #5 (six constitution mechanisms & CE63 scope)",
        "original_statement": "Constitution reduces to additive aggregation, binary pairwise projection, or homogeneous cloning, OR tuple reification eliminates higher-order constraints.",
        "counterexample_theorem": "GRF.B2PossessionAndConstitution.b2_ce112_six_constitution_mechanisms_and_ce63_scope",
        "corrected_theorem": "GRF.B2PossessionAndConstitution.b2_ce112_six_constitution_mechanisms_and_ce63_scope",
        "missing_assumption": "Separating uncoupledThresholdRel, binary gluing, xorTripleAdmissible uniform pairwise marginals, actorStepCat scaffolding, heteroRoles vs homoEvenRoles complementarity, and constraint closure, while keeping CE63 encoding scope.",
        "philosophical_consequence": "Shows heterogeneous role complementarity and contextual organization constitute capacities unavailable to aggregation or cloning.",
    },
    {
        "id": "CE113",
        "phase_ref": "B2.5 / B2.10 #3 (fixed participant across six context outcomes)",
        "original_statement": "A fixed participant rule possesses an intrinsic context-independent relational role (generative, necessary, restrictive, etc.).",
        "counterexample_theorem": "GRF.B2PossessionAndConstitution.b2_ce113_fixed_participant_six_context_outcomes",
        "corrected_theorem": "GRF.B2PossessionAndConstitution.b2_ce113_fixed_participant_six_context_outcomes",
        "missing_assumption": "Holding fixedEdge12 (1 -> 2) and coupleFixed12 fixed across six HostCtx4 environments to separate inert, restrictive, sustaining, generative, necessary, and redundant roles.",
        "philosophical_consequence": "Establishes that a participant's generative or obstructive role is jointly constituted by participant and relational context.",
    },
    {
        "id": "CE114",
        "phase_ref": "B2.10 #10 (independently viable modules conflict vs compatible coupling)",
        "original_statement": "If two modules are independently viable (IsSIW_Recurrent), their composition automatically preserves collective viability.",
        "counterexample_theorem": "GRF.B2PossessionAndConstitution.b2_ce114_independent_viability_conflict_vs_compatible_coupling",
        "corrected_theorem": "GRF.B2PossessionAndConstitution.b2_ce114_independent_viability_conflict_vs_compatible_coupling",
        "missing_assumption": "Constructing viableModA and viableModB whose conflictCoupledAB composition collapses to sink 2 while compatCoupledAB preserves IsSIW_Recurrent.",
        "philosophical_consequence": "Independent capacity possession does not guarantee compositional compatibility without boundary alignment.",
    },
    {
        "id": "CE115",
        "phase_ref": "B2.4 / B2.10 #4 (optional union monotonicity control & capable interference)",
        "original_statement": "Either a strictly less capable participant unconditionally beats a more capable one under pure optional expansion, OR extra autonomous capabilities can never disrupt collective continuation.",
        "counterexample_theorem": "GRF.B2GenerativeInnocenceAndIntelligence.b2_ce115_optional_monotonicity_and_capable_interference_controls",
        "corrected_theorem": "GRF.B2GenerativeInnocenceAndIntelligence.optional_expansion_continuation_monotone",
        "missing_assumption": "Proving HasRecurrentCore is unconditionally monotone under Ops1 subset Ops2 union (and IsSIW_Recurrent preserves under non-erasure), while under dispatchWithPolicy autonomous opt-out opsCapable disrupts IsSIW_Recurrent alongside all 3 adversarial controls.",
        "philosophical_consequence": "Makes generative innocence scientifically non-trivial: advantage arises specifically from avoided preemption/interference rather than bare optional incapacity.",
    },
    {
        "id": "CE116",
        "phase_ref": "B2.7 (distributed organization without central controller)",
        "original_statement": "Coherent continuing informational organization requires a centralized coordinator, OR distributed systems lack local relational organization.",
        "counterexample_theorem": "GRF.B2GenerativeInnocenceAndIntelligence.b2_ce116_distributed_infoorg_without_central_controller",
        "corrected_theorem": "GRF.B2GenerativeInnocenceAndIntelligence.b2_ce116_distributed_infoorg_without_central_controller",
        "missing_assumption": "Constructing 3-node local-neighbor ring distRingStep / distRingOrg achieving IsSIW_Recurrent + IsCoupledInfoOrg paired with MCH 5-cell single-node classification impossibility.",
        "philosophical_consequence": "Separates absence of a central controller from absence of local operational organization while honoring CE50.",
    },
    {
        "id": "CE117",
        "phase_ref": "B2.8 / B2.10 #6,#9 (richer local InfoOrg degrading collective continuation)",
        "original_statement": "Strictly richer local informational organization (more distinguishable coupled outputs) automatically enhances collective generative fitness.",
        "counterexample_theorem": "GRF.B2GenerativeInnocenceAndIntelligence.b2_ce117_local_intelligence_degrading_collective_continuation",
        "corrected_theorem": "GRF.B2GenerativeInnocenceAndIntelligence.b2_ce117_local_intelligence_degrading_collective_continuation",
        "missing_assumption": "Comparing 2-output simpleLocalOrg against 3-output richDestructiveOrg (both IsCoupledInfoOrg) under identical control input .b, preserving intelligence without biological/cognitive restrictions.",
        "philosophical_consequence": "Distinguishes informational organization from relational fitness across coupled participants.",
    },
    {
        "id": "CE118",
        "phase_ref": "B2.6 / B2.10 #8 (cross-scale participatory compounding & collapse split)",
        "original_statement": "Any macro quotient from a Scale-1 constituted organization automatically propagates relational fitness and InfoOrg to Scale 2.",
        "counterexample_theorem": "GRF.B2CrossScaleAndSynthesis.b2_ce118_cross_scale_participatory_compounding_and_collapse_split",
        "corrected_theorem": "GRF.B2CrossScaleAndSynthesis.b2_ce118_cross_scale_participatory_compounding_and_collapse_split",
        "missing_assumption": "Lifting constituted Scale-1 coal01 (neither member viable alone) via pi4to2 to Scale-2 flip2Rel + macroFlipOrg while constant quotient piUnit4 destroys both IsSIW_Recurrent and IsCoupledInfoOrg.",
        "philosophical_consequence": "Extends cross-scale non-collapse requirements (CE89/CE94) to recursively constituted participatory capacities.",
    },
    {
        "id": "CE119",
        "phase_ref": "B2.10 #7 (A2 -> B2 post-formation derivative 110 indispensability)",
        "original_statement": "If a derivative form is absent from primordial food bootstrap, it cannot be indispensable to Scale-2 organizational capacity.",
        "counterexample_theorem": "GRF.B2CrossScaleAndSynthesis.b2_ce119_a2_derivative_110_indispensable_to_scale2_flux_without_primordial_need",
        "corrected_theorem": "GRF.B2CrossScaleAndSynthesis.b2_ce119_a2_derivative_110_indispensable_to_scale2_flux_without_primordial_need",
        "missing_assumption": "Demonstrating on HSD Fig. 3 hsdFullCrs that derivative 110 (7) is absent from all food closures yet stripping 110 from hsdFullOrg2 disables 100% of Scale-2 catalytic support across {r3,r4,r5}.",
        "philosophical_consequence": "Bridges Phase A2 derivative formation directly into Phase B2 post-formation participatory indispensability without reversing origin priority.",
    },
    {
        "id": "CE120",
        "phase_ref": "B2.11 (cross-domain quorum/coalition/autocatalytic correspondence & honest rival bounds)",
        "original_statement": "Cross-domain participatory invariance either conflates distinct dynamical mechanisms or dissolves CE51/CE106 modal and state-augmentation equivalences.",
        "counterexample_theorem": "GRF.B2CrossScaleAndSynthesis.b2_ce120_cross_domain_quorum_catalytic_correspondence_and_honest_bounds",
        "corrected_theorem": "GRF.B2CrossScaleAndSynthesis.b2_ce120_cross_domain_quorum_catalytic_correspondence_and_honest_bounds",
        "missing_assumption": "Unifying Seeley 15-bee quorum, matched-role coal01, and hsdFullCrs under ParticipatorySignature while documenting unmerged kinematics and preserving CE51 & CE106 (W x D + substFirstTransition).",
        "philosophical_consequence": "Establishes structural correspondence across biology, chemistry, and multi-agent dynamics without overclaiming ontological exclusivity.",
    },
    {
        "id": "CE121",
        "phase_ref": "AA8 #1 / AA5 (scoped non-identifiability: same immediate output, divergent solo admissibility)",
        "original_statement": "Immediate assisted Boolean output and next-task label alone suffice to determine subsequent unassisted participation admissibility.",
        "counterexample_theorem": "GRF.PhaseAA.aa8_ce121_same_immediate_output_divergent_later_participation",
        "corrected_theorem": "GRF.PhaseAA.aa8_ce121_same_immediate_output_divergent_later_participation",
        "missing_assumption": "Scoped finite non-identifiability witness (sysScaffold vs sysCrutch); does not model shared model weights, independent competence scoring, or empirical learning.",
        "philosophical_consequence": "Shows immediate observation alone cannot identify later modeled participation; illustrative finite witness, not empirical proof.",
    },
    {
        "id": "CE122",
        "phase_ref": "AA8 #2 / AA3 / AA11 (controller-coupled second-order capture vs benign update)",
        "original_statement": "Genuine second-order reconditioning driven by a probe-coupled intelligent organization (IsCoupledInfoOrg) automatically preserves exit and unassisted IsSIW_Recurrent.",
        "counterexample_theorem": "GRF.PhaseAA.aa8_ce122_second_order_manipulation_diminishes_possibilities",
        "corrected_theorem": "GRF.PhaseAA.aa3_coupled_controller_recond_manipulation_vs_benign",
        "missing_assumption": "Precursor CE122 was an uncoupled conjunction; hardened aa3_coupled_controller_recond_manipulation_vs_benign links ctrl.op mechanically to PartSys.recond via mkControlledPartSys.",
        "philosophical_consequence": "Demonstrates inside a coupled formal interface that probe-coupled second-order intelligence can strip exit and collapse unassisted IsSIW_Recurrent.",
    },
    {
        "id": "CE123",
        "phase_ref": "AA8 #3 / AA3 (output-only lookup vs persistent rule repair on balanced +/- tasks + rivals)",
        "original_statement": "Patching a single seen output generalizes identically on unseen positive/negative inputs to repairing the operative decision rule.",
        "counterexample_theorem": "GRF.PhaseAA.aa8_ce123_output_repair_vs_condition_correction",
        "corrected_theorem": "GRF.PhaseAA.aa3_rule_repair_vs_output_lookup_balanced_tasks",
        "missing_assumption": "Precursor CE123 ignored taskIdx; hardened aa3_rule_repair_vs_output_lookup_balanced_tasks tests balanced +/- parityMatchTruth while preserving both CE20 S x C flattening and fullFiniteTableRival.",
        "philosophical_consequence": "Separates single-entry output repair from operative rule repair on unseen inputs while honestly preserving finite-table and augmented-state rivals.",
    },
    {
        "id": "CE124",
        "phase_ref": "AA8 #6 / AA10 / AA11 (coexistence of recurrent assisted cycle, stagnant solo removal & terminal exit)",
        "original_statement": "Recurrent assisted dynamics entail non-stagnant solo dynamics upon assistant removal, or fitting completion forbids terminal exit vertices.",
        "counterexample_theorem": "GRF.PhaseAA.aa8_ce124_repeated_assisted_success_erodes_independent_capacity",
        "corrected_theorem": "GRF.PhaseAA.aa8_ce124_repeated_assisted_success_erodes_independent_capacity",
        "missing_assumption": "Coexistence illustration of assistedSuccessRel, depRemovedSoloRel, and terminalCompletionRel; does not model pre-assistance competence or causal erosion.",
        "philosophical_consequence": "Distinguishes assisted recurrence, solo removal stagnation, and finite terminal exit without claiming causal erosion from a static witness.",
    },
    {
        "id": "CE125",
        "phase_ref": "AA8 #4 / AA4 (equal-capacity contrast-store role constitution vs flat memory + B2 pruning reuse)",
        "original_statement": "Equal-size flat memory without contrasting observations enables critique equally well, and option-count growth is necessary for IsSIW_Recurrent.",
        "counterexample_theorem": "GRF.PhaseAA.aa8_ce125_compounding_relational_fitness_role_constitution",
        "corrected_theorem": "GRF.PhaseAA.aa4_mechanically_derived_contrast_store_compounding",
        "missing_assumption": "Precursor CE125 branched on enum tags and reversed B2 optional_expansion_can_erase_differentiation; hardened aa4_mechanically_derived_contrast_store_compounding derives canCritiqueFromStore mechanically from fixed 2-slot EvStore with ablation control.",
        "philosophical_consequence": "Provides a mechanically derived equal-capacity finite witness of contrast-enabled continuation, while leaving GRF exclusivity over double-loop learning honestly open.",
    },
    {
        "id": "CE126",
        "phase_ref": "AA8 #5 / AA10 / AA11 (derived shared-filter echo chamber & exact scalar-collapse obstruction)",
        "original_statement": "Locally recurrent dyads remain recurrent under shared blind-spot filtering, and incomparable multidimensional profiles admit an order-preserving-and-reflecting scalar collapse.",
        "counterexample_theorem": "GRF.PhaseAA.aa8_ce126_local_fitting_fails_global_composition_and_echo_chamber",
        "corrected_theorem": "GRF.PhaseAA.aa8_derived_echo_chamber_under_shared_evidence_filter",
        "missing_assumption": "Precursor CE126 stipulated echoChamberComp independently; hardened aa8_derived_echo_chamber_under_shared_evidence_filter derives sink collapse via composeUnderEvidenceFilter, paired with aa10_no_order_preserving_and_reflecting_scalar.",
        "philosophical_consequence": "Separates shared-filter collapse from open-evidence composition and proves exact impossibility of order-preserving-and-reflecting scalar collapse (while permitting explicit tradeoff utilities).",
    },
    {
        "id": "CE127",
        "phase_ref": "AA8 #7 / Phase T (arbitrary-type bijection transport + independent Event-World dual loss)",
        "original_statement": "Relational-fitness predicates fail to transport under bijections, or immediate task-completion observables preserve occurrence-level conflict distinctions.",
        "counterexample_theorem": "GRF.PhaseAA.aa8_ce127_representation_invariance_and_quotient_loss",
        "corrected_theorem": "GRF.PhaseAA.aa8_phase_t_event_history_dual_projection_loss",
        "missing_assumption": "General aa8_siw_recurrent_invariant_under_bijection holds for arbitrary types; CE127 relabeling/constant collapse is supplemented by independent zero-state PartEventWorld dual (evWorldCrutch vs evWorldScaffold).",
        "philosophical_consequence": "Combines exact arbitrary-type bijective invariance with an independent Phase T occurrence/conflict dual showing how immediate-completion observables hide suppressed verification.",
    },
    {
        "id": "CE128",
        "phase_ref": "AA8 #8 (balanced +/- transfer separation vs constant, lookup & near-heuristic baselines)",
        "original_statement": "Constant predictors, seen-key lookup, and single-domain heuristics match a domain-general relational invariant across balanced positive and negative held-out tasks.",
        "counterexample_theorem": "GRF.PhaseAA.aa8_ce128_transferable_development_vs_memory_lookup",
        "corrected_theorem": "GRF.PhaseAA.aa8_balanced_transfer_separates_constant_lookup_heuristic_principle",
        "missing_assumption": "Precursor CE128 tested positive-only inputs (allowing constant true to pass 3/3); hardened aa8_balanced_transfer_separates_constant_lookup_heuristic_principle tests 6 balanced +/- tasks across seen, near, and far domains.",
        "philosophical_consequence": "Separates constant baselines, lookup, and domain-bound heuristics from domain-general inequality rules without claiming empirical human transfer or GRF exclusivity.",
    },
]

UNPROVED_OR_EXTERNAL_ITEMS: List[Dict[str, object]] = [
    {
        "id": "B2_COOK_UNIVERSALITY",
        "description": "Full infinite-tape Turing completeness construction via cyclic-tag glider collisions on Elementary Cellular Automaton Rule 110 (Cook 2004 Theorem 1).",
        "status": "literature_theorem_stage2_mathlib_pending",
        "kernel_verified": False,
        "python_certificate": "experiments/phase_b2_participatory_capacity.py (finite 5-cell periodic Rule 110 truth table + 32-state MCH density sweep)",
        "required_lean_library": "Mathlib v4.36.0 (Computability.TMToPartrec)",
    },
    {
        "id": "B2_VICSEK_THERMO",
        "description": "Continuous thermodynamic-limit flocking phase transition and continuous stochastic angular noise convergence in 2D self-propelled particle models (Vicsek et al. 1995; Couzin et al. 2002).",
        "status": "literature_theorem_stage2_mathlib_pending",
        "kernel_verified": False,
        "python_certificate": "experiments/phase_b2_participatory_capacity.py (finite N=40 deterministic-seed phi(eta) alignment sweep only)",
        "required_lean_library": "Mathlib v4.36.0 (Probability.Distributions, Analysis.Trigonometric)",
    },
    {
        "id": "A2_TURING_PDE",
        "description": "Continuous reaction-diffusion PDE Sobolev / nonlinear bifurcation existence for Turing morphogenesis and Prigogine Brusselator limit cycles beyond finite 2x2 Jacobian linearization.",
        "status": "literature_theorem_stage2_mathlib_pending",
        "kernel_verified": False,
        "python_certificate": "experiments/phase_a2_derivative_participation.py (discrete 2x2 Turing linearization & Brusselator algebraic inequality)",
        "required_lean_library": "Mathlib v4.36.0 (Analysis.Calculus.FDeriv, MeasureTheory.Function.Sobolev)",
    },
    {
        "id": "A2_GB_BIFURC",
        "description": "Thermodynamic-limit mean-field pair approximation bifurcation analysis for Gross-Blasius adaptive coevolutionary SIS / opinion networks beyond finite 3-bit transition core.",
        "status": "literature_theorem_stage2_mathlib_pending",
        "kernel_verified": False,
        "python_certificate": "experiments/phase_a2_derivative_participation.py (finite adaptive vs frozen topology comparison)",
        "required_lean_library": "Mathlib v4.36.0 (Probability.MarkovChain, Analysis.ODE.PicardLindelof)",
    },
    {
        "id": "E2.1-E2.2",
        "description": "Exposed dual face dimension mismatches on 4D Bidisk (2 != 3 in R^5) and 8D minimal tensor L2 min L2 (6 != 5 in R^9) across GL(n, R).",
        "status": "python_verified_stage2_mathlib_pending",
        "kernel_verified": False,
        "python_certificate": "experiments/phase_e_rca_reduction.py, experiments/phase_f_audit_and_quotients.py",
        "required_lean_library": "Mathlib v4.36.0 (Analysis.Convex.Exposed, LinearAlgebra.Matrix)",
    },
    {
        "id": "C1",
        "description": "Certified (AQ \\ Q_2) cap IC_inf^{A->B} rational point P_{AQ-IC} with directional KL contraction factor <= 0.999596 < 1.",
        "status": "python_verified_stage2_mathlib_pending",
        "kernel_verified": False,
        "python_certificate": "experiments/aq_ic_certificate.json, experiments/verify_aq_ic_certificate.py",
        "required_lean_library": "Mathlib v4.36.0 (Analysis.SpecialFunctions.Log.Basic)",
    },
    {
        "id": "H3_open",
        "description": "Full 175-class (4,4,2) Bell-facet proof for GW_2^sim(4,4,2) and m >= 6 threshold beyond LP solver bounds.",
        "status": "open_conjecture",
        "kernel_verified": False,
        "python_certificate": "experiments/phase_h_threshold_staircase.py",
        "required_lean_library": "Open mathematical problem (unproved everywhere)",
    },
    {
        "id": "Y_CM_KZ",
        "description": "Continuous Sobolev H^1 action-minimization existence (Chenciner-Montgomery 2000) and interval-arithmetic KAM/CAP stability (Kapela-Zgliczynski 2003) of the Newtonian figure-eight orbit.",
        "status": "literature_theorem_stage2_mathlib_pending",
        "kernel_verified": False,
        "python_certificate": "experiments/phase_y_collective_constitution.py (numerical trajectory reproduction only)",
        "required_lean_library": "Mathlib v4.36.0 (Analysis.Calculus.Variational, MeasureTheory.Function.LpSpace)",
    },
    {
        "id": "Y_EF_CONT",
        "description": "Continuous 3-body Schrodinger hyperspherical R^{-2} effective potential and transcendental Efimov eigenvalue tower E_n ~ exp(-2*pi*n/s_0).",
        "status": "literature_theorem_stage2_mathlib_pending",
        "kernel_verified": False,
        "python_certificate": "experiments/phase_y_collective_constitution.py (exact finite-model & transcendental bisection)",
        "required_lean_library": "Mathlib v4.36.0 (Analysis.SpecialFunctions.Trigonometric, Analysis.InnerProductSpace.Spectrum)",
    },
    {
        "id": "Z_MTB_EXPLOSIVE",
        "description": "Continuous nonlinear ODE bifurcation analysis of explosive higher-order Kuramoto synchronization on weighted simplicial complexes (Millan-Torres-Bianconi 2020).",
        "status": "literature_theorem_stage2_mathlib_pending",
        "kernel_verified": False,
        "python_certificate": "experiments/phase_z_integrated_ontology.py (discrete Hodge L1=3I vs hollow C_3 & finite solenoidal relaxation)",
        "required_lean_library": "Mathlib v4.36.0 (Analysis.ODE.Gronwall, Analysis.SpecialFunctions.Trigonometric)",
    },
    {
        "id": "Z_HOWARD_DISTILL",
        "description": "Full stabilizer-polytope facet classification for general odd-prime qudits (Howard et al. 2014 Theorem 1) and open general sufficiency of bound magic-state distillability.",
        "status": "open_conjecture",
        "kernel_verified": False,
        "python_certificate": "experiments/phase_z_integrated_ontology.py (exact 1-qutrit Z[omega] 12-stabilizer vs Strange witness)",
        "required_lean_library": "Mathlib v4.36.0 + open quantum-information distillability conjecture",
    },
    {
        "id": "X_BP_SEMI_ALG",
        "description": "Full continuous real semialgebraic Tarski-Seidenberg projection and symmetric monoidal functoriality Dynam -> SemiAlgRel for mass-action polynomial vector fields (Baez-Pollard 2017 Theorem 23).",
        "status": "literature_theorem_stage2_mathlib_pending",
        "kernel_verified": False,
        "python_certificate": "experiments/phase_x_multiscale_hardening.py (discrete integer stoichiometry & black-box loss checks)",
        "required_lean_library": "Mathlib v4.36.0 (RingTheory.Polynomial, ModelTheory / Semialgebraic Tarski-Seidenberg)",
    },
]


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and string literals."""
    out: List[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def scan_forbidden_tokens() -> Dict[str, object]:
    """Scan all `.lean` source files under `lean/` (excluding `.lake/`) for forbidden tokens."""
    lean_files = sorted(
        p for p in LEAN_ROOT.rglob("*.lean") if ".lake" not in p.parts
    )
    assert lean_files, "No .lean files found under lean/"
    violations: List[Dict[str, object]] = []
    checked_files: List[str] = []
    for path in lean_files:
        rel = str(path.relative_to(LEAN_ROOT))
        checked_files.append(rel)
        stripped = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(stripped.splitlines(), start=1):
            for m in FORBIDDEN_PATTERN.finditer(line):
                violations.append(
                    {"file": rel, "line": lineno, "token": m.group(1), "context": line.strip()}
                )
    if violations:
        raise RuntimeError(f"Forbidden Lean tokens detected: {violations}")
    return {"files_checked": len(checked_files), "files": checked_files}


def classify_axioms(axioms: List[str]) -> str:
    ax_set = set(axioms)
    unknown = ax_set - STANDARD_AXIOMS
    if unknown:
        raise RuntimeError(f"Non-standard or forbidden axioms detected: {sorted(unknown)}")
    if not ax_set:
        return "pure_constructive_0_axioms"
    if "Classical.choice" not in ax_set:
        return "intuitionistic_quotient_no_choice"
    return "classical_choice"


def run_cmd(cmd: List[str]) -> str:
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    proc = subprocess.run(
        cmd,
        cwd=LEAN_ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command {' '.join(cmd)} failed (exit {proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc.stdout + "\n" + proc.stderr


def parse_axiom_output(output: str, expected_count: int) -> List[Dict[str, object]]:
    records: List[Dict[str, object]] = []
    pattern = re.compile(
        r"'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        re.MULTILINE | re.DOTALL,
    )
    for m in pattern.finditer(output):
        name = m.group(1)
        ax_body = m.group(2)
        axs = [] if ax_body is None else [a.strip() for a in ax_body.split(",") if a.strip()]
        records.append(
            {
                "theorem": name,
                "axioms": axs,
                "category": classify_axioms(axs),
            }
        )
    if len(records) != expected_count:
        raise RuntimeError(
            f"Expected {expected_count} `#print axioms` records, parsed {len(records)}:\n{output}"
        )
    return records


def module_sha256_map() -> Dict[str, str]:
    hashes: Dict[str, str] = {}
    for p in sorted(LEAN_ROOT.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        rel = str(p.relative_to(LEAN_ROOT)).replace("\\", "/")
        mod_name = rel[:-5].replace("/", ".")
        hashes[mod_name] = hashlib.sha256(p.read_bytes()).hexdigest()
    return hashes


def decl_role_tag(name: str, decl_kind: str) -> str:
    ce_names = {str(r["counterexample_theorem"]) for r in REFUTED_ORIGINALS}
    corr_names = {str(r["corrected_theorem"]) for r in REFUTED_ORIGINALS}
    if name in ce_names:
        return "counterexample"
    if name in corr_names:
        return "corrected_theorem"
    return decl_kind


def build_dependency_registry(raw_dep_output: str, mod_hashes: Dict[str, str]) -> Dict[str, object]:
    raw_nodes: Dict[str, Dict[str, object]] = {}
    for line in raw_dep_output.splitlines():
        s = line.strip()
        if not s.startswith("DEP_JSON: "):
            continue
        rec = json.loads(s[len("DEP_JSON: "):])
        axs = rec["axioms"]
        cat = classify_axioms(axs)
        name = rec["name"]
        raw_nodes[name] = {
            "name": name,
            "decl_kind": rec["decl_kind"],
            "role": decl_role_tag(name, rec["decl_kind"]),
            "status": "kernel_verified",
            "kernel_verified": True,
            "direct_grf_deps": sorted(rec["direct_grf_deps"]),
            "axioms": sorted(axs),
            "axiom_category": cat,
        }

    assert raw_nodes, "No DEP_JSON declarations extracted from DependencyExport.lean!"

    # Verify every dependency target resolves and compute transitive deps + reverse dependents
    for name, node in raw_nodes.items():
        for dep in node["direct_grf_deps"]:  # type: ignore[attr-defined]
            if dep not in raw_nodes:
                raise RuntimeError(f"Missing dependency target {dep} referenced by {name}")

    reverse_direct: Dict[str, List[str]] = {k: [] for k in raw_nodes}
    for name, node in raw_nodes.items():
        for dep in node["direct_grf_deps"]:  # type: ignore[attr-defined]
            reverse_direct[dep].append(name)

    def bfs(start: str, adj_fn) -> List[str]:
        seen: Set[str] = {start}
        stack = list(adj_fn(start))
        out: Set[str] = set()
        while stack:
            cur = stack.pop()
            if cur in out:
                continue
            out.add(cur)
            if cur not in seen:
                seen.add(cur)
                stack.extend(adj_fn(cur))
        return sorted(out)

    nodes_list: List[Dict[str, object]] = []
    for name in sorted(raw_nodes):
        node = raw_nodes[name]
        trans_deps = bfs(name, lambda u: raw_nodes[u]["direct_grf_deps"])
        rev_all = bfs(name, lambda u: reverse_direct[u])
        parts = name.split(".")
        mod = ".".join(parts[:2]) if len(parts) >= 2 else parts[0]
        mod_hash = mod_hashes.get(mod, "")
        nodes_list.append(
            {
                **node,
                "module": mod,
                "module_sha256": mod_hash,
                "transitive_grf_deps": trans_deps,
                "direct_reverse_dependents": sorted(reverse_direct[name]),
                "transitive_reverse_dependents": rev_all,
            }
        )

    thm_count = sum(1 for n in nodes_list if n["decl_kind"] == "theorem")
    return {
        "lean_toolchain": (LEAN_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "total_kernel_declarations": len(nodes_list),
        "total_kernel_theorems": thm_count,
        "refuted_originals": REFUTED_ORIGINALS,
        "unproved_or_external_items": UNPROVED_OR_EXTERNAL_ITEMS,
        "nodes": nodes_list,
    }


def query_impact(target_name: str) -> None:
    if not REGISTRY_OUT.exists():
        raise FileNotFoundError(f"Missing {REGISTRY_OUT}; run audit_lean.py without --impact first.")
    reg = json.loads(REGISTRY_OUT.read_text(encoding="utf-8"))
    by_name = {n["name"]: n for n in reg["nodes"]}
    if target_name not in by_name:
        raise KeyError(f"Unknown Lean declaration: {target_name}")
    node = by_name[target_name]
    rev_all = node["transitive_reverse_dependents"]
    rev_theorems = [r for r in rev_all if by_name[r]["decl_kind"] == "theorem"]
    print(f"Reverification impact for `{target_name}` ({node['decl_kind']}, status={node['status']}):")
    print(f"  Direct reverse dependents ({len(node['direct_reverse_dependents'])}): {node['direct_reverse_dependents']}")
    print(f"  Transitive downstream declarations triggered ({len(rev_all)}), theorems ({len(rev_theorems)}):")
    for t in rev_theorems:
        print(f"    - {t} [{by_name[t]['axiom_category']}]")


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit GRF Lean 4 proofs & dependency registry.")
    parser.add_argument("--impact", type=str, default=None, help="Print downstream theorems impacted by editing a declaration.")
    args = parser.parse_args()

    if args.impact:
        query_impact(args.impact)
        return

    scan_meta = scan_forbidden_tokens()
    run_cmd(["lake", "build"])
    audit_src = (LEAN_ROOT / "GRF" / "AxiomAudit.lean").read_text(encoding="utf-8")
    expected_count = len(
        re.findall(r"^\s*#print\s+axioms\s+", strip_lean_comments_and_strings(audit_src), re.MULTILINE)
    )
    audit_output = run_cmd(["lake", "env", "lean", "GRF/AxiomAudit.lean"])
    theorems = parse_axiom_output(audit_output, expected_count)

    counts: Dict[str, int] = {
        "pure_constructive_0_axioms": 0,
        "intuitionistic_quotient_no_choice": 0,
        "classical_choice": 0,
    }
    for rec in theorems:
        counts[str(rec["category"])] += 1

    axiom_payload = {
        "lean_toolchain": (LEAN_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "forbidden_tokens_checked": ["sorry", "admit", "axiom", "opaque", "constant"],
        "forbidden_token_violations": 0,
        "files_checked": scan_meta["files_checked"],
        "files": scan_meta["files"],
        "theorem_count": len(theorems),
        "category_counts": counts,
        "theorems": theorems,
    }
    AUDIT_OUT.write_text(json.dumps(axiom_payload, indent=2) + "\n", encoding="utf-8")

    dep_output = run_cmd(["lake", "env", "lean", "GRF/DependencyExport.lean"])
    registry_payload = build_dependency_registry(dep_output, module_sha256_map())
    REGISTRY_OUT.write_text(json.dumps(registry_payload, indent=2) + "\n", encoding="utf-8")

    print(f"Lean 4 audit PASSED -> {AUDIT_OUT.name}, {REGISTRY_OUT.name}")
    print(
        f"  {scan_meta['files_checked']} files clean (0 sorry/admit/axiom/opaque/constant); "
        f"{len(theorems)} audited theorems: {counts}"
    )
    print(
        f"  Dependency registry: {registry_payload['total_kernel_declarations']} declarations "
        f"({registry_payload['total_kernel_theorems']} theorems), "
        f"{len(REFUTED_ORIGINALS)} formal refutations (CE1-CE{len(REFUTED_ORIGINALS)}), "
        f"{len(UNPROVED_OR_EXTERNAL_ITEMS)} non-kernel pending/open items cleanly isolated"
    )


if __name__ == "__main__":
    main()
