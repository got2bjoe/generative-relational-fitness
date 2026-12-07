/-
  GRF/AxiomAudit.lean

  Exhaustive kernel axiom inspection across all exported GRF theorems.
  Parsed automatically by `lean/scripts/audit_lean.py`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF

-- Foundations
#print axioms GRF.Foundations.terminal_consequential_not_wise
#print axioms GRF.Foundations.simple_toggle_is_intelligence

-- Fiber Factorization (Phases J1 & K1)
#print axioms GRF.FiberFactorization.fiber_factorization_quot
#print axioms GRF.FiberFactorization.fiber_factorization_surjective
#print axioms GRF.FiberFactorization.split_fiber_no_factor
#print axioms GRF.FiberFactorization.atomic_bijection_factors
#print axioms GRF.FiberFactorization.two_two_split_witness
#print axioms GRF.FiberFactorization.chu_4x4_separating

-- Redundant Supports (Phases J3 & K2)
#print axioms GRF.RedundantSupports.hitting_set_implies_no_minimal_support
#print axioms GRF.RedundantSupports.core_singleton_collapses
#print axioms GRF.RedundantSupports.non_core_deletion_survives
#print axioms GRF.RedundantSupports.k1_k2_closed_and_core
#print axioms GRF.RedundantSupports.exact_minimal_supports_k1_k2
#print axioms GRF.RedundantSupports.naive_dep_all_false_positive_on_a1
#print axioms GRF.RedundantSupports.evaluative_bystander_v_unabsorbed

-- Open Hierarchy & Limits (Phases K3 & K4)
#print axioms GRF.OpenHierarchyAndLimits.no_inj_fin_gt
#print axioms GRF.OpenHierarchyAndLimits.nat_lt_two_pow_succ
#print axioms GRF.OpenHierarchyAndLimits.open_doubling_beats_all_finite_r3
#print axioms GRF.OpenHierarchyAndLimits.open_doubling_tight_log2_bound
#print axioms GRF.OpenHierarchyAndLimits.r3_minimal_overflow_stages_checked
#print axioms GRF.OpenHierarchyAndLimits.bi_interpretability_symmetric
#print axioms GRF.OpenHierarchyAndLimits.empty_rel_aut_invariant
#print axioms GRF.OpenHierarchyAndLimits.total_rel_aut_invariant
#print axioms GRF.OpenHierarchyAndLimits.cycle4_breaks_s4_symmetry
#print axioms GRF.OpenHierarchyAndLimits.static_coherence_zero_becoming

-- Informational Organization (Phase L)
#print axioms GRF.InformationalOrganization.l1_xor_pair_hom
#print axioms GRF.InformationalOrganization.l1_z6_hom
#print axioms GRF.InformationalOrganization.l1_spurious_split_inert
#print axioms GRF.InformationalOrganization.l2_strong_partial_congruence_quot
#print axioms GRF.InformationalOrganization.l2_case_a_xor_congruent
#print axioms GRF.InformationalOrganization.l2_case_a_mid_probe_splits
#print axioms GRF.InformationalOrganization.l2_case_b_decoupled_zero_cross
#print axioms GRF.InformationalOrganization.l2_case_c_lossy_not_congruent
#print axioms GRF.InformationalOrganization.l2_case_d_partial_domain_break
#print axioms GRF.InformationalOrganization.l2_four_levels_distinct_all_intelligent
#print axioms GRF.InformationalOrganization.l2_destructive_self_regenerator
#print axioms GRF.InformationalOrganization.l3_uniform_out_degree_two
#print axioms GRF.InformationalOrganization.l3_unlabeled_fin6_fixed_point
#print axioms GRF.InformationalOrganization.l4_three_way_biinterpretability
#print axioms GRF.InformationalOrganization.l4_triad_independence

-- Bell & Ghostworld Audit (Phases A–H)
#print axioms GRF.BellAndGhostworldAudit.chsh_local_bound_le_two
#print axioms GRF.BellAndGhostworldAudit.boxworld_ssd_linear_obstruction
#print axioms GRF.BellAndGhostworldAudit.z_int_symmetric_and_free_zeros
#print axioms GRF.BellAndGhostworldAudit.z_int_cholesky_exact_identity
#print axioms GRF.BellAndGhostworldAudit.quad_z_eq_sum_squares
#print axioms GRF.BellAndGhostworldAudit.theorem_g1_1_z_int_strict_pd
#print axioms GRF.BellAndGhostworldAudit.theorem_g1_1_negative_trace
#print axioms GRF.BellAndGhostworldAudit.theorem_h5_1_directed_underdetermination

-- Counterexample-Driven Refutations & Corrected Theorems
#print axioms GRF.CounterexampleAudit.ce1_infinite_enabling_no_minimal_support
#print axioms GRF.CounterexampleAudit.ce2_nonsurjective_factorization_fails
#print axioms GRF.CounterexampleAudit.ce3_weak_partial_congruence_insufficient
#print axioms GRF.CounterexampleAudit.ce4_forward_only_bisimulation_collapses
#print axioms GRF.CounterexampleAudit.ce5_one_sided_retraction_breaks_dual_symmetry
#print axioms GRF.CounterexampleAudit.k4_1_full_bi_interpretability_dual_symmetry

-- Phase M1: Constitutive Priority
#print axioms GRF.ConstitutivePriority.m1_karoubi_identity_emergence
#print axioms GRF.ConstitutivePriority.m1_ce6_non_idempotent_fails_identity_role
#print axioms GRF.ConstitutivePriority.m1_pointfree_closed_fixed_points
#print axioms GRF.ConstitutivePriority.m1_pointfree_concrete_three_context
#print axioms GRF.ConstitutivePriority.m1_empty_participation_no_identities

-- Phase M2: Organization of Organization
#print axioms GRF.OrganizationOfOrganization.m2_fixed_rule_bounded_two_classes
#print axioms GRF.OrganizationOfOrganization.m2_endogenous_constraint_transformation
#print axioms GRF.OrganizationOfOrganization.constructive_pigeonhole_fin
#print axioms GRF.OrganizationOfOrganization.m2_ce7_finite_closed_endogenous_must_cycle
#print axioms GRF.OrganizationOfOrganization.m2_open_carrier_unbounded_novelty

-- Phase M3: Single-Occurrence Projections & Predicate Separations
#print axioms GRF.WisdomLogosPolarity.m3_empty_G_collapses_both_poles
#print axioms GRF.WisdomLogosPolarity.m3_total_G_collapses_articulation
#print axioms GRF.WisdomLogosPolarity.m3_articulation_requires_selective_G
#print axioms GRF.WisdomLogosPolarity.m3_ce8_articulation_not_equivalent_to_organization
#print axioms GRF.WisdomLogosPolarity.m3_articulation_does_not_imply_further_becoming
#print axioms GRF.WisdomLogosPolarity.m3_triad_co_instantiated_without_hierarchy

-- Phase M4: Foundational Invariance
#print axioms GRF.FoundationalInvariance.m4_full_triad_transport_invariance
#print axioms GRF.FoundationalInvariance.m4_ce9_representational_equiv_not_ontological_uniqueness
#print axioms GRF.FoundationalInvariance.m4_lossy_coarse_graining_breaks_articulation

-- Phase N1: Constitutive Differentiation
#print axioms GRF.ConstitutiveDifferentiation.n1_quotient_is_already_separated
#print axioms GRF.ConstitutiveDifferentiation.n1_subsingleton_zero_differentiation
#print axioms GRF.ConstitutiveDifferentiation.n1_trivial_relation_zero_differentiation
#print axioms GRF.ConstitutiveDifferentiation.n1_ce10_weak_discernibility_without_automorphism_individuation

-- Phase N2: Relational Nonseparability
#print axioms GRF.RelationalNonseparability.n2_separable_iff_rectangular
#print axioms GRF.RelationalNonseparability.n2_nonseparability_iso_invariant
#print axioms GRF.RelationalNonseparability.n2_ce11_cut_relative_nonseparability_r_diag
#print axioms GRF.RelationalNonseparability.n2_absolute_nonseparability_r_nand

-- Phase N3: Constitutive Dependence
#print axioms GRF.ConstitutiveDependence.n3_nonseparable_entails_mutual_differentiation
#print axioms GRF.ConstitutiveDependence.n3_differentiation_does_not_entail_nonseparability
#print axioms GRF.ConstitutiveDependence.n3_diff_without_nontrivial_organization
#print axioms GRF.ConstitutiveDependence.n3_ce12_fitness_vs_organization_underdetermined_on_closed_system

-- Phase N4: Foundational Explanatory Power & Limits
#print axioms GRF.ExplanatoryPowerLimits.n4_info_probe_presupposes_selective_compatibility
#print axioms GRF.ExplanatoryPowerLimits.n4_law_alone_underdetermines_continuation

-- Phase O1: Atemporal Compositional Extension
#print axioms GRF.CompositionalExtension.o1_copy_extension_threshold_lower_bound
#print axioms GRF.CompositionalExtension.o1_bfw_single_copy_consistent
#print axioms GRF.CompositionalExtension.o1_bfw_cross_copy_grandfather_paradox
#print axioms GRF.CompositionalExtension.o1_bfw_cross_copy_bootstrap_paradox
#print axioms GRF.CompositionalExtension.o1_fixed_dag_survives_all_cross_talk

-- Phase O2: Physical Discrimination & Bell Monogamy
#print axioms GRF.PhysicalDiscrimination.o2_sym_bob_ext_exact_identities
#print axioms GRF.PhysicalDiscrimination.o2_ce13_symmetric_bob_extension_forces_chsh_le_two
#print axioms GRF.PhysicalDiscrimination.o2_quantum_tsirelson_and_pr_exclude_sym_bob_ext

-- Phase O3: Explanatory Necessity & Quantitative Prerequisites
#print axioms GRF.ExplanatoryNecessity.o3_ce14_qualitative_fitness_admits_pr_box
#print axioms GRF.ExplanatoryNecessity.o3_ce15_boolean_fitness_blind_to_nrh_obstruction
#print axioms GRF.ExplanatoryNecessity.o3_qualitative_fitness_requires_independent_quantitative_premises
