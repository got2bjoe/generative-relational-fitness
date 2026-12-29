# Phase E2 Technical Report — Internal Polarity of Derivative Substance & Generative Innocence

**Date:** `2026-12-29`  
**Toolchain:** `leanprover/lean4:v4.36.0` (`-DwarningAsError=true`)  
**Lean Module:** [`lean/GRF/E2InternalPolarityAndGenerativeInnocence.lean`](../lean/GRF/E2InternalPolarityAndGenerativeInnocence.lean) (`15` audited theorems; `0` `Classical.choice`, `0` `sorry`, `0` custom axioms)  
**Shared Dependency:** [`lean/GRF/ProcessDiscoveryFoundations.lean`](../lean/GRF/ProcessDiscoveryFoundations.lean)

---

## 1. Scope & Motivation

Phase E2 extends `A2` (`CE97`–`CE100`), `B2` (`CE111`–`CE120`), and `C2` (`CE121`–`CE127`) along two foundational axes without imposing artificial binaries or re-deriving prior results:

1. **Nonexclusive, context-dependent internal polarity:** Can one derivative determination simultaneously enable one scope, obstruct another, and leave a third unresolved within a single encounter?
2. **Generative innocence vs. capture and distortion:** What structural conditions separate aligned generative participation from possessive capture and contextual distortion, and how do counterfactual necessity, horizon inversion, and descriptive repair behave?

## 2. Formal Results (`e2_t1`–`e2_t15`)

| Theorem | Summary | Axioms |
| --- | --- | --- |
| `e2_t1_single_point_exclusivity_vs_cross_scope_coexistence` | Single `(d, c, s)` enabling vs. obstructing are exclusive, yet cross-scope enabling, obstructing, and open-unresolved coexist inside one `(d, c)` encounter. | `[propext]` |
| `e2_t2_no_exclusive_binary_or_context_binary_classifier` | Neither intrinsic (`D → Bool`) nor context-indexed (`D → Ctx → Bool`) binary tags faithfully represent `HasMixedOrientation`. | `[propext]` |
| `e2_t3_no_universal_involution_or_sign_bijection` | Polarity-swapping involutions preserve mixed coexistence; asymmetric orientation spaces (`2` enabling, `1` obstructing) admit no sign-swapping bijection. | `[propext]` |
| `e2_t4_context_shift_and_underdetermination` | One unlabelled derivative shifts across enabling, obstructing, mixed, and open contexts; identical `h ≤ 1` behavior diverges at `h = 2`. | `[propext]` |
| `e2_t5_foundational_reciprocity_non_reducible_to_derivative_orientation` | Generalizes `CE79`: no relation-preserving bijection links serial symmetric irreflexive reciprocity to any derivative relation with an inert element or asymmetric edge. | `[]` |
| `e2_t6_necessity_antitone_in_alternatives_and_non_absolute` | Counterfactual necessity is antitone in available alternatives (`Alt₁ ⊆ Alt₂ → Nec Alt₂ → Nec Alt₁`) and flips when alternatives expand. | `[propext]` |
| `e2_t7_reconditioning_recovers_fitting_without_mutating_derivative` | Context reconditioning restores enabling across all scopes without mutating `d`. | `[propext]` |
| `e2_t8_horizon_inversion_local_amplification_erodes_reproduction` | High-extraction derivative enables at `h = 1` yet exhausts its substrate at `h = 2` (`.allObstructed`), while a moderate derivative persists. | `[propext]` |
| `e2_t9_generative_participation_disjoint_from_possession_and_distortion` | General disjointness of `IsGenerativeParticipation` from both `IsPossessiveCapture` and `IsContextualDistortion`. | `[]` |
| `e2_t10_five_participation_conditions_mutually_independent` | All five alignment conditions (`allowsIndependentAccess`, `respectsFittingBoundary`, `respectsProcessOpenness`, `preservesBranches`, `sustainsReproduction`) are mutually independent. | `[]` |
| `e2_t11_single_innocent_derivative_admits_all_three_couplings` | One fixed derivative satisfies `IsGenerativelyInnocent` while admitting aligned participation, possessive capture, and both isolation distortions, with reconditioning back to alignment. | `[]` |
| `e2_t12_pole_isolation_yields_flood_or_stasis_distortion` | Fitting-boundary isolation (`gFlood`) destroys selectivity; process-openness isolation (`gStasis`) destroys non-stagnant change; aligned coupling preserves both. | `[]` |
| `e2_t13_branch_quotient_preserves_open_innocence_vs_lossy_erasure` | Reuses `GRF.ProcessDiscovery.branch_quotient_forbids_promoting_openPartial_to_closedUnique`, contrasted with a weak `ForwardBranchPreserves` quotient erasing an `unresolved` sibling. | `[propext]` |
| `e2_t14_descriptive_repair_independent_of_accountability_and_prior_harm` | Identical descriptive repair traces carry distinct supplied accountability/restitution records (separating descriptive E2 from normative D2). | `[]` |
| `e2_t15_irreversible_lockin_separates_constitutional_potential_from_reachability` | An aligned coupling can exist while strict reachability-based `IsGenerativelyInnocent` fails under an absorbing possessive lock-in. | `[]` |

## 3. Scope & Open Limitations

- Formalizes structural separations and countermodels over abstract finite/general types; it does not establish a universal invariant binary/algebraic law for internal polarity (explicitly preserved as underdetermined).
- Empirical grounding in concrete physical, ecological, or institutional systems remains open.
- Normative accountability, moral patiency, and contestable evaluator governance are treated separately in [`docs/PHASE_D2_REPORT.md`](PHASE_D2_REPORT.md).
