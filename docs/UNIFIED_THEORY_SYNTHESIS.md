# Unified Theoretical Synthesis: Generative Relational Fitness and Invariant Ontology

**Date:** `2026-12-29`  
**Repository:** `got2bjoe/generative-relational-fitness` (`main`)  
**Verified Formal Baseline:** `StratifiedLawTransformationAndMemory` (Pass 10) — **121** Core Lean 4 files clean (`-DwarningAsError=true`, `0` `sorry`/`admit`/`axiom`/`opaque`/`constant`), **585** audited theorems (`316` pure `0`-axiom, `266` intuitionistic no-choice, `3` legacy `Classical.choice`), **3,254** declarations (**1,076** theorems), **127** formal refutations (`CE1–CE127`), **13** isolated non-kernel pending/open items.  
**Related Technical Reports:** [`docs/PHASE_UNIFIED_CORE_REPORT.md`](PHASE_UNIFIED_CORE_REPORT.md) · [`docs/GRF_ONTOLOGICAL_AND_EMPIRICAL_SYNTHESIS.md`](GRF_ONTOLOGICAL_AND_EMPIRICAL_SYNTHESIS.md) · [`docs/RESEARCH_MAP.md`](RESEARCH_MAP.md) · [`docs/THEOREM_AND_COUNTEREXAMPLE_REGISTRY.md`](THEOREM_AND_COUNTEREXAMPLE_REGISTRY.md)

---

## 1. Executive Statement of the Unified Theory

A repository containing hundreds of valid theorems is not yet a unified theory. This synthesis states — concisely and without defending predetermined philosophical expectations — what the **Generative Relational Fitness (GRF)** and **Invariant Ontology** investigation collectively establishes.

At the center of the unified formal core stands a single primitive relation:

```lean
structure ParticipatoryCore (P : Type) where
  comp : P → P → P → Prop
```

Read in plain terms: **`comp a b c`** means *participant `a` and participant `b` join together to bring about or constitute `c`*. No separate labels for "form," "polarity," "clock," or "rule" are added at the ground level.

Under that single starting point, the verified mathematics paints a clear, disciplined picture of relational reality — **completeness without closure**:

1. **Consequential difference requires selectivity:** A world where everything combines indiscriminately with everything erases all distinction. Structure exists only where some combinations hold and others do not.
2. **Formed things participate back in what comes next:** What arises through composition is not merely a passive byproduct. Constituted derivatives can open new paths, block old ones, serve as object-level working rules, and even become participants at higher orders — where *how* something was formed can matter beyond its surface output.
3. **No single flat representation can encode all of its own subsets:** By a Cantor diagonal argument, any single-level relational model is provably incomplete if asked to represent *every* subset of its own domain as an internal affordance or rule. This is a **representational limitation on flat self-encoding**, not a claim that reality itself must possess a universal ontological hierarchy. Stratification (`Event C`, `IterCarrier`/`IterCore`, `StratifiedCore`) is a rigorous mathematical instrument for tracking higher-order constraints without contradiction.
4. **Qualitative relational fit does not substitute for quantitative law or empirical discovery:** The single primitive unifies admissibility, differentiation, bootstrap barriers, derivative constitution, obstruction, and cross-scale structural matching. It does **not** deduce quantitative conservation laws, nor does pure logic decide which real natural systems occupy which structural regime.
5. **The mathematics refuses to enforce a single absolute hierarchy:** Both the core framework and full relational viability (`IsSIW_Strong`) operate cleanly under strict one-way hierarchy, symmetric non-hierarchical reciprocity, and context-flipping relative fundamentality.

Where the mathematics refined or corrected our starting philosophy, this document states those revisions plainly.

---

## 2. What Is Mathematically Necessary (Universal Laws)

Every result in this section is proved over **arbitrary types `{P : Type}`** — it holds for *every* `ParticipatoryCore`, finite or infinite, regardless of substrate.

| # | Universal Law | Plain-English Meaning | Exact Module & Theorem |
| :---: | --- | --- | --- |
| 1 | **Selectivity Is Mandatory** | Contextual equivalence (`CtxEq`) is always an equivalence relation and is always congruent in both input slots. If `comp` is completely unselective (`∀ a b c, comp a b c`), all consequential difference collapses to zero. | `UnifiedParticipatoryCore.ctxEq_equiv_and_unselective_collapse`; `UnifiedCoreTheory.ctxEq_input_congruence_universal` |
| 2 | **Universal Bootstrap Barriers** | An outcome `x` is unreachable from a starting set `Base` **if and only if** some compositionally closed boundary traps `Base` without `x`. Every finite generation depth obeys the same barrier. | `UnifiedParticipatoryCore.comp_bootstrap_barrier_iff`; `UnifiedCoreTheory.genStep_recursive_monotonicity_barrier_and_equivariance` |
| 3 | **Determinism Condition for Extensional Interfaces & Quotients** | A deterministic extensional algebra of derived interfaces exists **if and only if** every input pair produces outcomes with identical future behavior. Once one pair yields two distinguishable outcomes, no plain function `f : P → P → P` can capture `comp` up to contextual equivalence. | `RecursiveConstitutionAndInvariance.extensional_interface_algebra_iff_unique_outcome_mod_ctxEq`; `UnifiedCoreTheory.nondeterministic_core_forbids_functional_quotient_factorization` |
| 4 | **Cantor Diagonal Limit on Flat Closure** | No single flat level `ParticipatoryCore P` can internally encode every subset `S : P → Prop` as an internal affordance profile or diagonal self-action `RuleOf`. Complete self-containment at one level is impossible. | `RecursiveConstitutionAndInvariance.cantor_diagonal_forbids_flat_self_complete_constraint_closure` |
| 5 | **Bijection-Free, Two-Level, Multi-Scale & Full-Trace Invariance** | Structure-preserving maps lift functorially through the event tower and compose across two-level `StratCoreHom` (preserving meta-law generation, level-0 generation, and `IsSIW_Strong` under constituted laws). Failing `StepBisimN n` rules out full bisimulation. `MultiScaleChain` preserves `IsSIW_Strong`; `TrackedChain` transports a chosen `DiffWitness`; and 1-step `ExactContrastBisim` *automatically* preserves every `(n + 1)`-step `DiffWitnessN` and every nonempty full intermediate `TraceDiff`. | `RecursiveConstitutionAndInvariance.recursive_tower_functorial_lifting`; `MultiScaleRecursiveFitness.multiScaleChain_preserves_siw_strong_recursively`; `ProvisionalMemoryAndTraceInvariance.exactContrastBisim_preserves_all_nonempty_trace_differentiations`; `StratifiedLawTransformationAndMemory.stratCoreHom_transfers_siw_strong_under_constituted_laws` |
| 6 | **Hitting-Cut Elimination, Conservation Dichotomy & Cross-Scale Conservation Transfer** | Over proof-relevant derivation trees (`GenTree`), a cut hitting every derivation eliminates all cut-free derivations. Externally attached additive conservation induces divisibility barriers; bounded *strict* valuations forbid `IsSIW_Strong`, while *balanced* valuations permit it. Right-total value-preserving bisimulations transfer balanced/strict conservation, ceilings, and quantitative differences across scales. | `UnifiedParticipatoryCore.hitting_cut_eliminates_all_derivation_trees`; `CrossScaleFitnessAndConservation.bounded_strict_conservation_forbids_siw_strong`; `MultiScaleRecursiveFitness.balanced_conservation_permits_bounded_siw_strong`; `ProvisionalMemoryAndTraceInvariance.val_preserving_bisim_transfers_conservation_and_quantitative_contrast` |
| 7 | **3-Role Exact Quotient, Law-Invariant Forgetting (`StratCtxEq`) & Provisional Memory** | Higher-order history cores factor through endpoints **iff** they ignore derivation differences. Fixed-law `FullCtxEq` characterizes forgetting across all environments; law-invariant `StratCtxEq` characterizes forgetting across *all meta-generated laws* and environments. A constituted law can split globally `FullCtxEq` participants (`lawSplitStrat`), yet `LayeredMem` (`summary` + `prov`) recovers every distinction losslessly. | `ThreeRoleQuotientAndExactInvariance.fullQuot_exact_reconstruction_without_choice`; `ProvisionalMemoryAndTraceInvariance.safe_permanent_forgetting_iff_global_fullCtxEq`; `ProvisionalMemoryAndTraceInvariance.layered_memory_refines_without_loss_under_expansion`; `StratifiedLawTransformationAndMemory.law_invariant_forgetting_iff_stratCtxEq`; `StratifiedLawTransformationAndMemory.global_fullCtxEq_under_m0_split_by_constituted_law_m2_yet_recovered_by_layered_mem` |

Additionally, `UnifiedRelationalObstruction.obstruction_monotone_under_constraint_refinement` establishes universally that tightening local constraints never removes a global obstruction, and `RecursiveConstitutionAndInvariance.endogenous_interface_refinement_and_separation` proves `CtxEq` always refines the coarser affordance-only interface equivalence `IfaceEquiv`.

---

## 3. What Is Shown to Be Possible, Not Forced (Model-Specific Phenomena)

A mature theory must separate **laws that always hold** from **phenomena realized in specific models**. The following are machine-verified constructive possibilities — **not** universal inevitabilities:

- **Indispensable derivative substance:** A newly constituted element `2` (absent from `Base`) can be strictly necessary to generate `3`, so removing `2` eliminates all paths to `3` (`UnifiedParticipatoryCore.derivative_substance_indispensable_without_primordial_need`).
- **Intelligence ordering separated from wisdom:** A deterministic selector consistent with `comp` can trace an ordered chain straight into a dead end, failing `IsSIW_Strong`, while a selective toggle satisfies it (`UnifiedParticipatoryCore.intelligence_ordering_separated_from_wisdom_in_core`).
- **Contextual polarity without internal mutation:** One unchanged element `d = 2` can unlock `IsSIW_Strong` in one environment while enabling a dead-end trap in another (`UnifiedParticipatoryCore.endogenous_contextual_polarity_and_generative_innocence`).
- **Simultaneous superadditive and subadditive novelty:** One composition can create a brand-new affordance while forbidding an old shared partner (`UnifiedParticipatoryCore.compositional_superadditive_and_subadditive_novelty`).
- **Clock-free endogenous rule transformation:** A constituted derivative can unlock previously inadmissible transitions with no external clock (`endogenous_riverbed_rewrites_operative_law_without_clock`), index object-level rules outside the entire positive relational algebra of base rules (`endogenous_rule_constitution_escapes_base_rule_algebra`), and create `IsSIW_Strong` at second order (`second_order_endogenous_rule_transformation_creates_siw_strong`).
- **Pathologies of growth and depth:** Endogenous constitution can also self-lock into a dead end (`endogenous_composition_can_self_lock_pathology`), and `IsSIW_Strong` can oscillate across depth (`False → True → False` in `depthOscCore` once a flooding element wipes out contrast: `genStep_siw_strong_not_automatically_invariant`).
- **Local-to-global obstruction & interior black-box vulnerability:** Every local context can be satisfiable with zero global section (`local_to_global_obstruction_derived_from_comp`), and two cores with identical external reachability can diverge completely under an interior cut (`identical_external_behavior_divergent_interior_perturbation`, addressing Baez & Pollard 2017).
- **Provenance sensitivity at higher order:** Two distinct constituted events sharing the exact same surface outcome (`twinCore`) can be distinguished by a higher-order core over `Event C` that cannot factor through outcomes alone (`provenance_sensitive_higher_order_participation_breaks_outcome_extensionality`).
- **Cross-scale non-bijective correspondence, alignment failure & tracked contrast:** A 1-step match can fail at depth 2 (`cyc2Core` vs. `stop2Core`); bare `StepBisim` collapses `cyc2Core` into `unitLoopCore`; unaligned valid `AlignedFitStep` links collapse the composed image onto a dead self-loop (`unaligned_fitBisim_chaining_can_lose_siw_strong`); valid existential `IsSIW_Strong` preservation via `mod2Fn` can still erase a specific contrast `(0, 2, 1)` (`existential_siw_preservation_can_erase_specific_contrast`); whereas a 3-scale `TrackedChain` (`cyc8Core → cyc4Core → cyc2Core`) preserves the exact same parity contrast `(0, 1, 1)` intact across all scales (`three_scale_chain_tracks_same_parity_contrast`).
- **Selective partial history forgetting, 2-role vs. 3-role quotients & dynamic splitting:** In `histCoreMid`, swap order is forgettable while route is not (`partial_history_forgetting_strictly_between_free_and_endpoint`); on `roleSplitCore`, 2-role `CtxEq` hallucinates outcome `2` where 3-role `FullCtxEq` stays exact (`two_role_ctxEq_hallucinates_outcome_where_three_role_fullCtxEq_is_exact`); on `splitProbeCore`, constituting derivative probe `2` splits previously indistinguishable `3` and `4`, while cutting `2` collapses them back (`endogenous_constitution_splits_and_cut_collapses_equivalence`).
- **Depth-0 compression under multi-step invariance:** `compressRel` (`Fin 3`) compresses distinct nodes `0 ≠ 2` onto `0 : Fin 2` in `cyc2Rel` while preserving *every* `(n + 1)`-step differentiation for all `n : Nat` (`exactContrastBisim_allows_depth_zero_compression`).
- **Endogenous derived interface creation:** Without any pre-supplied `PortProfile`, derivative `2` (`0 + 1 ⇝ 2`) in `ifaceGenCore` acquires a brand-new `LeftIface` affordance `4` absent from `0`, `1`, their union, and their intersection (`endogenous_composition_creates_novel_derived_interface`).
- **Disjoint derivation histories diverging under an interior cut:** On `coreRedundant`, two distinct `GenTree` derivations of the same endpoint `4` (`0+1⇝2⇝4` vs. `0+1⇝3⇝4`) diverge completely when interior node `2` is cut (`disjoint_derivation_histories_diverge_under_interior_cut`).
- **Ontological regime neutrality & uniform invariants:** Distinct models cleanly realize strict asymmetric hierarchy (`hierCore`, `hierViableCore`), symmetric non-hierarchical reciprocity (`recipCore`, `symViableCore` with an environment-preserving swap symmetry), and context-reversing relative fundamentality (`relFundCore`), while all four universal core laws hold identically across every regime (`participatory_core_neutral_across_ontological_regimes`, `relational_fitness_does_not_force_single_ontological_primacy`, `universal_invariants_hold_across_all_ontological_regimes`).

---

## 4. Four Philosophical Revisions Forced by the Mathematics

Treating the original GRF propositions as **testable working hypotheses** rather than conclusions to defend yields four substantive revisions:

1. **No universal absolute primacy or fixed ontological hierarchy.**  
   Early formulations often read as though one principle or directional hierarchy must universally stand beneath everything else. Theorems 9–10 of `RecursiveConstitutionAndInvariance.lean` (extending Phases W and Z) prove that neither `ParticipatoryCore` nor `IsSIW_Strong` forces universal hierarchy *or* universal non-hierarchy. **Revision:** Claims about what is "fundamental" must always be indexed to a specific relational regime and context — hierarchy, reciprocity, and context-reversing dependence are all formally coherent.

2. **Novelty, endogenous growth, and self-modification do not guarantee wisdom.**  
   Generating new elements, expanding rule envelopes, or rewriting active rules does not automatically preserve viability. Both `selfLockCore` and `depthOscCore` prove that endogenous activity can trap or flood a system and destroy consequential contrast. **Revision:** Relational fitness (`IsSIW_Strong`) is an *active, conditional constraint*, not an automatic dividend of becoming or complexity.

3. **No single flat representation is self-complete (representational limit, not ontological dogma).**  
   Cantor diagonalization (`cantor_diagonal_forbids_flat_self_complete_constraint_closure`) proves that no single-level core can internally encode *all* subsets of its own domain as affordances or rules. **Important qualification:** This establishes a **representational limitation on flat self-encoding**, *not* that reality itself must possess a universal ontological hierarchy or stratified structure. Mathematical stratification (`Event C`, `IterCarrier`/`IterCore`, `StratifiedCore`) is a rigorous representational instrument for modeling higher-order constraints without contradiction.

4. **Substance is derivative yet constitutively active — and origin can remain operative.**  
   The earlier tension between "process-only" and "substance-only" accounts resolves into a stricter finding: derivative forms are neither inert epiphenomena nor self-sufficient absolutes. They reshape subsequent constraints (`riverbedCore`, `RuleOf`), and when multiple distinct histories produce the same outcome (`twinCore`), higher-order participation can remain sensitive to *how* the form was constituted — refining any overly flat extensional picture of identity.

---

## 5. Architecture of Unification — What Derives From `comp` vs. Independent Postulates

| Layer | Structures Covered | Relationship to `ParticipatoryCore` (`comp`) | Additional Principles Required |
| --- | --- | --- | --- |
| **Core Qualitative Ontology** | `CtxEq`, `FullCtxEq`, `EnvCtxEq`, `StratCtxEq`, `LayeredMem`, `IfaceEquiv`, `Aff`, `Step`, `ReachStep`, `PathTrace`, `TraceDiff`, `Gen`, `GenStep`, `GenTree`, `IsDerivative`, `IsCompClosed`, `IsSIW_Strong`, `Event` towers, `CoreBisim`/`StepBisim`/`FitBisim`/`MultiScaleChain`/`TrackedChain`/`ExactContrastBisim`/`StratCoreHom`, `freeHistCore`, `HistQuot`, `FullQuot`, `Enables`, `SatisfiesCoreInvariants` | **Directly derived** from `comp : P → P → P → Prop` alone (`78` choice-free theorems across `10` modules). | Carrier `P : Type`, initial/cut/environment predicates (`Base`, `Env`, `Cut`), and (for stratification) level-0 indexing `StratifiedCore`. |
| **Unified Earlier GRF Structures** | `GRFSpace` (`Q1`), Phase C2 `PortProfile` / `Fits` / `contract` / `ValidTerm`, `LocalCoverSystem` (`CE37`, `CE40`, `CE44`, `CE46`) | **Genuinely embedded / derived:** homogeneous `ParticipatoryCore P ≃ GRFSpace P P` equivalence explicitly distinguished from two-sorted `GRFSpace W P → ParticipatoryCore (W ⊕ P)` embedding; `portProfileCore` derives `Fits` and `contract`; `coreToLocalCover` derives local-to-global obstruction. | Projecting C2 derivations onto `PortProfile` intentionally forgets channel provenance when two channels produce equal profiles (`C2_NON_EXTENSIONAL_COMPOSITION` remains open). |
| **Quantitative & Physical Conservation** | Additive marginal conservation (`CE15`), divisibility barriers & bounded strictly increasing valuations (Pass 4 Thms 6–7), stoichiometric flux conservation (*E. coli* `43/53 = 81.1%` of synthetic-lethal pairs), quantum/Tsirelson correlation bounds (`Phase O/P/Y`) | **NOT derived from `comp` alone**, though Pass 4 proves how externally attached quantitative conservation induces exact qualitative bootstrap barriers and viability ceilings. | Independent quantitative, conservation, metric, or positivity postulates (e.g., Archimedean counting, additive balance, or `NPA`/quantum bounds). |
| **Normative & Applied Wisdom (`D2`)** | Supplied obligations, moral patiency, harm/benefit vectors, accountability, contestable governance | **Intentionally modular.** Descriptive relational fitness alone does not determine supplied normative obligations (`d2_t1`, `d2_t2`). | Explicitly supplied normative constraints and anti-self-certifying governance rules (`D2AppliedWisdomAndMoralParticipation.lean`). |
| **Empirical Natural Systems** | BiGG `e_coli_core` metabolism (`pep_c` bootstrap ladder `1/16 → 4/16 → 16/16`, `49.10×` GPR 2-cut enrichment); Web of Life `M_PL_001` & `M_PL_044` (`F1 = 1.000` minimal cuts) | **Illustrative empirical alignment** (model-vs-model FBA on metabolism; structural cuts on ecological webs). | Independent wet-lab experimental validation (e.g., Keio knockout survival) remains outside the current formal baseline. |

---

## 6. Preserved Negative Results & Open Frontiers

The unified theory deliberately preserves its boundaries, open problems, and negative findings:

1. **`C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN:** The exact interface-algebra iff (`extensional_interface_algebra_iff_unique_outcome_mod_ctxEq`), functional-quotient impossibility (`nondeterministic_core_forbids_functional_quotient_factorization`), provenance-sensitive higher-order separation (`twinCore`), history-irreducibility iff (`history_irreducibility_iff_ctxEq_on_derivations`), and disjoint-history cut divergence (`disjoint_derivation_histories_diverge_under_interior_cut`) sharpen exactly when constitutive history matters — without prematurely closing the registry item.
2. **Qualifying cross-scale `IsSIW_Strong` transfer (completed in Pass 4):** The `StepBisim → IsSIW_Strong` bridge is now closed cleanly (`stepBisim_alone_can_collapse_siw_strong`, `fitBisim_universally_preserves_siw_strong`, and `cyc4_to_cyc2_realizes_nonbijective_fitBisim`). The remaining frontier is applying `StepBisimN` and `FitBisim` to discover real invariants across natural domains.
3. **Metaphysical fork (Static Platonism):** As established in `FoundationalOntologicalInvariants.lean` Theorem 3, pure logic alone cannot refute static Platonism absent actualized consequential differentiation.
4. **Object-level vs. meta-level rewriting:** `UnifiedCoreTheory` Theorems 4–5 rewrite *object-level* rules `RuleOf C r` while ambient `comp` stays fixed; `StratifiedCore` lifts rule generation to a meta-level core, stopping at a stratified hierarchy rather than an inconsistent flat self-modifying `comp`.
5. **Isolated non-kernel items (`13`):** All `13` pending/Stage-2 Mathlib analytical targets (`Y_CM_KZ`, `Y_EF_CONT`, `E2.1–E2.2`, `C1`, etc.) and `3` legacy `Classical.choice` theorems remain cleanly separated from the choice-free core.
6. **Cross-domain empirical discovery frontier:** Mathematics tells us what is logically necessary and which regimes are consistent. It does **not** tell us which actual natural systems in physics, chemistry, biology, ecology, or human institutions instantiate hierarchical, reciprocal, contextual, or provenance-sensitive regimes — nor which recursive invariants actually persist across real-world scales. That is the next scientific frontier.

---

## 7. Reproducibility & Public Verification Record

### Unified Participatory Core Commit Lineage (`main`)
- **`eddfb97d922b5f8918e34e22bd0896ee763dbf16`** — Pass 1: [`lean/GRF/UnifiedParticipatoryCore.lean`](../lean/GRF/UnifiedParticipatoryCore.lean) (`14` choice-free theorems; `112` files, `521` audited theorems)
- **`2f52433234dd7ac8e44e6fe6b10ba6417c6372a0`** — Pass 2: [`lean/GRF/UnifiedCoreTheory.lean`](../lean/GRF/UnifiedCoreTheory.lean) (`10` choice-free theorems; `113` files, `531` audited theorems)
- **`460f9bdc3d2ec691c5c8694106406daeae43cfa5`** — Pass 3: [`lean/GRF/RecursiveConstitutionAndInvariance.lean`](../lean/GRF/RecursiveConstitutionAndInvariance.lean) (`10` choice-free theorems; `114` files, `541` audited theorems)
- **`349a39b1746cd44f0575e3e88966b94f1aae4c03`** — Pass 4: [`lean/GRF/CrossScaleFitnessAndConservation.lean`](../lean/GRF/CrossScaleFitnessAndConservation.lean) (`8` choice-free theorems; `115` files, `549` audited theorems)
- **`04dc81a22e02fca8a717d47bd4cc93284058f9a9`** — Pass 5: [`lean/GRF/MultiScaleRecursiveFitness.lean`](../lean/GRF/MultiScaleRecursiveFitness.lean) (`6` choice-free theorems; `116` files, `555` audited theorems)
- **`f7be90686111364d17221e51de8520ef036a1a98`** — Pass 6: [`lean/GRF/TrackedInvarianceAndMinimalHistory.lean`](../lean/GRF/TrackedInvarianceAndMinimalHistory.lean) (`6` choice-free theorems; `117` files, `561` audited theorems)
- **`3326caf4dd33ba67106e51a39b97eae0c1a31fc1`** — Pass 7: [`lean/GRF/ThreeRoleQuotientAndExactInvariance.lean`](../lean/GRF/ThreeRoleQuotientAndExactInvariance.lean) (`6` choice-free theorems; `118` files, `567` audited theorems)
- **`f85ecd51c4ab7f775071137bdf7f05fb715afa8f`** — Pass 8: [`lean/GRF/DynamicSplittingAndMultiStepInvariance.lean`](../lean/GRF/DynamicSplittingAndMultiStepInvariance.lean) (`6` choice-free theorems; `119` files, `573` audited theorems)
- **`5b1c923669742aed7089a84a6c43aff0dab82ff2`** — Pass 9: [`lean/GRF/ProvisionalMemoryAndTraceInvariance.lean`](../lean/GRF/ProvisionalMemoryAndTraceInvariance.lean) (`6` pure zero-axiom theorems; `120` files, `579` audited theorems)
- **`Pass 10` (current baseline)** — [`lean/GRF/StratifiedLawTransformationAndMemory.lean`](../lean/GRF/StratifiedLawTransformationAndMemory.lean) (`6` pure zero-axiom theorems; `121` files, `585` audited theorems)

### Full Repository Verification (`python3 lean/scripts/audit_lean.py`)
- **Files clean:** `121` (`0` `sorry`/`admit`/`axiom`/`opaque`/`constant`, `-DwarningAsError=true`)
- **Audited theorems:** `585` (`pure_constructive_0_axioms`: `316`, `intuitionistic_quotient_no_choice`: `266`, `classical_choice`: `3`)
- **Dependency registry:** `3,254` declarations (`1,076` theorems), `127` formal refutations (`CE1–CE127`), `13` non-kernel pending/open items cleanly isolated
- **Axiom & dependency manifests:** [`lean/axiom_audit.json`](../lean/axiom_audit.json) · [`lean/dependency_registry.json`](../lean/dependency_registry.json)
- **Empirical scripts & outputs:** [`experiments/grf_empirical_natural_systems.py`](../experiments/grf_empirical_natural_systems.py) · [`experiments/grf_empirical_results.json`](../experiments/grf_empirical_results.json)

### Closing Note

What began as a philosophical proposal about wisdom, process, and relational fitting has matured into a disciplined, machine-verified foundational framework — narrower in some claims than initially imagined, sharper and more honest in every boundary it draws, and openly structured so that other researchers can test, challenge, extend, or revise it across real domains.
