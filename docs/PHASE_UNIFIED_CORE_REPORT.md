# Unified Participatory Core — Technical Report

**Date:** `2026-12-29`  
**Repository:** `got2bjoe/generative-relational-fitness` (`main`)  
**Module:** [`lean/GRF/UnifiedParticipatoryCore.lean`](../lean/GRF/UnifiedParticipatoryCore.lean) (`ZERO` extra fields; imports only `GRF.FormalHardening`)  
**Toolchain:** Lean 4 `v4.36.0` (`-DwarningAsError=true`, `0` `sorry`/`admit`/`axiom`/`opaque`/`constant`)  
**Audit Status:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **112** Lean files clean *(up from 111)*
- **521** audited theorems *(exact `+14` from 507)*:
  - `pure_constructive_0_axioms`: **271** (`+6`)
  - `intuitionistic_quotient_no_choice`: **247** (`+8`)
  - `classical_choice`: **3** *(unchanged — all 14 unified-core theorems are 100% choice-free)*
- **Dependency registry:** **3,050** declarations (**975** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits (zero Hebrew, Living Calculus, `LC-*`, Hermes, or theological/scriptural terms).

---

## 1. Governing Design Invariant (Anti-Cheating Rule)

Previously, public GRF verified separate mathematical structures across phases (`PortProfile` in `C2`, `OrientationField` in `E2`, `WisdomProfile` in `F2`, `LocalCoverSystem` in `UnifiedRelationalObstruction`, `EndoConfig` in `EndogenousConstraintRewriting`). The single authorized unification phase derives **all** of these core GRF phenomena strictly from **one primitive structure**:

```lean
structure ParticipatoryCore (P : Type) where
  comp : P → P → P → Prop
```

Zero extra fields, zero `hasForm : Bool`, zero `Orientation` enum, zero external `Nat` clock, and zero separate `Rule` field.

---

## 2. Research Charter Pre-Phase Gate (6/6)

1. **Proposition Alignment:** Derives differentiation (`CtxEq`), ordering (`sel` consistent with `comp`), and fitting/viability (`IsSIW_Strong (Step C Env)`) inside one ternary participation structure.
2. **Separation Fidelity:** Keeps admissibility (`Aff`), consequentiality (`CtxEq`), ordering (`sel`), and generative reconditioning (`Gen`, `addEnv`, `GenStep`) strictly distinct (Theorems 1, 4, 7, 8).
3. **Rival Separation:** Confronts Baez & Pollard (2017) open-network black-boxing directly (Theorem 12: identical external reachability, opposite collapse under interior node removal) and Hordijk–Steel–Dittrich (2018) bootstrap barriers (Theorems 2–3).
4. **Imported Assumptions:** Only a carrier type `P : Type`, one ternary relation `comp : P → P → P → Prop`, and (for generation/cuts) initial/removed subsets `Base, Env, Cut : P → Prop`. Static Platonism remains unrefuted by pure logic alone (see `FoundationalOntologicalInvariants.lean` Theorem 3).
5. **Preservation & Truthfulness:** Zero existing theorems altered; `Living Calculus` remains suspended; private repo untouched; all `13` open/Stage-2 items stay cleanly isolated (`C2_NON_EXTENSIONAL_COMPOSITION` remains **open**).
6. **Ontological Contribution:** Demonstrates that **relational fitting and process constitute derivative substance, which actively participates back in enabling further becoming** — inside one minimal structure rather than stapled-together records.

---

## 3. Exact Theorem & Axiom Table (`14` Choice-Free Theorems)

| # | Theorem | Axioms | What It Derives From `comp` Alone |
| :---: | --- | --- | --- |
| 1 | `ctxEq_equiv_and_unselective_collapse` | `[]` | `CtxEq C` is an equivalence relation over arbitrary `{P : Type}`; unselective `comp` erases all differentiation. |
| 2 | `comp_bootstrap_barrier_iff` | `[]` | Universal `{P : Type}` bootstrap barrier: `¬ Gen C Base x` iff a compositionally closed set above `Base` excludes `x`. |
| 3 | `derivative_substance_indispensable_without_primordial_need` | `['propext']` | Derivative `2` (`0 + 1 ⇝ 2`) is indispensable for constituting `3` (`2 + 1 ⇝ 3`); removing `2` eliminates all generation of `3`. |
| 4 | `intelligence_ordering_separated_from_wisdom_in_core` | `['propext']` | Deterministic selector `sel` consistent with `comp` produces an ordered dead-end failing `IsSIW_Strong`, contrasted with selective `viableCore`. |
| 5 | `endogenous_contextual_polarity_and_generative_innocence` | `['propext']` | One unmutated element `d = 2` enables `IsSIW_Strong` in `addEnv Env₁ d` while admitting a dead-end trap transition under `Env₂`. |
| 6 | `compositional_superadditive_and_subadditive_novelty` | `['propext']` | One composition `0 + 1 ⇝ 2` simultaneously creates a brand-new affordance (`3`) and forbids an old shared partner (`4`). |
| 7 | `endogenous_riverbed_rewrites_operative_law_without_clock` | `[]` | In `riverbedCore`, `1 → 3` is inadmissible from `Base`; composing `0 + 1 ⇝ 2` constitutes derivative `2`, and adjoining `2` unlocks `1 → 3` with zero external clock. |
| 8 | `unbounded_endogenous_novelty_escapes_finite_rule_envelope` | `['propext']` | At every depth `n`, `n + 1 → n + 2` is inadmissible under `GenStep n` yet admissible under `GenStep (n + 1)`, escaping every finite static cap `K`. |
| 9 | `endogenous_composition_can_self_lock_pathology` | `[]` | Honest boundary: derivative environments can also enable an absorbing self-lock (`1 → 1`) failing `IsSIW_Strong`. |
| 10 | `local_to_global_obstruction_derived_from_comp` | `['propext', 'Quot.sound']` | Every individual context admits a compatible partner, yet no single global `g` fits both simultaneously. |
| 11 | `hitting_cut_eliminates_all_derivation_trees` | `[]` | Universal `{P : Type}` hitting-cut elimination over proof-relevant `GenTree`. |
| 12 | `identical_external_behavior_divergent_interior_perturbation` | `['propext']` | `coreFragile` and `coreRedundant` have identical `Base` and external reachability on `Ext = {4}`, yet removing interior node `2` collapses `coreFragile` while `coreRedundant` survives (Baez–Pollard black-box rival). |
| 13 | `coreHom_transfers_generation_and_siw_across_non_isomorphic_substrates` | `['propext', 'Quot.sound']` | Universal `CoreHom` transfer of `Gen` and non-collapsing `IsSIW_Strong`, paired with constructive `Fin 4 ↛ Fin 3`. |
| 14 | `proof_relevant_genTree_vs_extensional_collapse` | `[]` | Two distinct `GenTree` derivations (`tr1 ≠ tr2`) constitute the same extensional element `2`, while `Prop`-level `Gen` proofs collapse identically — exposing why `C2_NON_EXTENSIONAL_COMPOSITION` remains open for extensional quotients lacking provenance. |

---

## 4. Honest Remaining Boundaries

1. **Finite witnesses vs. continuous dynamics:** While Theorems 1, 2, 11, 13, and 8 hold over arbitrary/infinite carriers (`{P : Type}` / `Nat`), the concrete polarity, novelty, obstruction, and black-box vulnerability witnesses operate on finite discrete `Fin n` carriers.
2. **`C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN:** Theorem 14 sharpens why proof-relevant provenance (`Type`) separates derivation history whereas `Prop`/element quotients erase it.
3. **Metaphysical fork & empirical validation:** Pure logic does not refute static Platonism without actualized consequential differentiation; independent wet-lab validation remains intentionally deferred; the `13` isolated Stage-2 Mathlib/open items and `3` legacy `Classical.choice` theorems remain unchanged.

---

## 5. Second Pass — `UnifiedCoreTheory.lean` (`+10` Choice-Free Theorems)

**Module:** [`lean/GRF/UnifiedCoreTheory.lean`](../lean/GRF/UnifiedCoreTheory.lean)  
**Updated Audit Status:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **113** Lean files clean *(up from 112)*
- **531** audited theorems *(exact `+10` from 521)*:
  - `pure_constructive_0_axioms`: **278** (`+7`)
  - `intuitionistic_quotient_no_choice`: **250** (`+3`)
  - `classical_choice`: **3** *(unchanged — all 24 Unified Participatory Core theorems are 100% choice-free)*
- **Dependency registry:** **3,080** declarations (**990** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits (`SECULAR_SCAN_CLEAN`).

This second pass directly answers three foundational questions raised after `UnifiedParticipatoryCore.lean` (`eddfb97`): (1) genuinely deriving earlier GRF structures rather than only building analogous examples, (2) constituting new operative rules endogenously rather than only growing a fixed-rule envelope, and (3) establishing recursive structural invariance — while sharpening the `C2_NON_EXTENSIONAL_COMPOSITION` boundary.

| # | Theorem | Axioms | What It Establishes |
| :---: | --- | --- | --- |
| 1 | `coreToGRFSpace_equiv_and_twoSorted_embedding` | `['propext']` | Distinguishes **representational equivalence** (`ParticipatoryCore P ≃ GRFSpace P P`, `Admissible ↔ Aff`) from a **genuine two-sorted embedding** `twoSortedToCore : GRFSpace W P → ParticipatoryCore (W ⊕ P)` preserving `Fit`, `Admissible`, `CompFit`, and `CtxEq → ObsEquiv`. |
| 2 | `portProfileCore_derives_c2_fits_and_contraction` | `[]` | Derives Phase C2 modal fitting (`Fits ↔ Aff`), single-step `contract`, and `ValidTerm` interface generation inside `portProfileCore k` (noting projection forgets channel provenance when two channels produce equal profiles). |
| 3 | `coreToLocalCover_derives_obstruction_schema` | `['propext', 'Quot.sound']` | Derives `LocalCoverSystem` local satisfiability and global sections directly from per-context and simultaneous `Aff` compatibility, instantiating directly to `obstructCore`. |
| 4 | `endogenous_rule_constitution_escapes_base_rule_algebra` | `[]` | Constituted derivative `2` (`0 + 1 ⇝ 2`) indexes object-level rule `RuleOf ruleGenCore 2` containing `2 → 3`, strictly outside `R0`, `R1`, union, intersection, `R0 ∘ R1`, `R1 ∘ R0`, and the entire positive relational algebra `BaseRuleAlg R0 R1`. |
| 5 | `second_order_endogenous_rule_transformation_creates_siw_strong` | `[]` | Neither base rules `0`, `1` nor first-order derivative rule `2` satisfies `IsSIW_Strong`, yet second-order derivative `3` (`2 + 2 ⇝ 3`) indexes an object-level toggle `0 ↔ 1` satisfying `IsSIW_Strong`. |
| 6 | `invHomComp_preserves_invariance_conditions_recursively` | `['propext', 'Quot.sound']` | Universal `{P1 P2 P3 : Type}` composition closure of `InvCoreHom`, preserving `stepReflects`, `nonCollapsing`, `Gen`, and `IsSIW_Strong` inductively along arbitrary finite chains. |
| 7 | `genStep_recursive_monotonicity_barrier_and_equivariance` | `[]` | Universal across arbitrary `{P1 P2 : Type}` and all depths `n : Nat`: `GenStep` monotonicity, soundness into `Gen`, bootstrap barriers from any `IsCompClosed` set, and `CoreHom` equivariance. |
| 8 | `genStep_siw_strong_not_automatically_invariant` | `[]` | Honest countermodel on `Fin 5` (`depthOscCore`): `IsSIW_Strong` oscillates `False` (`n = 0`) → `True` (`n = 1`) → `False` (`n = 2`) when constituted flooder `2` destroys contrast. |
| 9 | `ctxEq_input_congruence_universal` | `[]` | Universal `{P : Type}` proof that `comp` is always extensional in both input slots modulo `CtxEq`. |
| 10 | `nondeterministic_core_forbids_functional_quotient_factorization` | `[]` | Universal `{P : Type}` impossibility: whenever `(a, b)` yields two `CtxEq`-distinguishable outcomes `c1, c2`, no function `f : P → P → P` characterizes `C.comp` modulo `CtxEq` (witnessed explicitly on `Fin 3` `nondetCore`). |

### Honest Limits of the Second Pass

1. **Object-level rules vs. meta-level `comp`:** Theorems 4–5 establish genuine endogenous constitution and second-order transformation of **object-level** operative rules `RuleOf C r := fun x y => C.comp x r y`, while the ambient ternary meta-relation `comp` remains fixed. A self-modifying meta-relation would require a different (higher-order or stratified) mathematical foundation.
2. **Representational equivalence vs. derivation:** Theorem 1 explicitly distinguishes the definitional equivalence on `W = P` from genuine embedding of distinct carriers `W ⊕ P`; Theorems 2–3 derive C2 fitting/contraction and `LocalCoverSystem` obstruction directly from `comp`, without yet collapsing every specialized Mathlib/Stage-2 module into `ParticipatoryCore`.
3. **Depth invariance is conditional, not automatic:** Theorem 8 proves `IsSIW_Strong` is **not** preserved automatically across generation depth; preservation requires explicit non-flooding / morphism conditions (Theorems 6–7).
4. **`C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN:** Theorems 9–10 sharpen the exact boundary — input slots are always `CtxEq`-congruent, while nondeterministic open-fiber outcomes forbid functional quotient factorization modulo `CtxEq`.

---

## 6. Third Pass — `RecursiveConstitutionAndInvariance.lean` (`+10` Choice-Free Theorems)

**Module:** [`lean/GRF/RecursiveConstitutionAndInvariance.lean`](../lean/GRF/RecursiveConstitutionAndInvariance.lean)  
**Updated Audit Status:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **114** Lean files clean *(up from 113)*
- **541** audited theorems *(exact `+10` from 531)*:
  - `pure_constructive_0_axioms`: **286** (`+8`)
  - `intuitionistic_quotient_no_choice`: **252** (`+2`)
  - `classical_choice`: **3** *(unchanged — all 34 Unified Participatory Core theorems are 100% choice-free)*
- **Dependency registry:** **3,141** declarations (**1,011** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits (`SECULAR_SCAN_CLEAN`).

This third pass investigates three deeper scientific frontiers: (1) endogenous constitution of interfaces and constraints (instead of importing pre-supplied port profiles), (2) recursive higher-order participation and cross-scale structural isomorphism discovery (not just verification of supplied maps), and (3) epistemic neutrality across ontological regimes (testing original assumptions as revisable working hypotheses).

| # | Theorem | Axioms | What It Establishes |
| :---: | --- | --- | --- |
| 1 | `endogenous_interface_refinement_and_separation` | `[]` | Universal `{P : Type}` proof that `CtxEq` refines `IfaceEquiv` (both equivalence relations), with `ifaceSplitCore` proving the refinement is strictly proper (identical left/right affordances can yield distinct outcomes). |
| 2 | `extensional_interface_algebra_iff_unique_outcome_mod_ctxEq` | `[]` | Exact choice-free characterization on arbitrary `{P : Type}`: a deterministic extensional interface algebra (`HasExtensionalInterfaceLaw C`) exists **iff** `comp` yields unique outcomes modulo left-continuation equivalence. |
| 3 | `cantor_diagonal_forbids_flat_self_complete_constraint_closure` | `[]` | Universal Cantor diagonal boundary: no single-level `ParticipatoryCore P` can internally represent every subset `S : P → Prop` as an affordance profile or diagonal self-action `RuleOf`. |
| 4 | `recursive_tower_functorial_lifting` | `[]` | Constructs the universe-clean event tower (`IterCarrier`/`IterCore` via `Event C`) where constituted events become participants in higher-order composition, proving `eventHom` and `iterCoreHom n` preserve identity and composition pointwise at every level `n : Nat`. |
| 5 | `provenance_sensitive_higher_order_participation_breaks_outcome_extensionality` | `[]` | Universal `{P : Type}` theorem + `twinCore` witness: whenever two distinct constituted events share the same outcome `out`, a higher-order core on `Event C` can distinguish them in a way that cannot factor through outcomes alone. |
| 6 | `stratified_meta_rule_refinement_overcomes_fixed_level0` | `[]` | Universal barrier-escape theorem + concrete `stratWitness`: meta-level composition inside `StratifiedCore` generates rule `m1` whose level-0 core escapes a `IsCompClosed` barrier binding `m0`. |
| 7 | `cross_scale_bisim_composition_and_discovery_filter` | `[]` | Universal `{P1 P2 P3 : Type}` composition of `CoreBisim` and `StepBisim`, bijection-free preservation of `GenStep n` and `Gen`, antitonicity of finite-depth `StepBisimN`, and proof that failing `StepBisimN n` rigorously rules out any full `StepBisim`. |
| 8 | `accidental_local_similarity_refuted_and_nonbijective_bisim_discovered` | `['propext']` | Refutes accidental 1-step similarity (`cyc2Core` vs. `stop2Core`: passes depth 1, fails depth 2, zero full bisimulation) while discovering a total non-bijective parity `StepBisim` linking `cyc4Core` (`Fin 4`) and `cyc2Core` (`Fin 2`) despite `Fin 4 ↛ Fin 2`. |
| 9 | `participatory_core_neutral_across_ontological_regimes` | `[]` | Proves `ParticipatoryCore` is mathematically neutral across three distinct regimes: strict asymmetric hierarchy (`hierCore`), mutual non-hierarchical reciprocity (`recipCore`), and context-reversing relative fundamentality (`relFundCore`). |
| 10 | `relational_fitness_does_not_force_single_ontological_primacy` | `['propext']` | Proves `IsSIW_Strong` holds BOTH in a strictly asymmetric hierarchical core (`hierViableCore`) AND in a perfectly symmetric non-hierarchical core (`symViableCore`, invariant under an environment-preserving self-inverse swap `CoreHom`). |

### Philosophical Assessment & Revision (Treating Original Claims as Working Hypotheses)

The mathematics of Pass 3 directly tests and refines our earlier philosophical framing rather than defending it unconditionally:

1. **Flat single-level self-encoding is limited (representational, not ontological):** Theorem 3 (Cantor diagonalization) rules out any single-level core internally encoding *all* of its own subsets as affordances or rules. Importantly, this establishes a **representational limitation on flat self-encoding**, *not* that reality itself must possess a universal ontological hierarchy or stratification. Stratification (`IterCarrier`/`IterCore` and `StratifiedCore`, Theorems 4 & 6) is a rigorous mathematical instrument for tracking higher-order constraints without contradiction.
2. **Extensional interfaces are conditional, not universal:** Theorem 2 proves an extensional algebra of derived interfaces exists **if and only if** composition is deterministic up to continuation equivalence. Whenever multiple distinguishable outcomes coexist (open fibers), **constitutive provenance becomes operationally consequential** at the higher-order level of `Event C` (Theorem 5), keeping `C2_NON_EXTENSIONAL_COMPOSITION` genuinely **open**.
3. **Cross-scale discovery requires multi-step relational invariance:** One-step local similarity is unreliable (Theorem 8, Part A). Reliable cross-scale correspondence uses stratified finite-depth bisimulation filters and total non-bijective bisimulations (Theorems 7–8), separating structural invariance from substrate cardinality or surface isomorphism.
4. **No universal absolute primacy is forced:** Theorems 9–10 qualify any assumption that *either* strict hierarchy *or* strict non-hierarchy must govern reality as a whole. Both `ParticipatoryCore` and `IsSIW_Strong` realize strict asymmetric hierarchy, symmetric non-hierarchical reciprocity, and context-dependent relative fundamentality equally cleanly. Original philosophical hypotheses about primacy must therefore remain explicitly scoped and revisable in light of which regime a given domain actually instantiates.

---

## 7. Fourth Pass — `CrossScaleFitnessAndConservation.lean` (`+8` Choice-Free Theorems)

**Module:** [`lean/GRF/CrossScaleFitnessAndConservation.lean`](../lean/GRF/CrossScaleFitnessAndConservation.lean)  
**Updated Audit Status:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **115** Lean files clean *(up from 114)*
- **549** audited theorems *(exact `+8` from 541)*:
  - `pure_constructive_0_axioms`: **291** (`+5`)
  - `intuitionistic_quotient_no_choice`: **255** (`+3`)
  - `classical_choice`: **3** *(unchanged — all 42 Unified Participatory Core theorems are 100% choice-free)*
- **Dependency registry:** **3,155** declarations (**1,019** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits (`SECULAR_SCAN_CLEAN`).

| # | Theorem | Axioms | What It Establishes |
| :---: | --- | --- | --- |
| 1 | `stepBisim_alone_can_collapse_siw_strong` | `['propext']` | Bare Park–Milner `StepBisim` links viable `cyc2Core` to the collapsed 1-state loop `unitLoopCore`, proving `StepBisim` alone can erase `IsSIW_Strong`. |
| 2 | `fitBisim_universally_preserves_siw_strong` | `[]` | Universal `{P1 P2 : Type}` bridge: left-total `StepBisim` with `HasFiberContrast` and an active non-collapsed transition transfers `IsSIW_Strong` without bijection. |
| 3 | `cyc4_to_cyc2_realizes_nonbijective_fitBisim` | `['propext']` | Instantiates Theorem 2 on the parity bisimulation `cyc4Core ↔ cyc2Core` (`Fin 4 ↛ Fin 2`), transferring `IsSIW_Strong` across non-injective scales. |
| 4 | `history_irreducibility_iff_ctxEq_on_derivations` | `[]` | Choice-free iff on arbitrary `{P : Type}`: a core over derivation histories (`HistElem C Base`) factors through endpoints iff it treats all same-endpoint derivations identically. |
| 5 | `disjoint_derivation_histories_diverge_under_interior_cut` | `[]` | Universal theorem + `coreRedundant` witness: two distinct `GenTree` histories of endpoint `4` (`0+1⇝2⇝4` vs. `0+1⇝3⇝4`) diverge under cutting interior node `2`. |
| 6 | `additive_conservation_induces_bootstrap_barrier` | `[]` | Universal `{P : Type}` result: externally attached additive conservation (`val a + val b = val c`) seals non-divisible elements behind a `IsCompClosed` bootstrap barrier. |
| 7 | `bounded_strict_conservation_forbids_siw_strong` | `['propext']` | Universal `{P : Type}` obstruction: no nonempty viable core can remain bounded by ceiling `M` under a strictly increasing valuation, ruling out `IsSIW_Strong` whenever globally bounded. |
| 8 | `universal_invariants_hold_across_all_ontological_regimes` | `[]` | Bundles the four core universal invariants (`SatisfiesCoreInvariants`) and instantiates them uniformly on `hierCore`, `recipCore`, and `relFundCore`. |

---

## 8. Fifth Pass — `MultiScaleRecursiveFitness.lean` (`+6` Choice-Free Theorems)

**Module:** [`lean/GRF/MultiScaleRecursiveFitness.lean`](../lean/GRF/MultiScaleRecursiveFitness.lean)  
**Updated Audit Status:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **116** Lean files clean *(up from 115)*
- **555** audited theorems *(exact `+6` from 549)*:
  - `pure_constructive_0_axioms`: **294** (`+3`)
  - `intuitionistic_quotient_no_choice`: **258** (`+3`)
  - `classical_choice`: **3** *(unchanged — all 48 Unified Participatory Core theorems are 100% choice-free)*
- **Dependency registry:** **3,176** declarations (**1,031** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits (`SECULAR_SCAN_CLEAN`).

| # | Theorem | Axioms | What It Establishes |
| :---: | --- | --- | --- |
| 1 | `multiScaleChain_preserves_siw_strong_recursively` | `[]` | `MultiScaleChain` over `AlignedFitStep` concatenates, propagates core viability, and preserves `IsSIW_Strong` inductively across chains of arbitrary finite length without bijections or functional maps. |
| 2 | `unaligned_fitBisim_chaining_can_lose_siw_strong` | `['propext']` | Two individually valid `AlignedFitStep` links with disjoint intermediate cores (`{0, 1}` vs. `{2, 3}`) collapse the composed image of `cyc2Core` onto a dead self-loop `0 : Fin 3`, proving core alignment is necessary. |
| 3 | `three_scale_cycle_chain_preserves_siw_strong` | `['propext']` | Explicit 2-hop non-injective `MultiScaleChain` (`cyc8Core → cyc4Core → cyc2Core`) concluding `IsSIW_Strong (Step cyc2Core Env2)` directly from Theorem 1. |
| 4 | `free_hist_core_lifts_comp_and_separates_distinct_origins` | `[]` | Constructs `freeHistCore` over `HistElem C Base`, proving soundness, completeness, and strict structural origin injectivity (`a1 = a2 ∧ b1 = b2`) for every `{P : Type}`. |
| 5 | `endogenous_composition_creates_novel_derived_interface` | `[]` | Constituted derivative `2` (`0 + 1 ⇝ 2`) acquires affordance `4` absent from both `0` and `1` (and their union and intersection) — with zero pre-supplied `PortProfile`. |
| 6 | `balanced_conservation_permits_bounded_siw_strong` | `['propext']` | Positive dual of `bounded_strict_conservation_forbids_siw_strong`: a globally bounded *balanced* valuation (`val x = val y ≤ 1`) permits `IsSIW_Strong` on `cyc2Core`. |

---

## 9. Sixth Pass — `TrackedInvarianceAndMinimalHistory.lean` (`+6` Choice-Free Theorems)

**Module:** [`lean/GRF/TrackedInvarianceAndMinimalHistory.lean`](../lean/GRF/TrackedInvarianceAndMinimalHistory.lean)  
**Updated Audit Status:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **117** Lean files clean *(up from 116)*
- **561** audited theorems *(exact `+6` from 555)*:
  - `pure_constructive_0_axioms`: **296** (`+2`)
  - `intuitionistic_quotient_no_choice`: **262** (`+4`)
  - `classical_choice`: **3** *(unchanged — all 54 Unified Participatory Core theorems are 100% choice-free)*
- **Dependency registry:** **3,195** declarations (**1,043** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits (`SECULAR_SCAN_CLEAN`).

| # | Theorem | Axioms | What It Establishes |
| :---: | --- | --- | --- |
| 1 | `existential_siw_preservation_can_erase_specific_contrast` | `['propext']` | Valid parity `FitBisim` `mod2Fn : Fin 4 → Fin 2` preserves `IsSIW_Strong` yet erases the specific contrast `(0, 2, 1)` because `mod2Fn 0 = mod2Fn 2 = 0`. |
| 2 | `trackedChain_preserves_same_consequential_differentiation` | `[]` | Arbitrary-length `TrackedChain` over `TrackedDiffStep` tracks all three nodes and transports the *exact same* `DiffWitness` intact across scales. |
| 3 | `three_scale_chain_tracks_same_parity_contrast` | `['propext']` | Verified 2-hop `TrackedChain` (`cyc8Core → cyc4Core → cyc2Core`) transporting parity contrast `(0, 1, 1)` intact across both non-injective quotients. |
| 4 | `minimal_lossless_history_forgetting_is_ctxEq` | `[]` | Myhill–Nerode optimality on arbitrary `{P Q : Type}`: every lossless summary quotient of a higher-order history core `H` refines `CtxEq H`. |
| 5 | `history_quotient_lifts_participation_without_choice` | `['propext', 'Quot.sound']` | Choice-free lift `quotComp H` over `HistQuot H = Quot (CtxEq H)` (nested `Quot.lift`), preserving input congruence modulo `CtxEq H`. |
| 6 | `partial_history_forgetting_strictly_between_free_and_endpoint` | `['propext']` | Concrete selective-forgetting witness (`histCoreMid`): distinct trees `t1` (`0+1⇝2⇝4`) and `t2` (`1+0⇝2⇝4`) are safely forgettable (`CtxEq`), while `t1` vs. `t3` (`0+1⇝3⇝4`) stay irreducibly distinct (`¬ FactorsThroughEndpoints`). |

---

## 10. Seventh Pass — `ThreeRoleQuotientAndExactInvariance.lean` (`+6` Choice-Free Theorems)

**Module:** [`lean/GRF/ThreeRoleQuotientAndExactInvariance.lean`](../lean/GRF/ThreeRoleQuotientAndExactInvariance.lean)  
**Updated Audit Status:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **118** Lean files clean *(up from 117)*
- **567** audited theorems *(exact `+6` from 561)*:
  - `pure_constructive_0_axioms`: **299** (`+3`)
  - `intuitionistic_quotient_no_choice`: **265** (`+3`)
  - `classical_choice`: **3** *(unchanged — all 60 Unified Participatory Core theorems are 100% choice-free)*
- **Dependency registry:** **3,212** declarations (**1,053** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits (`SECULAR_SCAN_CLEAN`).

| # | Theorem | Axioms | What It Establishes |
| :---: | --- | --- | --- |
| 1 | `fullCtxEq_equiv_and_three_role_congruence` | `[]` | Universal `{P : Type}` proof that 3-role `FullCtxEq C` (left input, right input, and outcome) is an equivalence relation, refines 2-role `CtxEq C`, and is a full 3-slot congruence. |
| 2 | `minimal_exact_three_role_quotient_is_fullCtxEq` | `[]` | Myhill–Nerode optimality on arbitrary `{P Q : Type}`: every exact 3-role summary map `q : P → Q` refines `FullCtxEq C`. |
| 3 | `fullQuot_exact_reconstruction_without_choice` | `['propext', 'Quot.sound']` | Choice-free 3-nested `Quot.lift` constructing `fullQuotComp C` on `FullQuot C = Quot (FullCtxEq C)` with *exact* reconstruction `fullQuotComp (mk a) (mk b) (mk c) ↔ C.comp a b c` (zero existential slack). |
| 4 | `two_role_ctxEq_hallucinates_outcome_where_three_role_fullCtxEq_is_exact` | `['propext', 'Quot.sound']` | On `roleSplitCore` (`0+0⇝1` only), 2-role `CtxEq` merges inert inputs `1` and `2` and hallucinates non-existent outcome `2`, whereas `FullCtxEq` keeps them distinct and `fullQuotComp` rejects `2` exactly. |
| 5 | `exactContrastBisim_composes_and_preserves_all_differentiations` | `[]` | Universal `{P1 P2 P3 : Type}` composition closure of `ExactContrastBisim`, simultaneous preservation of *every* `DiffWitness`, and `IsSIW_Strong` transfer under active non-collapse. |
| 6 | `fullQuot_exact_step_reflection_and_siw_preservation` | `['propext', 'Quot.sound']` | Canonical projection `fullQuotHom C` reflects `comp` AND `Step` *exactly* with zero extra hypotheses, and preserves `IsSIW_Strong` whenever active transitions are not `FullCtxEq`-collapsed. |

---

## 11. Eighth Pass — `DynamicSplittingAndMultiStepInvariance.lean` (`+6` Choice-Free Theorems)

**Module:** [`lean/GRF/DynamicSplittingAndMultiStepInvariance.lean`](../lean/GRF/DynamicSplittingAndMultiStepInvariance.lean)  
**Updated Audit Status:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **119** Lean files clean *(up from 118)*
- **573** audited theorems *(exact `+6` from 567)*:
  - `pure_constructive_0_axioms`: **304** (`+5`)
  - `intuitionistic_quotient_no_choice`: **266** (`+1`)
  - `classical_choice`: **3** *(unchanged — all 66 Unified Participatory Core theorems are 100% choice-free)*
- **Dependency registry:** **3,225** declarations (**1,059** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits (`SECULAR_SCAN_CLEAN`).

| # | Theorem | Axioms | What It Establishes |
| :---: | --- | --- | --- |
| 1 | `envCtxEq_antitone_and_full_limit` | `[]` | Universal `{P : Type}` proof that environment-relative 3-role equivalence `EnvCtxEq C Env` is an equivalence relation, is antitone in `Env` (new conditions can only split classes), and equals `FullCtxEq` at `Env = True`. |
| 2 | `endogenous_constitution_splits_and_cut_collapses_equivalence` | `[]` | On `splitProbeCore`, `3` and `4` are indistinguishable under `Base = {0, 1}`; constituting derivative probe `2` (`0+1⇝2`) splits them (`¬ EnvCtxEq`); cutting `2` collapses them back. |
| 3 | `premature_env_quotient_forbids_future_distinction` | `[]` | Universal `{P Q : Type}` impossibility: permanently merging `x` and `y` under an early environment forbids reconstructing any distinction between them that later emerges under `Env2`. |
| 4 | `stepBisim_preserves_and_reflects_n_step_reachability` | `[]` | Universal `{P1 P2 : Type}` proof that `StepBisim` preserves and reflects exact `n`-step reachability across all `n : Nat`. |
| 5 | `exactContrastBisim_automatically_preserves_all_positive_path_differentiations` | `[]` | Surprising universal upgrade (`0` axioms, zero extra hypotheses): 1-step `ExactContrastBisim` *automatically* preserves every `(n + 1)`-step consequential differentiation simultaneously across all `n : Nat`. |
| 6 | `exactContrastBisim_allows_depth_zero_compression` | `['propext']` | Concrete non-bijective witness (`compressRel` on `Fin 3` → `cyc2Rel` on `Fin 2`): compresses `0 ≠ 2` onto `0` at depth 0 while preserving every `(n + 1)`-step differentiation for all `n : Nat`. |

---

## 12. Ninth Pass — `ProvisionalMemoryAndTraceInvariance.lean` (`+6` Universal Zero-Axiom Theorems)

**Module:** [`lean/GRF/ProvisionalMemoryAndTraceInvariance.lean`](../lean/GRF/ProvisionalMemoryAndTraceInvariance.lean)  
**Updated Audit Status:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **120** Lean files clean *(up from 119)*
- **579** audited theorems *(exact `+6` from 573)*:
  - `pure_constructive_0_axioms`: **310** (`+6` — **all 6 theorems use zero axioms `[]`!**)
  - `intuitionistic_quotient_no_choice`: **266** *(unchanged)*
  - `classical_choice`: **3** *(unchanged — all 72 Unified Participatory Core theorems are 100% choice-free)*
- **Dependency registry:** **3,239** declarations (**1,067** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits (`SECULAR_SCAN_CLEAN`).

| # | Theorem | Axioms | What It Establishes |
| :---: | --- | --- | --- |
| 1 | `safe_permanent_forgetting_iff_global_fullCtxEq` | `[]` | Universal `{P : Type}` iff: permanently merging `x` and `y` is future-proof across *every* possible environment `Env` **iff** `FullCtxEq C x y`. |
| 2 | `layered_memory_refines_without_loss_under_expansion` | `[]` | Universal `{P Q : Type}` construction: `LayeredMem Q P` (`summary` + `prov`) reconstructs `C` compactly on `Env1` via `.summary` AND exactly on *any* expanded `Env2` via `.prov`, never blocking future distinctions. |
| 3 | `interventional_split_certifies_permanent_global_distinction` | `[]` | Universal `{P : Type}` result: a single probe `d` splitting `x` and `y` permanently certifies `¬ FullCtxEq C x y` and `¬ EnvCtxEq C Env' x y` for every superset environment `Env'`. |
| 4 | `stepBisim_preserves_and_reflects_full_intermediate_traces` | `[]` | Universal `{P1 P2 : Type}` theorem: `StepBisim` preserves and reflects full intermediate `PathTrace` lists (not just endpoints), tracked elementwise by `RelList`. |
| 5 | `exactContrastBisim_preserves_all_nonempty_trace_differentiations` | `[]` | Universal `{P1 P2 : Type}` theorem: 1-step `ExactContrastBisim` preserves *every* nonempty full-trace differentiation `TraceDiff` with aligned intermediate traces. |
| 6 | `val_preserving_bisim_transfers_conservation_and_quantitative_contrast` | `[]` | Universal `{P1 P2 : Type}` bridge: any right-total `StepBisim` preserving valuation `val` transfers balanced conservation, strict monotonic conservation, global ceilings, and quantitative differences across scales. |

---

## 13. Tenth Pass — `StratifiedLawTransformationAndMemory.lean` (`+6` Zero-Axiom Theorems)

**Module:** [`lean/GRF/StratifiedLawTransformationAndMemory.lean`](../lean/GRF/StratifiedLawTransformationAndMemory.lean)  
**Updated Audit Status:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **121** Lean files clean *(up from 120)*
- **585** audited theorems *(exact `+6` from 579)*:
  - `pure_constructive_0_axioms`: **316** (`+6` — **all 6 theorems use zero axioms `[]`!**)
  - `intuitionistic_quotient_no_choice`: **266** *(unchanged)*
  - `classical_choice`: **3** *(unchanged — all 78 Unified Participatory Core theorems are 100% choice-free)*
- **Dependency registry:** **3,254** declarations (**1,076** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits (`SECULAR_SCAN_CLEAN`).

| # | Theorem | Axioms | What It Establishes |
| :---: | --- | --- | --- |
| 1 | `stratCtxEq_equiv_antitone_and_refines_every_reachable_law` | `[]` | Universal `{P M : Type}` proof that `StratCtxEq S BaseM` is an equivalence relation, is antitone as available meta-rules grow, and refines every `EnvCtxEq` under every reachable law. |
| 2 | `law_invariant_forgetting_iff_stratCtxEq` | `[]` | Universal `{P M : Type}` iff: permanent forgetting holds across *every* meta-generated law and *every* environment **iff** `StratCtxEq S BaseM`. |
| 3 | `meta_law_split_forbids_premature_law0_quotient` | `[]` | Universal `{P M Q : Type}` impossibility: if a meta-generated law `m1` splits `x` and `y`, then `¬ StratCtxEq` and no compressed relation on `Q` merging `x, y` can reconstruct `S.level0 m1`. |
| 4 | `global_fullCtxEq_under_m0_split_by_constituted_law_m2_yet_recovered_by_layered_mem` | `[]` | On `lawSplitStrat`, `0` and `1` are globally `FullCtxEq` under base law `m0`, split once meta-law `m2` is constituted, unrecoverable from compressed summary `q0`, yet recovered *exactly* via `LayeredMem`. |
| 5 | `stratCoreHom_composes_and_transfers_two_level_generation` | `[]` | Universal `{P1 P2 P3 M1 M2 M3 : Type}` composition closure of `StratCoreHom` (`Nonempty`) and transfer of both meta-level law generation and level-0 generation. |
| 6 | `stratCoreHom_transfers_siw_strong_under_constituted_laws` | `[]` | Universal `{P1 P2 M1 M2 : Type}` proof that step-reflecting, non-collapsing `StratCoreHom` preserves `IsSIW_Strong` even under newly constituted meta-laws. |
