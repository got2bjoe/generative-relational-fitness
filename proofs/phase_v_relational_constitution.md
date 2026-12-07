# Phase V Formal Proofs & Epistemological Dossier (`V1–V8`, `CE42–CE47`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Lean 4 Kernel Modules:**
- [`lean/GRF/StructuralSelectivity.lean`](../lean/GRF/StructuralSelectivity.lean) (`V1`, `3` theorems, `CE42`, **`0` axioms**)
- [`lean/GRF/AtemporalRenewal.lean`](../lean/GRF/AtemporalRenewal.lean) (`V2`, `4` theorems, `CE43`, `0` `Classical.choice`)
- [`lean/GRF/CompositionalCatalysisTheory.lean`](../lean/GRF/CompositionalCatalysisTheory.lean) (`V3`, `3` theorems, `CE44–CE45`, **`0` axioms**)
- [`lean/GRF/RelationalDiscernment.lean`](../lean/GRF/RelationalDiscernment.lean) (`V4`, `3` theorems, `CE46`, **`0` axioms**)
- [`lean/GRF/CrossDomainInvariance.lean`](../lean/GRF/CrossDomainInvariance.lean) (`V5`, `2` theorems, `CE47`, **`0` axioms**)

---

## V1 — Structural Selectivity, Rarity vs. Fitness (`CE42`), and Decay-Free 4-Tier Emergence

1. **Theorem `v1_reversible_permissiveness_forces_universal_viability` (`0` axioms):**
   For any `G : GRFSpace W P` satisfying non-isolation (`∀ u, ∃ p v, G.Fit u p v`) and local reversibility (`∀ u p v, G.Fit u p v → ∃ q, G.Fit v q u`), every configuration immediately admits a 2-cycle return (`∃ p v q, G.Fit u p v ∧ G.Fit v q u`), `ViableKernel G (fun _ => True)` holds identically, and unbounded `ReachN G n u v` exists for all `(n, u)`. Thus reversible `GRF-Core` saturation reflects **reversible permissiveness** rather than intrinsic explanatory fitness.
2. **Counterexample `CE42` (`v1_ce42_rarity_is_not_explanatory_fitness`, `0` axioms):**
   On any carrier `W` with `w0 ≠ w1`, `RareTrap w0` restricts viability exclusively to `{w0}` (`prevalence = 1 / 2^n → 0`), yet satisfies `∀ u p q, ¬ Differentiates (RareTrap w0) u p q` and `∀ u p v, (RareTrap w0).Fit u p v → v = u`. **Statistical rarity does not constitute generative relational fitness.**
3. **Theorem `v1_emergent_scarcity_and_four_tier_separation` (`0` axioms):**
   Inside decay-free, clock-free `CoArticSys E5` (`emergentSys`), mutual relational incompatibility (`¬ Compat eDiffA eDiffB`) produces relational scarcity and irreversible transition (`eLoop → eDiffA` with no return) without stipulating exogenous decay rates or `Nat` clocks, strictly separating all 4 tiers: `Possible` (`eDead`) $\supset$ `Coherent` (`eLoop`) $\supset$ `ConsequentiallyDifferentiated` (`eDiffFlat`) $\supset$ `GenerativelyFit` (`eDiffA`).

---

## V2 — Clock-Free Transformative Renewal, Productive Dissonance & `CE43`

1. **Theorem `v2_clock_free_relational_continuity_under_dissolution` (`0` axioms):**
   For arbitrary `(X, R, E)`, strict acyclicity (`∀ x, ¬ ReachPlus R x x`), forward continuation (`∀ x, ∃ y, R x y`), and relational role bisimulation (`IsRelBisim R E`) force irreversible dissolution of every concrete realization (`∀ x y, R x y → ¬ ReachPlus R y x`) while preserving role equivalence indefinitely—instantiated concretely on clock-free `TreeNode` (`TreeStep`, `TreeSameRole`, `127` nodes up to depth `6` verified cycle-free).
2. **Theorem `v2_productive_dissonance_vs_destructive_incompatibility` (`['propext']`, `0` `Classical.choice`):**
   On `DissonanceRel`, `s0 → d1` breaks stagnant `{s0}` irreversibly (`¬ ReachPlus .d1 .s0`), branches into distinct possibilities (`d2 ≠ d3`), and sustains unbounded continuation (`{d1, d2, d3}`), whereas `s0 → sink` collapses cleanly (`¬ DissonanceRel .sink w`).
3. **Counterexample `CE43` (`v2_ce43_change_alone_and_rigid_macro_fail_becoming`, `['propext']`, `0` `Classical.choice`):**
   - `churnRel` flips `Bool` every step (`x ≠ y`) yet loops at period `2` with zero branching expansion;
   - `RigidMacroRel` preserves higher-order `isStagnant` precisely by suppressing `s0 → d1`.
4. **Theorem `v2_six_way_renewal_taxonomy` (`0` axioms):**
   Proves all `6` V2 persistence/renewal regimes (`staticPersist`, `cyclicRegen`, `clockFreeRenewal`, `externallyUndermining`, `productiveDissolution`, `metaReconditioning`) pairwise distinct (`15/15`).

---

## V3 — Compositional Catalysis, Contextual Ambivalence (`CE44`) & Non-Scalar Capacity (`CE45`)

1. **Theorem `v3_endogenous_vs_exogenous_food_collapse` (`0` axioms):**
   Any organization relying essentially on exogenous food collapses under `Food := fun _ => False`, whereas composite `synergySys` `{0, 2}` achieves endogenous closure despite empty food killing both `{0}` and `{2}` alone (`16/16` exogenous collapses verified in Python).
2. **Counterexample `CE44` (`v3_ce44_contextual_ambivalence_refutes_intrinsic_labels`, `0` axioms):**
   The exact same participant `.p` rescues `{a}` (`IsActiveOrg AmbivSys {p, a}`) while poisoning `{b}` (`¬ IsActiveOrg AmbivSys {p, b}`), proving `0/8` intrinsic unary predicates `IsGood : AmbivRole → Prop` can classify participants outside relational context.
3. **Counterexample `CE45` (`v3_ce45_non_scalar_generative_capacity_and_activity_separation`, `0` axioms):**
   `Cycle2Rel` and `Cycle3Rel` admit zero relation-preserving maps in either direction (`0/9` and `0/8` exhaustively), proving generative capacity is a non-scalar partial order; meanwhile `hyperActiveSys` has maximal breadth at `a0` yet enters dead `sink`, unlike `sparseViableSys`.

---

## V4 — Endogenous Boundaries, Disjunctive Dependencies (`CE46`) & Joint Co-Constitution

1. **Theorem `v4_six_way_dependency_distinction` (`0` axioms):**
   Proves `MustEnable → MayEnable` universally while separating `MayEnable`, `MustEnable`, `RedundantPair`, `RecipMust`, `AsymMust`, and participation-transformed dependencies.
2. **Counterexample `CE46` (`v4_ce46_naive_closure_over_inclusion_and_dynamic_boundary_shift`, `0` axioms):**
   In `redundSys`, deleting either `n1` or `n2` alone preserves valid support of `n0`, requiring joint hitting cut `{n1, n2}`, while participatory reconditioning migrates the necessary boundary from `{n1}` (`preSys`) to `{n2}` (`postSys`) (`12` benchmark cases verified).
3. **Theorem `v4_joint_identity_boundary_dependency_coconstitution` (`0` axioms):**
   From one unlabeled incidence `RawRel`, `SameRole`, `InMutualBoundary`, and `RawMust` emerge simultaneously with full `24/24` `S_4` equivariance.

---

## V5 — Cross-Domain Invariance & Mechanistic Divergence (`CE47`)

1. **Theorem `v5_shared_enabling_invariant_across_domains` (`0` axioms):**
   Bijective alignment of projected enabling/inhibition between `StoichPetri` and `AgentDomain` guarantees identical acyclic collapse and `IsActiveOrg` equivalence (`32/32` matched benchmark pairs).
2. **Counterexample `CE47` (`v5_ce47_stoichiometric_rivalry_and_rule_agency_break_isomorphism`, `0` axioms):**
   Demonstrates **where equivalence stops (`8/32` domain divergences)**: (a) rivalrous token pool `tok = 1` blocks concurrent firing (`¬ StoichBothFire 1`) unlike non-rival broadcast (`InfoBothRun true`); (b) an empty fixed Petri siphon (`0` transitions out of `0`) never recovers, unlike adaptive policy reconditioning (`AgentPhase.starved → .switched → .active`).
