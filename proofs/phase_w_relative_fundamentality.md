# Phase W Formal Proofs & Foundational Synthesis (`W1–W8`, `CE48–CE52`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Lean 4 Kernel Modules (All `0` axioms `[]`, `0` `Classical.choice`):**
- [`lean/GRF/RelativeFundamentality.lean`](../lean/GRF/RelativeFundamentality.lean) (`W1 & W5`, `2` theorems, `0` axioms)
- [`lean/GRF/WisdomAndInformation.lean`](../lean/GRF/WisdomAndInformation.lean) (`W2`, `3` theorems, `CE48–CE49`, `0` axioms)
- [`lean/GRF/WisdomAndIntelligence.lean`](../lean/GRF/WisdomAndIntelligence.lean) (`W3`, `3` theorems, `CE50`, `0` axioms)
- [`lean/GRF/ExplanatoryAsymmetry.lean`](../lean/GRF/ExplanatoryAsymmetry.lean) (`W4 & W6`, `2` theorems, `CE51`, `0` axioms)
- [`lean/GRF/SubstrateIndependentWisdom.lean`](../lean/GRF/SubstrateIndependentWisdom.lean) (`W8`, `3` theorems, `CE52`, `0` axioms)

---

## W1 & W5 — Relative Fundamentality Without Absolutism

1. **Theorem `w1_seven_way_fundamentality_separation` (`0` axioms):**
   Constructively proves irreflexivity & transitivity of strict constitutive priority (`ConstPrior`), strict incompatibility of mutual constitution (`MutConst A B`) with one-way `ConstPrior`, atemporal priority at identical timestamps (`¬ TempPrec 0 0`), and separation of explanatory priority (`ExplPrior EvalA EvalEqv`) from constitutive priority (`¬ ConstPrior EvalA BaseB`).
2. **Theorem `w5_relative_fundamentality_without_absolutism` (`0` axioms):**
   Proves `DescendingLayer (k x : Nat) := x ≤ k` gives `∀ k, ConstPrior (k+1) k`, establishes `RelFundWithoutAbs DescendingLayer 1 0` alongside **zero absolute floor** (`∀ k, ¬ AbsPrimary DescendingLayer k`), proves universal bijection invariance of `ConstPrior`, and exhibits non-linear incomparable branches (`BranchL` vs `BranchR` over `BaseOnly`).

---

## W2 — Wisdom and the Constitution of Information (`CE48–CE49`)

1. **Counterexample `CE48` (`w2_ce48_terminal_information_refutes_full_wisdom_constitutive_priority`, `0` axioms):**
   On `termGRF`, `.s0` supports genuine consequential differentiation (`Differentiates termGRF .s0 false true`, `.deadA ≠ .deadB`) yet terminates immediately (`¬ HasFuture` at `.deadA` and `.deadB`). Momentary/terminal information does NOT constitutively require `furtherBecoming`.
2. **Counterexample `CE49` (`w2_ce49_selective_contrast_and_information_mutually_constitutive`, `0` axioms):**
   Bare coherence (`HasBareCoherence`, `2/16` constant Boolean probes) is strictly weaker than information, whereas selective compatibility (`HasSelCompat`) and binary informational contrast (`HasInfoContrast`) hold **if and only if** each other (`16/16` Boolean probes).
3. **Theorem `w2_sustained_information_requires_generative_wisdom` (`0` axioms):**
   For ANY `(G, w0)`, sustained differentiation across all `n : Nat` (`SustainedInfo G w0`) constitutively forces coherence, consequentiality, and unbounded ongoing continuation (`ReachN (n+1)`) at every horizon.

---

## W3 — Wisdom and the Constitution of Intelligence (`CE50`)

1. **Theorem `w3_five_pathological_and_transformative_intelligences` (`0` axioms):**
   Constructs `stagnantIntel`, `destructiveIntel`, `selfUnderminingIntel`, `closedRecursiveIntel`, and `transformativeIntel`, verifying ALL `5/5` satisfy invariant `IsGenuineIntel` without biological/cognitive restrictions.
2. **Counterexample `CE50` (`w3_ce50_intelligence_does_not_constitutively_require_full_wisdom`, `0` axioms):**
   Minimal organizing compatibility (`HasMinimalOrgCompat`) is strictly necessary for `IsGenuineIntel` (and strictly weaker via `uniformCompatOrg`), while `destructiveIntel` realizes `IsGenuineIntel` without `ViableKernel` (`furtherBecoming`).
3. **Theorem `w3_evaluative_vs_constitutive_priority_separation` (`0` axioms):**
   Wisdom separates `transformativeIntel` (`ViableKernel` + universal `Differentiates`) from `destructiveIntel` **evaluatively**, while serving as a **constitutive condition** for any indefinitely sustained `InfoOrg` (`SustainedInfo`).

---

## W4 & W6 — Explanatory Asymmetry & Modal Equivalence (`CE51`)

1. **Counterexample `CE51` (`w4_ce51_complete_modal_info_recovers_fitness_while_restricted_obs_fails`, `0` axioms):**
   Restricted 1-step admissibility at `.s0` is identical across `loopGRF` and `deadGRF` (`Adm` underdetermines continuation), whereas lossless `CompleteModalInfo` is canonically `rfl`-bi-interpretable with `GRFSpace` (`fromModal (toModal G) = G`, `toModal (fromModal M) = M`).
2. **Theorem `w4_six_competing_foundations_matrix` (`0` axioms):**
   Separates all `6` W4 foundations (`15/15` pairs) cleanly without forcing an artificial single hierarchy.

---

## W8 — Substrate-Independent Wisdom vs. Contextual Dependence (`CE52`)

1. **Theorem `w8_independent_substrate_realizations_of_wisdom` (`0` axioms):**
   Proves `IsSIW` independently across three non-isomorphic substrates: `Cycle3Rel` (3-element cyclic algebra), `ChemExch` (`Nat × Nat` stoichiometric conservation), and `TreeStep` (`TreeNode` infinite acyclic clock-free branching), and proves constructively (`0/81` maps) that **no** injection `TreeNode → Mode3` exists.
2. **Counterexample `CE52` (`w8_ce52_substrate_independence_does_not_imply_contextual_independence`, `0` axioms):**
   `IsSIW` is universally bijection-invariant across substrates, while `.p` in `AmbivSys` thrives in `{.p, .a}` and fails in `{.p, .b}` (`0/8` context-free labels): substrate independence does NOT flatten contextual dependence.
3. **Theorem `w8_substrate_independent_wisdom_vs_intelligence_priority` (`0` axioms):**
   Separates `transformativeIntel` (`IsSIW transOpRel`) from `destructiveIntel` (`¬ IsSIW destOpRel`) across substrates without shrinking `IsGenuineIntel`.
