# Phase V Report — Asymmetric Compositional Catalysis, Transformative Renewal and Endogenous Relational Constitution (`V1–V8`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Canonical Scientific Report (Markdown — Integrated with Core Lean 4 `v4.36.0` + Pure-Stdlib Multi-Domain Benchmark Suite).  
**Governing Charter & Formal Proofs:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](FOUNDATIONAL_RESEARCH_CHARTER.md), [`proofs/phase_v_relational_constitution.md`](../proofs/phase_v_relational_constitution.md).  
**Lean 4 Modules & Audit Outputs:** [`lean/GRF/StructuralSelectivity.lean`](../lean/GRF/StructuralSelectivity.lean), [`lean/GRF/AtemporalRenewal.lean`](../lean/GRF/AtemporalRenewal.lean), [`lean/GRF/CompositionalCatalysisTheory.lean`](../lean/GRF/CompositionalCatalysisTheory.lean), [`lean/GRF/RelationalDiscernment.lean`](../lean/GRF/RelationalDiscernment.lean), [`lean/GRF/CrossDomainInvariance.lean`](../lean/GRF/CrossDomainInvariance.lean), [`experiments/phase_v_relational_constitution.py`](../experiments/phase_v_relational_constitution.py), [`experiments/phase_v_results.json`](../experiments/phase_v_results.json), [`lean/axiom_audit.json`](../lean/axiom_audit.json), [`lean/dependency_registry.json`](../lean/dependency_registry.json).

---

## Executive Plain-English Summary

Phase V combined Phase U's independent research agenda with Phase T's epistemological audit (interrupting default habits like `Nat` step clocks, exogenous decay constants, scalar fitness rankings, and static good/bad participant labels). Across **`15` new machine-checked Lean 4 theorems (`13` with `0` axioms `[]`, `2` with `['propext']`, `0` `Classical.choice`; `CE42–CE47`)** and a reproducible pure-stdlib benchmark suite ([`phase_v_results.json`](../experiments/phase_v_results.json)):

1. **V1 — Why Reversible `GRF-Core` Saturated & What Actually Makes Fitness Explanatory (`CE42`):**
   - `v1_reversible_permissiveness_forces_universal_viability` (`0` axioms) proves mathematically that ANY non-isolated reversible transition graph forces `100%` universal viability (`100/100` for `n = 4, 6, 8, 10`). Reversible `GRF-Core` saturated simply because reversible edges cannot lose continuation.
   - **Statistical rarity alone is NOT explanatory (`CE42`):** `RareTrap` shrinks prevalence exponentially (`0.0625 → 0.000977` for `n = 4..10`) while keeping differentiation and expansion identically `0.0`.
   - **Emergent scarcity without imposed decay or clocks:** In decay-free `CoArticSys`, mutual relational incompatibility (`¬ Compat`) and directional reconditioning separate `Possible ⊃ Coherent ⊃ Differentiated ⊃ GenerativelyFit` (`v1_emergent_scarcity_and_four_tier_separation`) and naturally yield non-monotonic generative peaks (`n = 4`: `0.05 → 0.475 → 0.295`; `n = 8`: `0.20 → 0.945 → 0.79`). Yet pairwise compatibility alone remains relatively permissive at larger `n` (`0.935` at `n = 10, p = 0.9`) compared to Phase U's bimolecular `q = 2` catalysis (`0.300 → 0.073`), showing multi-partner coupling (not mere incompatibility) drives large-`n` sparsity.

2. **V2 — Clock-Free Transformative Renewal & Productive Dissonance (`CE43`):**
   - `v2_clock_free_relational_continuity_under_dissolution` (`0` axioms) removes Phase U's `Nat` turnover counter completely: any strictly acyclic, unbounded `RelTrans X` with relational role bisimulation sustains role continuity while every concrete realization dissolves (`127/127` nodes of `TreeNode` up to depth `6`, `0` cycles).
   - **Dissonance vs. Churn vs. Blind Preservation (`CE43`):** Pure concrete churn (`churnRel`, period `2`) and rigid higher-order preservation (`RigidMacroRel`, which locks stagnation by forbidding dissolution) both fail becoming, whereas productive dissonance (`s0 → d1`, `DissonanceRel`) breaks stagnant `{s0}` irreversibly and unlocks ongoing branching `{d1, d2, d3}`—cleanly separated across all `6` V2 persistence/renewal regimes (`15/15` distinct pairs).

3. **V3 — Compositional Catalysis, Contextual Ambivalence (`CE44`) & Non-Scalar Capacity (`CE45`):**
   - Exogenous `Food` dependencies collapse when stripped (`16/16` tests; `v3_endogenous_vs_exogenous_food_collapse`), while mutual co-catalysis stabilizes endogenously (`{0, 2}`).
   - **Fittingness is contextual, never an intrinsic noun label (`CE44`):** The exact same participant `.p` rescues `{a}` (`{p, a}` active) while poisoning `{b}` (`{p, b}` dead), defeating **`0/8`** context-free unary classifiers `IsGood`.
   - **Generative capacity is non-scalar (`CE45`):** `Cycle2Rel` and `Cycle3Rel` admit **`0/9`** and **`0/8`** transition-preserving maps in either direction (genuine partial-order incomparability), and maximal transition activity (`hyperActiveSys`) collides into a dead sink unlike `sparseViableSys`.

4. **V4 — Endogenous Boundaries, Redundant Supports (`CE46`) & Joint Co-Constitution:**
   - Distinguishes all `6` dependency categories (`MayEnable`, `MustEnable`, `RedundantPair`, `RecipMust`, `AsymMust`, participation-shifted dependency), shows `MayEnable` over-flags `6/12` redundant benchmark graphs (`CE46`, requiring minimal hitting-set cuts rather than single-node deletion), tracks boundary migration (`preSys ↦ postSys`), and derives identity (`SameRole`), boundary (`InMutualBoundary`), and dependency (`RawMust`) simultaneously from one unlabeled `RawRel` (`24/24` `S_4` equivariant).

5. **V5 — Cross-Domain Scientific Benchmark (`32` COT/Petri vs. `32` Multi-Agent Models, `CE47`):**
   - **Shared Invariant (`32 / 32` qualitative match):** When token conservation and rule-switching agency are abstracted to `AsymEnabling`, both domains share acyclic collapse and active-pool classification (`v5_shared_enabling_invariant_across_domains`).
   - **Genuine Mechanistic Divergences (`8 / 32` pairs, `CE47`):** Stoichiometric token rivalry (`tok = 1` blocks two consumers) diverges from non-rival broadcast signaling (`4/32` pairs), and empty fixed Petri siphons deadlock irreversibly where adaptive policy reconditioning recovers (`4/32` pairs).

---

## 1. V1 Decay-Free Four-Tier Scaling Table (`experiments/phase_v_results.json`)

| Density / Incompat. `p` | `n = 4` `GenFit` (`Coherent`) | `n = 6` `GenFit` (`Coherent`) | `n = 8` `GenFit` (`Coherent`) | `n = 10` `GenFit` (`Coherent`) | `RareTrap` `Diff` |
|---|---|---|---|---|---|
| `p = 0.10` | `0.050` (`0.990`) | `0.140` (`0.995`) | `0.200` (`1.000`) | `0.330` (`1.000`) | `0.000` |
| `p = 0.30` | `0.260` (`0.945`) | `0.515` (`1.000`) | `0.730` (`1.000`) | `0.895` (`1.000`) | `0.000` |
| `p = 0.50` | **`0.475`** (`0.895`) | `0.720` (`0.985`) | `0.915` (`1.000`) | **`0.990`** (`1.000`) | `0.000` |
| `p = 0.70` | `0.465` (`0.725`) | **`0.725`** (`0.920`) | **`0.945`** (`0.995`) | `0.965` (`1.000`) | `0.000` |
| `p = 0.90` | `0.295` (`0.330`) | `0.605` (`0.680`) | `0.790` (`0.870`) | `0.935` (`0.955`) | `0.000` |

---

## 2. V7 Originality & Primary-Source Literature Audit (6-Category Separation)

1. **Established Mathematical Results Independently Reproduced:** COT/RAF self-maintaining conflict-free closures (Dittrich & Speroni di Fenizio 2007; Hordijk & Steel 2004/2017); Petri-net empty-siphon irreversibility (Murata 1989); Aubin viability union closure (Aubin 1991); minimal hitting-set transversals on disjunctive hypergraphs (Berge).
2. **Novel Combinations of Existing Frameworks:** Unifying Core Lean 4 viability kernels, COT/RAF support-gated enabling, multi-agent resource/broadcast protocols, and Montévil–Mossio (2015) constraint turnover inside a single axiom-audited type theory.
3. **Original Theorems & Counterexamples (`0` `Classical.choice`):** Reversible-permissiveness collapse (`V1.1`), `CE42` rarity-vs-fitness separation, decay-free 4-tier emergence (`V1.2`), clock-free dissolution bisimulation (`V2.1`), `CE43` churn vs rigid macro-locking, `CE44` contextual participant ambivalence, `CE45` non-scalar Cycle2/Cycle3 incomparability, `V4` 6-way disjunctive dependency & joint co-constitution (`CE46`), and `CE47` cross-domain rivalry/agency divergence.
4. **New Explanatory Power:** Explains both why reversible `GRF-Core` failed selectivity *and* why non-monotonic selectivity peaks require relational incompatibility + multi-partner coupling without mistaking rarity or hyperactivity for fitness; identifies exact boundaries where cross-domain analogies hold (`32/32` qualitative) vs break (`8/32` native).
5. **Philosophical Interpretations:** Treats scarcity, boundaries, dissonance, and relational fitness as contextually and relationally constituted achievements rather than intrinsic properties of standalone participants.
6. **Unresolved Hypotheses (`Open`):** Empirical validation on large biological metabolic and multi-agent datasets without imposed decay rates; Stage-2 Mathlib proofs for continuous real-convex exposed faces (`E2.1–E2.2`) and `C1` KL bounds.

---

## 3. V8 Scientific Assessment for the Foundational Wisdom Proposition

The Phase V results sharpen the original proposition—**wisdom is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming**—in five decisive ways:
1. **Generativity $\neq$ Permissiveness or Rarity:** Neither maximally permissive reversible loops (`100%` viability) nor hyper-selective static traps (`RareTrap`, `CE42`) realize relational fitness; all four nested tiers (`Possible ⊃ Coherent ⊃ Differentiated ⊃ GenerativelyFit`) are needed.
2. **Continuity $\neq$ Concrete Preservation:** Further becoming can preserve relational organization across total dissolution of concrete instantiations without `Nat` clocks (`V2.1`), and productive dissonance can be separated mathematically from both sterile churn and destructive collapse (`CE43`).
3. **Fitness Is Contextual & Non-Scalar:** A participant is never intrinsically "good" or "parasitic" (`CE44`), nor can cross-topology generative capacity be compressed into a single scalar score (`CE45`).
4. **Identity, Boundary & Dependency Co-Constitute:** Boundaries are neither fixed walls nor arbitrary observer cuts, though disjunctive redundancy requires hitting-set discernment (`CE46`) and insulated external effects (`CE34`) remain an irreducible evaluative boundary.
5. **Shared Principle Without Reductionist Collapse:** Cross-domain coherence obeys common `AsymEnabling` laws while preserving genuine physical vs. adaptive agency differences (`CE47`).

---

## 4. Aggregate Formal Verification Totals (`Phases A–V`, Including Post-U Phase T)

- **Core Lean 4 (`46` clean `.lean` files, `-DwarningAsError=true`, `0` `sorry`):** **`184` `#print axioms`-audited theorems** (`119` pure constructive `0`-axiom, `62` intuitionistic choice-free, `3` `Classical.choice`; **`0` `Classical.choice` across Phases L–V**).
- **Dependency Registry ([`lean/dependency_registry.json`](../lean/dependency_registry.json)):** **`782`** kernel declarations (**`307`** theorems), **`47`** formal counterexample refutations (**`CE1–CE47`**), and **`3`** cleanly isolated non-kernel Stage-2 / open entries (`E2.1–E2.2`, `C1`, `H3_open`).
