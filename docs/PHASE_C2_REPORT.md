# Phase C2 — Corrected Technical Report: The Constitution of Substance (`C2.1–C2.6`, `CE121–CE127`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** **Corrected Research Checkpoint (Machine-Verified in Core Lean 4 + Natural-Science Python Suite).** Verified in Core Lean 4 (`v4.36.0`, `-DwarningAsError=true`, `0` `sorry`, `0` new `Classical.choice` across all `8` Phase C2 audited theorems) + Pure-Stdlib Python Natural Chemistry & Bounded Enumeration ([phase_c2_substance_constitution.py](../experiments/phase_c2_substance_constitution.py), [phase_c2_results.json](../experiments/phase_c2_results.json)).  
**Scope Note:** Strictly secular mathematical, scientific, and philosophical investigation adhering to established public/private separation boundaries.

---

## Plain-English Summary & Corrective Resolution

The earlier draft of Phase C2 supplied two separate relations (`fit` and `art`) over an already existing set of objects and labeled some of those pre-existing objects as "substances." That classified objects inside an assumed container rather than deriving new substantial determinations from one relational-processual process of composition, left `IsConstitutedSubstance` non-invariant under quotient equivalence, left a loophole in `CE122` where selectivity could hide inside `art`, and over-interpreted a standard Cantor diagonalization in `CE126`.

This corrective revision replaces that model from the ground up with **one unified structure of compositional participation**—Typed Port-Contraction (`PortProfile k`, `FitsAt`, `contract`, `RawTerm`/`ValidTerm`)—and connects it directly to independently established chemistry (Lewis 1916 / Pauling 1939 donor-acceptor and covalent valence bonding, peptide condensation, and Baez–Pollard 2017 open reaction networks):

1. **One Unified Compositional Structure (No Independent `fit` and `art` Predicates):**
   Every participant carries channel-typed donor/acceptor interfaces (`PortProfile k`). **Relational fitting** (`FitsAt p q c`) is the possibility of channel compatibility (`0 < p.donor c ∧ 0 < q.acceptor c`), while **processual articulation** (`contract`, `ValidTerm.comp`) is an actual compositional step bonding one donor and one acceptor port to yield a new external interface.
2. **Unrealized Fitted Possibilities (`CE122`, Linear Pool `{NH₃, BF₃, BCl₃}`):**
   Fitting is **not** equated with actual articulation. In the pool `{NH₃, BF₃, BCl₃}`, both `(NH₃, BF₃)` and `(NH₃, BCl₃)` fit initially (`2` fitted possibilities), yet once linear coordination consumes `NH₃` with `BF₃` to constitute `H₃N–BF₃`, the residual pool has zero fitted pairings—leaving `(NH₃, BCl₃)` relationally fitted yet unarticulated. Moreover, setting selective port types to zero (`k = 0`) eliminates every constituted derivative across all base repertoires without any loophole where selectivity could hide in `art`.
3. **Derivative Substance Derived Through Composition (`CE121`, `CE123`, Natural Chemistry):**
   A **constituted derivative substance** (`IsDerivedSubstance`) is **not** an uncomposed base element: it arises through compositional contraction producing a residual interface profile (`CtxApart`) strictly absent from every elementary base atom—without `hasForm : Bool` and without assuming persistence, recurrence, or subsequent activity:
   - **Lewis acid-base coordination (`CE121`):** `NH₃ (1,0) + BF₃ (0,1) → H₃N–BF₃ (0,0)` derives a novel inert adduct (`IsDerivedSubstance`) with zero self-persistence and zero future interactive fitness.
   - **Covalent valence & multi-step bridge synthesis (`CE123`):** `H(1), O(2), N(3), C(4)` bond via `v(A ⋆ B) = v(A) + v(B) - 2` through non-persistent radical intermediates (`OH•`) into novel saturated molecules (`H₂O, NH₃, CH₄, O₂, CO₂`, residual valence `0 ∉ {1..4}`); similarly `donorA` and `acceptorB` (unable to fit directly) compose via a non-idempotent intermediate `bridgeAB` in `2` steps without `hasForm`.
4. **Strict Quotient Invariance (`c2_constituted_substance_quotient_invariance`, `CE125`, `CE126`):**
   `IsDerivedSubstance` is strictly invariant across all contextually indistinguishable valid terms (`CtxIndist`) and lifts cleanly onto `SubstanceQuot`. Distinct compositional histories (`(donorA ⋆₀ bridgeAB) ⋆₁ acceptorB ≠ donorA ⋆₀ (bridgeAB ⋆₁ acceptorB)`, or tripeptide `(Gly ⋆ Ala) ⋆ Gly ≠ Gly ⋆ (Ala ⋆ Gly)`) collapse cleanly onto the same invariant derivative substance (`CE126`, replacing the prior diagonal claim and linking to `CE79` / `CE101`), while breaking congruence (`ambigStep`, `CE125`) destroys quotient determinacy.
5. **Honest Foundation Zero Boundary (`CE124`, `CE127`) & Updated Charter:**
   Uncoupled two-sorted models fail re-entry (`CE124`), and single-sorted typed-port monoids still admit an exact `rfl` bijection with static multiset markings `MarkingState k` (`CE127`, extending `CE12`, `CE51`, `CE106`; open non-extensional frontier `C2_NON_EXTENSIONAL_COMPOSITION`). [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](FOUNDATIONAL_RESEARCH_CHARTER.md) has been updated to codify this foundational ontological evaluation criterion explicitly.

---

## Verification Ledger & Theorem Summary (`CE121–CE127`)

| Theorem / ID | Lean Declaration & Module | Axioms | Verified Result |
|---|---|---|---|
| **C2.1** | `c2_constituted_substance_quotient_invariance` (`GRF.SubstanceConstitution`) | `['propext']` | `CtxIndist` congruence on `FitsAt`/`contract` + strict invariance & `SubstanceQuot` lift of `IsDerivedSubstance` |
| **CE121** | `c2_ce121_adduct_substance_without_persistence_recurrence_or_activity` (`GRF.SubstanceConstitution`) | `['propext']` | `NH₃ + BF₃ → H₃N–BF₃` (`(0,0)`) satisfies `IsDerivedSubstance` with zero persistence, recurrence, or future `Fits` |
| **CE122** | `c2_ce122_fitting_vs_articulation_and_joint_necessity` (`GRF.SubstanceConstitution`) | `['propext']` | Linear pool `{NH₃, BF₃, BCl₃}` unrealized fit + `k = 0` zero-substance collapse (no `art` loophole) + uncomposed atoms fail |
| **CE123** | `c2_ce123_multi_step_derivative_participation_without_hasForm` (`GRF.SubstanceConstitution`) | `[]` | 2-channel `donorA ⋆₀ bridgeAB ⋆₁ acceptorB` via non-idempotent `mid` without `hasForm : Bool` |
| **CE124** | `c2_ce124_two_sorted_reentry_obstruction` (`GRF.SubstanceObstructions`) | `['propext']` | Uncoupled two-sorted `O`-relabeling invariance + `Fin 3 ↛ Fin 2` injective obstruction |
| **CE125** | `c2_ce125_ambiguous_composition_congruence_obstruction` (`GRF.SubstanceObstructions`) | `[]` | Non-congruent `ambigStep` breaks quotient determinacy on shared `PortProfile 1` |
| **CE126** | `c2_ce126_compositional_history_abstraction_and_associativity` (`GRF.SubstanceObstructions`) | `['propext', 'Quot.sound']` | Distinct left/right valid trees collapse to identical `SubstanceQuot` class (lossy history reconstruction) |
| **CE127** | `c2_ce127_monoid_extensional_underdetermination` (`GRF.SubstanceObstructions`) | `[]` | Exact `rfl` round-trip bijection `PortProfile k ↔ MarkingState k` preserving `IsDerivedSubstance` |

- **Lean 4 Full Audit (`audit_lean.py`):** `93` files clean (`0` `sorry`/`admit`/`axiom`/`opaque`/`constant`); **`333` audited theorems** (`181` `0`-axiom `[]`, `149` intuitionistic choice-free, **`3` legacy `Classical.choice`** — `0` added in Phase C2); `2,048` declarations (`610` theorems); `CE1–CE127` registered; `13` isolated non-kernel items (`C2_NON_EXTENSIONAL_COMPOSITION`).
- **Pure-Stdlib Python (`phase_c2_substance_constitution.py`):** Lewis/covalent/peptide chemical groundings (`H₂O, NH₃, CH₄, O₂, CO₂`, `OH•`, tripeptide associativity), `0` congruence violations across all `6,561` quadruples (`81` two-atom `k=1` bases yielding `53` substance-forming bases, `95` instances: `14` non-persistent, `2` completely passive), `0` uncomposed-atom / `k=0` counterexamples, and `0/8` injective `Fin 3 → Fin 2` maps; output saved to [`experiments/phase_c2_results.json`](../experiments/phase_c2_results.json).
