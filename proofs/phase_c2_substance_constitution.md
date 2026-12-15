# Mathematical Proof Companion — Phase C2 (Corrected): The Constitution of Substance Through Unified Compositional Participation

> **Research Status:** Corrected research checkpoint (`Phase C2`), machine-checked in Core Lean 4 (`v4.36.0`, `-DwarningAsError=true`, `0` `sorry`, `0` new `Classical.choice`) and verified by pure-stdlib Python natural-chemistry & bounded search (`experiments/phase_c2_substance_constitution.py`, `experiments/phase_c2_results.json`).

This proof companion replaces the prior two-relation carrier classification draft (`fit`/`art` over a pre-existing carrier) with **one unified structure of compositional participation**—Typed Port-Contraction (`PortProfile k`, `FitsAt`, `contract`, `RawTerm`/`ValidTerm`) grounded directly in Lewis/Pauling donor-acceptor bonding and open chemical reaction composition.

All three foundational definitions are preserved verbatim:
- **Information** is consequential differentiation.
- **Intelligence** is the organization of information.
- **Wisdom** is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.

---

## 1. Unified Compositional Structure & Quotient Invariance (`GRF/SubstanceConstitution.lean`)

Rather than supplying two independent relations over pre-existing elements, we start from **one compositional interface structure**:
- `PortProfile k` (`donor, acceptor : Fin k → Nat`) — channel-typed interface signature over `k` selective port types;
- `FitsAt p q c := 0 < p.donor c ∧ 0 < q.acceptor c` — **relational fitting** (modal compatibility between a donor port and an acceptor port, independent of whether a step actually runs);
- `contract p q c` / `ValidTerm.comp` — **processual articulation**, consuming one `(donor c, acceptor c)` bond pair to produce a composite external interface `evalIface baseIface (.comp t₁ t₂ c)`.

Full contextual indistinguishability `CtxIndist p q` compares all multi-step channel capacities (`CanBindDonors p c m`, `CanBindAcceptors p c m`) and matches port counts constructively (`ctxIndist_iff_counts`). A **constituted derivative substance** (`IsDerivedSubstance baseIface t`) is a valid composite derivation whose contextual interface is strictly novel relative to every elementary base constituent `∀ b : Base, CtxApart (evalIface baseIface t) (baseIface b)`.

### Core Theorems (`0` `Classical.choice`)

1. **`c2_constituted_substance_quotient_invariance` (`['propext']`):**
   - `CtxIndist` is an exact congruence on both relational fitting `FitsAt` (`fitsAt_congr`) and processual articulation `contract` (`contract_congr`);
   - `IsDerivedSubstance` is strictly invariant across all `CtxIndist`-equivalent valid terms (`isDerivedSubstance_congr`), resolving the earlier failure where substancehood was not quotient-invariant;
   - `liftDerivedSubstance : SubstanceQuot baseIface → Prop` lifts `IsDerivedSubstance` canonically onto the indistinguishability quotient.
2. **Counterexample `CE121` (`c2_ce121_adduct_substance_without_persistence_recurrence_or_activity`, `['propext']`):**
   Models Lewis acid-base coordination `NH₃ + BF₃ → H₃N–BF₃` (`k = 1`, `nh3 = (1,0)`, `bf3 = (0,1)`). The composite `lewisAdduct` derives interface `(0,0)` (`IsDerivedSubstance`), fails self-idempotence (`¬ Fits adduct adduct`), and exhibits zero further interactive capacity (`∀ u, ¬ Fits adduct u ∧ ¬ Fits u adduct`).
3. **Counterexample `CE122` (`c2_ce122_fitting_vs_articulation_and_joint_necessity`, `['propext']`):**
   Eliminates the prior `art`-selectivity loophole and separates possibility from realization:
   - *(a) Fitting ≠ Actual Articulation:* Inside linear pool `{NH₃, BF₃, BCl₃}`, BOTH `(NH₃, BF₃)` and `(NH₃, BCl₃)` fit initially (`Fits`), yet after linear consumption of `NH₃` into `H₃N–BF₃`, the post-reaction pool `[adduct(0,0), BCl₃(0,1)]` has zero fitted pairs (`(NH₃, BCl₃)` was fitted yet unrealized);
   - *(b) No `art` Selectivity Loophole (`k = 0`):* Because articulation requires `FitsAt`, eliminating selective port types (`k = 0`) collapses all `PortProfile 0` elements into one `CtxIndist` class and yields zero derived substances over every `Base`;
   - *(c) Fitting Without Composition:* Uncomposed `nh3` and `bf3` satisfy `Fits` and `CtxApart` yet fail `IsDerivedSubstance` (`lewis_comp_zero`).
4. **Counterexample `CE123` (`c2_ce123_multi_step_derivative_participation_without_hasForm`, `[]` — `0` axioms):**
   Models two-channel sequential synthesis (`donorA(d:[1,0],a:[0,0])`, `bridgeAB(d:[0,1],a:[1,0])`, `acceptorB(d:[0,0],a:[0,1])`). `donorA` and `acceptorB` cannot fit directly; composing `donorA ⋆₀ bridgeAB` constitutes a non-idempotent intermediate `stepMidTerm` (`IsDerivedSubstance ∧ ¬ Fits mid mid`), which then bonds on channel `1` with `acceptorB` to constitute the novel closed substance `stepFinalTerm` without any `hasForm : Bool`.

---

## 2. Foundation Zero Obstructions, History Abstraction & Underdetermination (`GRF/SubstanceObstructions.lean`)

5. **Counterexample `CE124` (`c2_ce124_two_sorted_reentry_obstruction`, `['propext']`):**
   Shows why uncoupled two-sorted relation/occurrence models (`TwoSortedRP P O`) fail re-entry (`O`-relabeling invariance + `Fin 3 ↛ Fin 2` injective impossibility), motivating the unified compositional structure of Section 1.
6. **Counterexample `CE125` (`c2_ce125_ambiguous_composition_congruence_obstruction`, `[]` — `0` axioms):**
   Shows that even on one shared interface type `PortProfile 1`, breaking compositional congruence via non-deterministic `ambigStep` (`prof00` vs `prof11` from identical inputs) destroys quotient determinacy.
7. **Counterexample `CE126` (`c2_ce126_compositional_history_abstraction_and_associativity`, `['propext', 'Quot.sound']`):**
   Replaces the prior over-interpreted Cantor diagonal claim with genuine compositional associativity and history abstraction: `stepFinalTerm := (donorA ⋆₀ bridgeAB) ⋆₁ acceptorB` and `stepRightTerm := donorA ⋆₀ (bridgeAB ⋆₁ acceptorB)` are distinct valid derivation trees (`stepFinalTerm ≠ stepRightTerm`) that satisfy `CtxIndist` and collapse to the exact same quotient class in `SubstanceQuot stepIface`, proving lossy history reconstruction (`¬ ∃ dec : SubstanceQuot → RawTerm`, connecting directly to Phase Z `CE79` and Phase A2 `CE101`).
8. **Counterexample `CE127` (`c2_ce127_monoid_extensional_underdetermination`, `[]` — `0` axioms):**
   `PortProfile k` stands in an exact `rfl` round-trip bijection with static entity-state `MarkingState k` preserving `CtxIndist` and `IsDerivedSubstance` identically (Foundation Zero boundary extending `CE12`, `CE51`, `CE106`; open non-extensional frontier isolated as `C2_NON_EXTENSIONAL_COMPOSITION`).
