# Phase AA Proof Companion — Foundational Feasibility of Artificial Wisdom

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Lean 4 Toolchain:** Core Lean `v4.36.0` (`-DwarningAsError=true`, `0` Mathlib, `0` `sorry`/`admit`/`axiom`, **`0` new `Classical.choice`**).  
**Modules:** [`lean/GRF/AASecondOrderParticipation.lean`](../lean/GRF/AASecondOrderParticipation.lean), [`lean/GRF/AACompoundingAndTransfer.lean`](../lean/GRF/AACompoundingAndTransfer.lean).

---

## 1. Epistemological & Scope Boundary

All Phase AA Lean 4 theorems are constructive mathematical results establishing structural separability among specified abstract participation interfaces (plus one arbitrary-type bijective transport theorem, `aa8_siw_recurrent_invariant_under_bijection`, which is **not** restricted to finite types). None of these theorems constitutes empirical proof of human cognitive development, psychological wisdom, or universal metaphysics.

All **`17`** Phase AA theorems are audited in [`lean/GRF/AxiomAudit.lean`](../lean/GRF/AxiomAudit.lean) and verified by `lean/scripts/audit_lean.py`: **`5`** pure `0`-axiom `[]`, **`12`** intuitionistic choice-free (`['propext']` or `['propext', 'Quot.sound']`), **`0`** `Classical.choice`.

---

## 2. Complete Theorem Inventory (`17` Audited Theorems, `CE121–CE128` + Hardened Extensions)

### Module 1: `GRF.AASecondOrderParticipation` (`7` Audited Theorems)
1. **`aa3_closed_partsys_flattens_to_augmented_first_order`** *(axioms: `[]`)*  
   Explicit interface unfolding (`Iff.rfl`) showing a closed `PartSys S C Act Out` flattens onto augmented state `S × C` (reusing Phase Q `CE20` boundary; not a claim about open systems).
2. **`aa8_ce121_same_immediate_output_divergent_later_participation`** (**CE121**, *axioms: `['propext']`*)  
   *Scoped non-identifiability illustration:* `sysCrutch` and `sysScaffold` match on immediate Boolean output (`true = true`) and next task label (`task1`) yet diverge on post-reconditioning `soloRel` `IsSIW_Recurrent`. Does not model shared model weights or empirical learning.
3. **`aa8_ce122_second_order_manipulation_diminishes_possibilities`** (**CE122** precursor, *axioms: `['propext']`*)  
   Uncoupled conjunction preserved for identifier continuity; superseded in mechanical coupling by #6 below.
4. **`aa8_ce123_output_repair_vs_condition_correction`** (**CE123** precursor, *axioms: `[]`*)  
   Minimal six-`rfl` illustration preserved for identifier continuity (`evalUnderCond` ignored `taskIdx`); superseded by balanced positive/negative rule-repair proof #7 below.
5. **`aa8_ce124_repeated_assisted_success_erodes_independent_capacity`** (**CE124**, *axioms: `[]`*)  
   *Scoped coexistence illustration:* proves coexistence of recurrent `assistedSuccessRel`, stagnant `depRemovedSoloRel` (`¬ IsSIW_Recurrent`), and terminal vertex `completedExit` with no outgoing edge. Does not model pre-assistance competence or causal erosion.
6. **`aa3_coupled_controller_recond_manipulation_vs_benign`** *(hardened AA3/AA8 #2, axioms: `['propext']`)*  
   Constructs `mkControlledPartSys` where `recond c s a c'` is mechanically defined by `ctrl.op c (obs s a) = some c'`. Proves that the exact same `InfoOrg` controllers (`manipOrg` and `benignCtrlOrg`) satisfying `IsCoupledInfoOrg` directly drive the manipulative capture (stripping `.exitInquiry` and `IsSIW_Recurrent`) vs. benign reconditioning (preserving both).
7. **`aa3_rule_repair_vs_output_lookup_balanced_tasks`** *(hardened AA3/AA8 #3, axioms: `['propext']`)*  
   On independently specified balanced positive/negative `parityMatchTruth : Bool × Bool → Bool`, `.flawedRule` passes both negatives and fails both positives; `lookupPatchSeen` patches seen `(false, false)` but fails unseen `(true, true)`; `condRepairStep` matches `parityMatchTruth` everywhere; and `fullFiniteTableRival` also matches everywhere (honest finite-table rival).

### Module 2: `GRF.AACompoundingAndTransfer` (`10` Audited Theorems)
8. **`aa8_ce125_compounding_relational_fitness_role_constitution`** (**CE125** precursor, *axioms: `['propext', 'Quot.sound']`*)  
   Illustrative enum-branched precursor (whose Bool pruning witness reverses accepted Phase B2 `optional_expansion_can_erase_differentiation`); superseded in mechanical derivation by #14 below.
9. **`aa8_ce126_local_fitting_fails_global_composition_and_echo_chamber`** (**CE126** precursor, *axioms: `['propext', 'Quot.sound']`*)  
   Preserved conjunction of locally recurrent dyads, stipulated singleton `echoChamberComp`, `indepEvidenceComp`, and strict Pareto incomparability of `profFastCrutch` vs. `profWiseCultiv`; strengthened by #13 and #15 below.
10. **`aa8_siw_recurrent_invariant_under_bijection`** *(general transport, axioms: `[]`)*  
    Arbitrary-type theorem (`{X Y : Type}`): any relation-preserving bijection `(f, g)` transports `IsSIW_Recurrent Rx → IsSIW_Recurrent Ry`.
11. **`aa8_ce127_representation_invariance_and_quotient_loss`** (**CE127** precursor, *axioms: `['propext', 'Quot.sound']`*)  
    Applies #10 to `Fin 4 ≃ Bool × Bool` relabeling and shows constant `qCollapse` collapses both `assistedSuccessRel` and `depRemovedSoloRel` onto trivial `true → true`; supplemented by independent Event-World dual #16 below.
12. **`aa8_ce128_transferable_development_vs_memory_lookup`** (**CE128** precursor, *axioms: `['propext']`*)  
    Preserved historical positive-only witness (where constant `true` also passes all `3/3` tasks); repaired by balanced 6-task theorem #17 below.
13. **`aa10_no_order_preserving_and_reflecting_scalar`** *(hardened AA10, axioms: `['propext', 'Quot.sound']`)*  
    Proves `∀ score : EvalProfile → Nat, ¬ (∀ p q, paretoLe p q ↔ score p ≤ score q)` from the linear order on `Nat` and the Pareto incomparability of `profFastCrutch` and `profWiseCultiv`. Notes explicitly that order-preserving-only utilities adopting explicit tradeoff weights remain valid.
14. **`aa4_mechanically_derived_contrast_store_compounding`** *(hardened AA4/AA8 #4, axioms: `['propext', 'Quot.sound']`)*  
    Fixed 2-slot `EvStore := Bool × Bool` where `canCritiqueFromStore st := st.1 ≠ st.2` mechanically gates `storeGovernedStep`. Proves initial `(false, false)`, equal-capacity redundant `recordEvidence (false, false) false`, and duplicate-ablated `recordEvidence (false, true) true` all block critique and fail `IsSIW_Recurrent`, whereas contrasting `recordEvidence (false, false) true` enables both. Explicitly leaves GRF exclusivity over double-loop learning open.
15. **`aa8_derived_echo_chamber_under_shared_evidence_filter`** *(hardened AA8 #5, axioms: `['propext', 'Quot.sound']`)*  
    Applies the same composition law `composeUnderEvidenceFilter localDyad1 localDyad2` under `sharedBlindSpotFilter` (`v.val = 1`, mechanically forcing a zero-escape sink and destroying `IsSIW_Recurrent`) vs. `openEvidenceFilter` (`True`, preserving `IsSIW_Recurrent`).
16. **`aa8_phase_t_event_history_dual_projection_loss`** *(hardened Phase T dual, axioms: `[]`)*  
    Independently defined zero-state `PartEventWorld` (occurrence enabling + conflict, no state-transition pullback). Both `evWorldCrutch` and `evWorldScaffold` satisfy non-trivial `immediateAssistObservable`, yet only `evWorldScaffold` admits `[.assistComplete, .soloVerify]`.
17. **`aa8_balanced_transfer_separates_constant_lookup_heuristic_principle`** *(hardened AA8 #8, axioms: `['propext']`)*  
    Tests 6 balanced `+/-` tasks (`seenPos/Neg`, `nearPos/Neg`, `farPos/Neg`): `stratConstTrue` fails all 3 negatives, `stratConstFalse` fails all 3 positives, `stratMemoryLookup` fails unseen positives `nearPos` & `farPos`, `stratNearHeuristic` fails `farPos`, and `stratRelationalPrinciple` (equivalently any ordinary domain-general inequality rule) passes all 6.
