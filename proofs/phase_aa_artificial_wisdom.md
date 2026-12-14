# Phase AA Proof Companion — Foundational Feasibility of Artificial Wisdom

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Lean 4 Toolchain:** Core Lean `v4.36.0` (`-DwarningAsError=true`, `0` Mathlib, `0` `sorry`/`admit`/`axiom`, **`0` new `Classical.choice`**).  
**Modules:** [`lean/GRF/AASecondOrderParticipation.lean`](../lean/GRF/AASecondOrderParticipation.lean), [`lean/GRF/AACompoundingAndTransfer.lean`](../lean/GRF/AACompoundingAndTransfer.lean).

---

## 1. Epistemological & Scope Boundary

All Phase AA Lean 4 proofs are **finite, constructive mathematical witnesses and counterexamples** establishing structural distinguishability among operational participation mechanisms. They do **not** constitute empirical proof of human cognitive development, psychological transfer, or universal metaphysics.

Every theorem is audited in [`lean/GRF/AxiomAudit.lean`](../lean/GRF/AxiomAudit.lean) via `#print axioms` and verified by `lean/scripts/audit_lean.py` with **zero `Classical.choice`** dependencies.

---

## 2. Theorem & Counterexample Inventory (`CE121–CE128`, `10` Audited Theorems)

### Module 1: `GRF.AASecondOrderParticipation`
1. **`aa3_closed_partsys_flattens_to_augmented_first_order`** *(0 axioms)*  
   Exact round-trip equivalence (`Iff.rfl`) showing that any closed second-order participation system `PartSys S C Act Out` flattens losslessly onto an augmented first-order transition relation `flattenPartStep` on `S × C`. Explicitly preserves Phase Q `CE20`'s rival boundary so Phase AA never overclaims ontological irreducibility of closed second-order state machines.
2. **`aa8_ce121_same_immediate_output_divergent_later_participation`** (**CE121**, AA8 #1, AA5)  
   Constructs `sysCrutch` and `sysScaffold` over `TaskState × CrutchCond × InquiryAct`. Both produce identical immediate output (`true = true`) and identical immediate transition (`task0 → task1`) from `.openInit`, yet after reconditioning, `soloRel sysScaffold isSoloInquiryAct .indepReady` satisfies `IsSIW_Recurrent` while `soloRel sysCrutch isSoloInquiryAct .depCrutch` fails `IsSIW_Recurrent`.
3. **`aa8_ce122_second_order_manipulation_diminishes_possibilities`** (**CE122**, AA8 #2, AA3, AA11)  
   Proves `IsCoupledInfoOrg manipOrg` holds for the manipulative controller while `sysManip` genuinely reconditions `openAgency → captured`, stripping `exitInquiry` (`¬ sysManip.adm .captured .task1 .exitInquiry`) and collapsing unassisted `IsSIW_Recurrent`, contrasted with `sysBenignRecond` which preserves exit, verification, and `IsSIW_Recurrent`.
4. **`aa8_ce123_output_repair_vs_condition_correction`** (**CE123**, AA8 #3, AA3)  
   From the identical initial error (`evalUnderCond .flawedRule 0 = false`, `1 = false`), `outputOnlyPatch` fixes seen task `0` (`true`) while failing unseen held-out task `1` (`false`), whereas `condRepairStep` updates `.flawedRule → .repairedRule` and fixes both seen task `0` and unseen task `1` (`true`).
5. **`aa8_ce124_repeated_assisted_success_erodes_independent_capacity`** (**CE124**, AA8 #6, AA10, AA11)  
   `assistedSuccessRel` satisfies `IsSIW_Recurrent` (`100%` alternating assisted loop), yet removing the assistant yields `depRemovedSoloRel` (`¬ IsSIW_Recurrent`). Contrasted with `terminalCompletionRel`, which reaches `completedExit` cleanly in one step with no forced ongoing engagement (`∀ w, ¬ terminalCompletionRel .completedExit w`).

### Module 2: `GRF.AACompoundingAndTransfer`
6. **`aa8_ce125_compounding_relational_fitness_role_constitution`** (**CE125**, AA8 #4, AA4)  
   Proves that neither `initialNoCritique` nor the equal-size `flatMemoryControl` ablation satisfies `IsSIW_Recurrent`, whereas `constitutedCritique` (enabled by earlier fitting differentiation) satisfies `IsSIW_Recurrent`. Also proves non-monotonicity in option count: `prunedToggleRel ⊂ noisyAllRel` (`2` vs. `4` edges on `Bool`), yet `¬ IsSIW_Recurrent noisyAllRel` while `IsSIW_Recurrent prunedToggleRel`.
7. **`aa8_ce126_local_fitting_fails_global_composition_and_echo_chamber`** (**CE126**, AA8 #5, AA10, AA11)  
   Both `localDyad1` and `localDyad2` satisfy `IsSIW_Recurrent` locally, yet their correlated-evidence `echoChamberComp` fails `IsSIW_Recurrent` globally (contrasted with `indepEvidenceComp`, which preserves `IsSIW_Recurrent`). Simultaneously proves strict Pareto incomparability of `profFastCrutch = ⟨95, 30, 25⟩` and `profWiseCultiv = ⟨75, 85, 90⟩` under `paretoDominates`.
8. **`aa8_siw_recurrent_invariant_under_bijection`** *(0 axioms, general theorem)*  
   Proves for arbitrary types `X, Y` and any relation-preserving bijection `(f, g)` that `IsSIW_Recurrent Rx → IsSIW_Recurrent Ry`.
9. **`aa8_ce127_representation_invariance_and_quotient_loss`** (**CE127**, AA8 #7)  
   Instantiates `aa8_siw_recurrent_invariant_under_bijection` across `Fin 4 ≃ Bool × Bool` (`repFin4` vs. `repEventPair`), while proving that the non-bijective quotient `qCollapse` merges `assistedSuccessRel` and `depRemovedSoloRel` onto the identical trivial quotient relation (`true → true`), erasing `IsSIW_Recurrent` and the dependency distinction.
10. **`aa8_ce128_transferable_development_vs_memory_lookup`** (**CE128**, AA8 #8)  
    Separates three unaided strategies across `tSeen`, `tNear`, and `tFar`: `stratMemoryLookup` (`1/3`, `0/2` held-out), `stratNearHeuristic` (`2/3`, `1/2` held-out), and `stratRelationalPrinciple` (`3/3`, `2/2` held-out).
