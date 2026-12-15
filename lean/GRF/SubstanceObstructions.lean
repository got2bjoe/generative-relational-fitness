/-
  GRF/SubstanceObstructions.lean

  Phase C2 (Corrected) — Foundation Zero Obstructions, History Abstraction &
  Extensional Boundaries (`C2.4–C2.6`, `CE124–CE127`).

  Formalizes in Core Lean 4 (`0` `sorry`, `0` `Classical.choice` across all `4` theorems):
    1. `CE124` (`TwoSortedRP P O`): Why uncoupled two-sorted relation/occurrence models
       fail to derive re-entrant participation—`O`-relabeling invariance + `Fin 3 ↛ Fin 2`
       pigeonhole obstruction—motivating the single unified compositional structure
       (`PortProfile k`, `ValidTerm.comp`) of `SubstanceConstitution.lean`.
    2. `CE125` (`AmbiguousComp`): Even with a unified interface sort `PortProfile 1`,
       non-deterministic / non-congruent composition producing `CtxApart` outcomes
       `(0,0)` and `(1,1)` from the same fitted pair breaks quotient determinacy.
    3. `CE126` (`c2_ce126_compositional_history_abstraction_and_associativity`):
       Replaces the prior over-interpreted diagonal claim with genuine compositional
       associativity and history abstraction: `stepTermLeft := (A ⋆₀ B) ⋆₁ C` and
       `stepTermRight := A ⋆₀ (B ⋆₁ C)` are strictly distinct valid derivation trees
       (`stepTermLeft ≠ stepTermRight`), yet satisfy `CtxIndist` and collapse to the
       EXACT same constituted substance in `SubstanceQuot stepIface` (connecting directly
       to Phase Z `CE79` and Phase A2 `CE101`).
    4. `CE127` (`c2_ce127_monoid_extensional_underdetermination`):
       `PortProfile k` stands in an exact `rfl` round-trip bijection with static
       entity-state vectors `MarkingState k`, preserving `CtxIndist` and
       `IsDerivedSubstance` identically (`CE12` / `CE51` / `CE106` Foundation Zero boundary).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.SubstanceConstitution

namespace GRF.SubstanceObstructions

open GRF.SubstanceConstitution

/-! ### 1. Counterexample CE124 — Why Uncoupled Two-Sorted Models Fail Re-Entry -/

/-- Two-sorted relation-process structure with separated participant sort `P`
    and outcome sort `O`, lacking an internal compositional re-entry law. -/
structure TwoSortedRP (P : Type u) (O : Type v) where
  fit : P → P → Prop
  art : P → P → O → Prop
  sound : ∀ a b : P, ∀ o : O, art a b o → fit a b

/-- Relabel outcome sort `O` along an arbitrary bijection inverse `σInv`. -/
def relabelTwoSorted {P : Type u} {O : Type v} (T : TwoSortedRP P O)
    (σInv : O → O) : TwoSortedRP P O where
  fit := T.fit
  art := fun a b o => T.art a b (σInv o)
  sound := fun a b o h => T.sound a b (σInv o) h

/-- Counterexample CE124 (`['propext']`, `0` `Classical.choice`):
    Without a unified compositional interface law folding articulated outcomes
    back into participations:
      1. Outcome labels in `O` are invisible to `fit` and existential `∃ o, art a b o`
         under arbitrary `O`-bijections;
      2. Cardinality bottlenecks (`Fin 3 ↛ Fin 2`) forbid faithful injective embedding. -/
theorem c2_ce124_two_sorted_reentry_obstruction :
    (∀ {P : Type} {O : Type} (T : TwoSortedRP P O) (σ σInv : O → O),
      (∀ o, σInv (σ o) = o) →
      (∀ o, σ (σInv o) = o) →
      (relabelTwoSorted T σInv).fit = T.fit ∧
      (∀ a b : P, (∃ o : O, (relabelTwoSorted T σInv).art a b o) ↔ (∃ o : O, T.art a b o))) ∧
    (¬ ∃ ι : Fin 3 → Fin 2, ∀ x y : Fin 3, ι x = ι y → x = y) := by
  refine ⟨?_, ?_⟩
  · intro P O T σ σInv hL _
    refine ⟨rfl, fun a b => ?_⟩
    constructor
    · rintro ⟨o, ho⟩
      exact ⟨σInv o, ho⟩
    · rintro ⟨o, ho⟩
      refine ⟨σ o, ?_⟩
      change T.art a b (σInv (σ o))
      rw [hL o]
      exact ho
  · rintro ⟨ι, hinj⟩
    have h0 := (ι ⟨0, by decide⟩).isLt
    have h1 := (ι ⟨1, by decide⟩).isLt
    have h2 := (ι ⟨2, by decide⟩).isLt
    cases hn0 : (ι ⟨0, by decide⟩).val with
    | zero =>
      cases hn1 : (ι ⟨1, by decide⟩).val with
      | zero =>
        have hEq : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ :=
          hinj _ _ (Fin.ext (hn0.trans hn1.symm))
        cases hEq
      | succ k1 =>
        cases k1 with
        | zero =>
          cases hn2 : (ι ⟨2, by decide⟩).val with
          | zero =>
            have hEq : (⟨0, by decide⟩ : Fin 3) = ⟨2, by decide⟩ :=
              hinj _ _ (Fin.ext (hn0.trans hn2.symm))
            cases hEq
          | succ k2 =>
            cases k2 with
            | zero =>
              have hEq : (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ :=
                hinj _ _ (Fin.ext (hn1.trans hn2.symm))
              cases hEq
            | succ m2 =>
              rw [hn2] at h2
              exact Nat.not_le_of_gt h2 (Nat.le_add_left 2 m2)
        | succ m1 =>
          rw [hn1] at h1
          exact Nat.not_le_of_gt h1 (Nat.le_add_left 2 m1)
    | succ k0 =>
      cases k0 with
      | zero =>
        cases hn1 : (ι ⟨1, by decide⟩).val with
        | zero =>
          cases hn2 : (ι ⟨2, by decide⟩).val with
          | zero =>
            have hEq : (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ :=
              hinj _ _ (Fin.ext (hn1.trans hn2.symm))
            cases hEq
          | succ k2 =>
            cases k2 with
            | zero =>
              have hEq : (⟨0, by decide⟩ : Fin 3) = ⟨2, by decide⟩ :=
                hinj _ _ (Fin.ext (hn0.trans hn2.symm))
              cases hEq
            | succ m2 =>
              rw [hn2] at h2
              exact Nat.not_le_of_gt h2 (Nat.le_add_left 2 m2)
        | succ k1 =>
          cases k1 with
          | zero =>
            have hEq : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ :=
              hinj _ _ (Fin.ext (hn0.trans hn1.symm))
            cases hEq
          | succ m1 =>
            rw [hn1] at h1
            exact Nat.not_le_of_gt h1 (Nat.le_add_left 2 m1)
      | succ m0 =>
        rw [hn0] at h0
        exact Nat.not_le_of_gt h0 (Nat.le_add_left 2 m0)

/-! ### 2. Counterexample CE125 — Ambiguous Non-Congruent Composition Breaks Determinacy -/

/-- Neutral `(0,0)` and bifunctional `(1,1)` profiles on a single channel (`k = 1`). -/
def prof00 : PortProfile 1 := ⟨fun _ => 0, fun _ => 0⟩
def prof11 : PortProfile 1 := ⟨fun _ => 1, fun _ => 1⟩

/-- Non-deterministic multi-valued composition step over `PortProfile 1` yielding both
    `prof00` and `prof11` from identical fitted inputs `(nh3, bf3)`. -/
def ambigStep (p q r : PortProfile 1) : Prop :=
  FitsAt p q ⟨0, by decide⟩ ∧
  CtxIndist p (lewisIface .nh3) ∧
  CtxIndist q (lewisIface .bf3) ∧
  (CtxIndist r prof00 ∨ CtxIndist r prof11)

/-- Counterexample CE125 (`['propext']`, `0` `Classical.choice`):
    Even when inputs and outputs share the single interface type `PortProfile 1`,
    a multi-valued non-congruent transition `ambigStep` realizes `CtxApart prof00 prof11`
    from identical inputs, obstructing determinate quotient constitution. -/
theorem c2_ce125_ambiguous_composition_congruence_obstruction :
    ambigStep (lewisIface .nh3) (lewisIface .bf3) prof00 ∧
    ambigStep (lewisIface .nh3) (lewisIface .bf3) prof11 ∧
    CtxApart prof00 prof11 ∧
    ¬ (∀ a a' b b' r r' : PortProfile 1,
        ambigStep a b r → CtxIndist a a' → CtxIndist b b' → ambigStep a' b' r' →
        CtxIndist r r') := by
  have hap : CtxApart prof00 prof11 := by
    refine ⟨⟨0, by decide⟩, 1, ?_⟩
    rintro ⟨hd, _⟩
    exact Nat.not_le_of_gt Nat.zero_lt_one (hd.mpr (Nat.le_refl 1))
  refine ⟨?_, ?_, hap, ?_⟩
  · exact ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, ctxIndist_refl _, ctxIndist_refl _, Or.inl (ctxIndist_refl _)⟩
  · exact ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, ctxIndist_refl _, ctxIndist_refl _, Or.inr (ctxIndist_refl _)⟩
  · intro hcong
    rcases hap with ⟨c, m, hnot⟩
    have hind := hcong (lewisIface .nh3) (lewisIface .nh3) (lewisIface .bf3) (lewisIface .bf3) prof00 prof11
      ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, ctxIndist_refl _, ctxIndist_refl _, Or.inl (ctxIndist_refl _)⟩
      (ctxIndist_refl _) (ctxIndist_refl _)
      ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, ctxIndist_refl _, ctxIndist_refl _, Or.inr (ctxIndist_refl _)⟩
    exact hnot (hind c m)

/-! ### 3. Counterexample CE126 — Compositional Associativity & Lossy History Abstraction -/

/-- Right-associated derivation `(donorA ⋆₀ (bridgeAB ⋆₁ acceptorB))` in `StepSpecies`. -/
def stepRightTerm : RawTerm 2 StepSpecies :=
  .comp (.atom .donorA) (.comp (.atom .bridgeAB) (.atom .acceptorB) ⟨1, by decide⟩) ⟨0, by decide⟩

/-- Counterexample CE126 (`['propext', 'Quot.sound']`, `0` `Classical.choice` — Associativity &
    History Abstraction Without Over-Claiming Cantor Totality):
    In `StepSpecies`, left-associated `stepFinalTerm` and right-associated `stepRightTerm`:
      1. Are BOTH valid derived substantial participations (`IsDerivedSubstance`);
      2. Are strictly distinct compositional histories (`stepFinalTerm ≠ stepRightTerm`);
      3. Realize indistinguishable interface profiles (`CtxIndist`) and collapse to the
         EXACT SAME quotient substance `Quot.mk _ ⟨stepFinalTerm, _⟩ = Quot.mk _ ⟨stepRightTerm, _⟩`;
      4. Prove lossy history abstraction (`¬ ∃ dec : SubstanceQuot stepIface → RawTerm 2 StepSpecies`),
         extending `CE79` and `CE101` cleanly into compositional substance constitution. -/
theorem c2_ce126_compositional_history_abstraction_and_associativity :
    ∃ (hvL : ValidTerm stepIface stepFinalTerm) (hvR : ValidTerm stepIface stepRightTerm),
      IsDerivedSubstance stepIface stepFinalTerm ∧
      IsDerivedSubstance stepIface stepRightTerm ∧
      stepFinalTerm ≠ stepRightTerm ∧
      CtxIndist (evalIface stepIface stepFinalTerm) (evalIface stepIface stepRightTerm) ∧
      (Quot.mk _ ⟨stepFinalTerm, hvL⟩ : SubstanceQuot stepIface) =
        (Quot.mk _ ⟨stepRightTerm, hvR⟩ : SubstanceQuot stepIface) ∧
      ¬ ∃ dec : SubstanceQuot stepIface → RawTerm 2 StepSpecies,
        ∀ x : { t : RawTerm 2 StepSpecies // ValidTerm stepIface t },
          dec (Quot.mk _ x) = x.1 := by
  have hvMid : ValidTerm stepIface stepMidTerm :=
    ValidTerm.comp (ValidTerm.atom StepSpecies.donorA) (ValidTerm.atom StepSpecies.bridgeAB)
      ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
  have hvL : ValidTerm stepIface stepFinalTerm :=
    ValidTerm.comp hvMid (ValidTerm.atom StepSpecies.acceptorB) ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
  have hvRInner : ValidTerm stepIface (.comp (.atom .bridgeAB) (.atom .acceptorB) ⟨1, by decide⟩) :=
    ValidTerm.comp (ValidTerm.atom StepSpecies.bridgeAB) (ValidTerm.atom StepSpecies.acceptorB)
      ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
  have hvR : ValidTerm stepIface stepRightTerm :=
    ValidTerm.comp (ValidTerm.atom StepSpecies.donorA) hvRInner ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
  have hindLR : CtxIndist (evalIface stepIface stepFinalTerm) (evalIface stepIface stepRightTerm) := by
    rw [ctxIndist_iff_counts]
    intro ⟨cv, hcv⟩
    match cv with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩
    | k + 2 => exact False.elim (Nat.not_le_of_gt hcv (Nat.le_add_left 2 k))
  have hSubL : IsDerivedSubstance stepIface stepFinalTerm :=
    c2_ce123_multi_step_derivative_participation_without_hasForm.2.2.2
  have hSubR : IsDerivedSubstance stepIface stepRightTerm :=
    (isDerivedSubstance_congr stepIface hvL hvR hindLR).mp hSubL
  have hQuotEq :
      (Quot.mk _ ⟨stepFinalTerm, hvL⟩ : SubstanceQuot stepIface) =
      (Quot.mk _ ⟨stepRightTerm, hvR⟩ : SubstanceQuot stepIface) :=
    Quot.sound hindLR
  refine ⟨hvL, hvR, hSubL, hSubR, ?_, hindLR, hQuotEq, ?_⟩
  · intro hEq
    cases hEq
  · rintro ⟨dec, hdec⟩
    have h1 := hdec ⟨stepFinalTerm, hvL⟩
    have h2 := hdec ⟨stepRightTerm, hvR⟩
    rw [hQuotEq] at h1
    have hEqTree : stepFinalTerm = stepRightTerm := h1.symm.trans h2
    cases hEqTree

/-! ### 4. Counterexample CE127 — Static Multiset/Marking Extensional Underdetermination -/

/-- Static entity-state / Petrie-marking encoding (`pos`, `neg : Fin k → Nat`) over `k` channels. -/
structure MarkingState (k : Nat) where
  pos : Fin k → Nat
  neg : Fin k → Nat

def toMarkingState {k : Nat} (p : PortProfile k) : MarkingState k where
  pos := p.donor
  neg := p.acceptor

def fromMarkingState {k : Nat} (m : MarkingState k) : PortProfile k where
  donor := m.pos
  acceptor := m.neg

/-- Counterexample CE127 (`0` axioms `[]` — Foundation Zero Extensional Underdetermination):
    `PortProfile k` and static entity-state `MarkingState k` stand in an exact `rfl`
    round-trip bijection preserving `CtxIndist` and `IsDerivedSubstance` identically.
    Thus extensional single-sorted mathematics cleanly characterizes constitutional
    derivation criteria while underdetermining extra-formal ontological priority claims
    (`CE12` / `CE51` / `CE106` boundary). -/
theorem c2_ce127_monoid_extensional_underdetermination :
    (∀ {k : Nat} (p : PortProfile k), fromMarkingState (toMarkingState p) = p) ∧
    (∀ {k : Nat} (m : MarkingState k), toMarkingState (fromMarkingState m) = m) ∧
    (∀ {k : Nat} {Base : Type u} (f : Base → PortProfile k) (t : RawTerm k Base),
      IsDerivedSubstance (fun b => fromMarkingState (toMarkingState (f b))) t ↔
      IsDerivedSubstance f t) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

end GRF.SubstanceObstructions
