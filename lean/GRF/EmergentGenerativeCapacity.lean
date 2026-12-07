/-
  GRF/EmergentGenerativeCapacity.lean

  Phase S6 — Constructive Discovery: Emergent Generative Capacity &
  Cross-Scale Constitution (Counterexample CE30).

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout) four positive
  generative capacities of relational fitness alongside one sharp downward-constitution
  separation (`CE30`):
    1. `s6_emergent_viability_from_nonviable_constituents` (`0` axioms):
       Two completely non-viable constituents (`IsoA`, `IsoB`, zero futures everywhere)
       become indefinitely viable together (`MutualAB`) through mutually enabling fit.
    2. `s6_emergent_differentiation_from_symmetric_parts` (`0` axioms):
       Isolated symmetric single-role parts (`SymPart`) constitute genuinely
       distinguishable roles and consequential differentiation under compatible coupling.
    3. `s6_recursive_enabling_unbounded_ladder` (`0` axioms):
       Every participation on `enablingLadder` unlocks a strictly new participation
       condition (`n + 1`) absent prior to that transition (true recursive enabling).
    4. Counterexample CE30 (`s6_cross_scale_constitution_vs_one_way_aggregation`, `0` axioms):
       Proves bidirectional macro↔micro constitutive conditioning (`CrossScaleGRF`,
       non-factorizable over macro state) cannot be reduced to one-way upward
       aggregation (`OneWayAgg`, macro state leaves micro admissibility invariant).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore

namespace GRF.EmergentGenerativeCapacity

open GRF.GRFWorldCore

/-- Non-viable isolated constituent A (zero admissible futures). -/
def IsoA : GRFSpace Bool Bool where
  Fit _ _ _ := False

/-- Non-viable isolated constituent B (zero admissible futures). -/
def IsoB : GRFSpace Bool Bool where
  Fit _ _ _ := False

/-- Mutually enabling composite system `MutualAB`: neither constituent acts alone,
    yet coupled `(false, false) ↔ (true, true)` is indefinitely viable. -/
def MutualAB : GRFSpace (Bool × Bool) Bool where
  Fit s p s' :=
    (s = (false, false) ∧ p = false ∧ s' = (true, true)) ∨
    (s = (true, true) ∧ p = true ∧ s' = (false, false))

/-- S6.1 (`0` axioms — Emergent Viability From Non-Viable Constituents, Positive Dual to CE24):
    `IsoA` and `IsoB` each have zero admissible futures anywhere, yet their coupled
    relational system `MutualAB` forms an exact viability kernel with unbounded `ReachN`. -/
theorem s6_emergent_viability_from_nonviable_constituents :
    (∀ w : Bool, ¬ HasFuture IsoA w) ∧
    (∀ w : Bool, ¬ HasFuture IsoB w) ∧
    ViableKernel MutualAB (fun s => s = (false, false) ∨ s = (true, true)) ∧
    (∀ n : Nat, ∃ s', ReachN MutualAB n (false, false) s') := by
  have hViab : ViableKernel MutualAB (fun s => s = (false, false) ∨ s = (true, true)) := by
    intro s hs
    rcases hs with h0 | h1
    · exact ⟨false, (true, true), Or.inl ⟨h0, rfl, rfl⟩, Or.inr rfl⟩
    · exact ⟨true, (false, false), Or.inr ⟨h1, rfl, rfl⟩, Or.inl rfl⟩
  refine ⟨?_, ?_, hViab, ?_⟩
  · rintro _ ⟨_, _, h⟩; exact h
  · rintro _ ⟨_, _, h⟩; exact h
  · intro n
    obtain ⟨s', hreach, _⟩ :=
      q1_viable_kernel_implies_indefinite_continuation MutualAB _ hViab (false, false) (Or.inl rfl) n
    exact ⟨s', hreach⟩

/-- Isolated degenerate single-role constituent (`ObsEquiv` everywhere). -/
def SymPart : GRFSpace Bool Bool where
  Fit _ _ _ := True

/-- Relation-matching composite coupling diagonal states `(false, false)` vs off-diagonal `(false, true)`. -/
def RelComp : GRFSpace (Bool × Bool) Bool where
  Fit s p s' := s.1 = s.2 ∧ p = false ∧ s' = s

/-- S6.2 (`0` axioms — Emergent Differentiation From Single-Role Parts):
    Even when isolated constituents `SymPart` collapse to 1 operational role (`ObsEquiv`),
    relational pairing `RelComp` constitutes distinct roles (`¬ ObsEquiv`) and differentiation. -/
theorem s6_emergent_differentiation_from_symmetric_parts :
    (∀ u v : Bool, ObsEquiv SymPart u v) ∧
    ¬ ObsEquiv RelComp (false, false) (false, true) ∧
    Differentiates RelComp (false, false) false true := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _
    constructor <;> intro _ <;> exact ⟨false, trivial⟩
  · intro hObs
    have h0 : Admissible RelComp (false, false) false :=
      ⟨(false, false), rfl, rfl, rfl⟩
    obtain ⟨_, hcontra, _⟩ := (hObs false).mp h0
    exact Bool.noConfusion hcontra
  · refine ⟨(false, false), ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨_, hcontra, _⟩
    exact Bool.noConfusion hcontra

/-- Open recursive enabling ladder: at level `n`, participations `0..n` are admissible,
    and participation `n` constitutes level `n + 1` where newly enabled condition `n + 1` opens. -/
def enablingLadder : GRFSpace Nat Nat where
  Fit n p m := p ≤ n ∧ m = n + 1

/-- S6.3 (`0` axioms — Unbounded Recursive Enabling):
    Every viable step on `enablingLadder` unlocks a strictly new enabling condition `n + 1`
    unavailable before that participation. -/
theorem s6_recursive_enabling_unbounded_ladder :
    ViableKernel enablingLadder (fun _ => True) ∧
    (∀ n : Nat, ¬ Admissible enablingLadder n (n + 1) ∧
      ∃ m : Nat, enablingLadder.Fit n n m ∧ Admissible enablingLadder m (n + 1)) := by
  refine ⟨?_, ?_⟩
  · intro n _
    exact ⟨n, n + 1, ⟨Nat.le_refl n, rfl⟩, trivial⟩
  · intro n
    refine ⟨?_, n + 1, ⟨Nat.le_refl n, rfl⟩, n + 2, ⟨Nat.le_refl (n + 1), rfl⟩⟩
    rintro ⟨_, hle, _⟩
    exact Nat.not_succ_le_self n hle

/-- Cross-scale reciprocal system `(micro, macro)`: macro state `s.2` reconditions micro admissibility. -/
def CrossScaleGRF : GRFSpace (Bool × Bool) Bool where
  Fit s p s' :=
    (s.2 = false ∧ p = false ∧ s' = (true, true)) ∨
    (s.2 = true ∧ p = true ∧ s' = (false, false))

/-- Purely bottom-up one-way aggregation: macro state `s.2` has zero effect on admissibility. -/
def OneWayAgg : GRFSpace (Bool × Bool) Bool where
  Fit s p s' := s.1 = false ∧ p = false ∧ s' = (true, true)

/-- Counterexample CE30 (`0` axioms — Cross-Scale Constitution Strictly Exceeds One-Way Aggregation):
    1. In `CrossScaleGRF`, macro context flips which participations are micro-admissible
       (`¬ Admissible (false, false) true ∧ Admissible (false, true) true`);
    2. NO macro-independent one-way micro model can match `CrossScaleGRF`;
    3. In `OneWayAgg`, macro context leaves admissibility invariant across all `(m, M1), (m, M2)`. -/
theorem s6_cross_scale_constitution_vs_one_way_aggregation :
    (¬ Admissible CrossScaleGRF (false, false) true ∧
      Admissible CrossScaleGRF (false, true) true) ∧
    (¬ ∃ microG : GRFSpace Bool Bool, ∀ m M p,
      Admissible CrossScaleGRF (m, M) p ↔ Admissible microG m p) ∧
    (∀ m M1 M2 p : Bool,
      Admissible OneWayAgg (m, M1) p ↔ Admissible OneWayAgg (m, M2) p) := by
  have hNot : ¬ Admissible CrossScaleGRF (false, false) true := by
    rintro ⟨_, ⟨_, hcontra, _⟩ | ⟨hcontra, _⟩⟩ <;> exact Bool.noConfusion hcontra
  have hYes : Admissible CrossScaleGRF (false, true) true :=
    ⟨(false, false), Or.inr ⟨rfl, rfl, rfl⟩⟩
  refine ⟨⟨hNot, hYes⟩, ?_, ?_⟩
  · rintro ⟨microG, hEq⟩
    have hMicro : Admissible microG false true := (hEq false true true).mp hYes
    exact hNot ((hEq false false true).mpr hMicro)
  · intro _ _ _ _
    constructor <;> rintro ⟨s', hf⟩ <;> exact ⟨s', hf⟩

end GRF.EmergentGenerativeCapacity
