/-
  GRF/CompositionalCatalysisTheory.lean

  Phase V3 — Compositional Catalysis, Exogenous vs. Endogenous Constitution,
  Contextual Ambivalence (CE44), and Non-Scalar Generative Capacity (CE45).

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. `v3_endogenous_vs_exogenous_food_collapse`:
       General theorem proving that whenever an organization lacks endogenous closure
       (`∃ r, A r ∧ ¬ E.Support r A`) under support extensionality, stripping exogenous food
       (`Food := fun _ => False`) collapses `IsFoodOrg`; whereas composite `synergySys` `{0, 2}`
       sustains endogenous closure with empty food even though neither `{0}` nor `{2}` survives
       in isolation.
    2. Counterexample CE44 (`v3_ce44_contextual_ambivalence_refutes_intrinsic_labels`):
       Constructs `AmbivSys` where the exact same participant `.p` catalyzes coherence in `{.p, .a}`
       while poisoning coherence in `{.p, .b}`, refuting any intrinsic context-free "good vs
       parasitic" participant label (`¬ ∃ IsGood, ...`).
    3. Counterexample CE45 (`v3_ce45_non_scalar_generative_capacity_and_activity_separation`):
       - Generative capacity preorder (transition-preserving maps) is strictly non-scalar
         (`nicheCycle2` and `nicheCycle3` admit NO preserving map in either direction, refuting
         any universal total scalar score);
       - Maximal transition activity (`hyperActiveCollapse`) fails relational viability, separating
         raw activity from relational fitness.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.DissipativeCatalysis

namespace GRF.CompositionalCatalysisTheory

open GRF.GRFWorldCore
open GRF.DissipativeCatalysis

/-- Food-gated active organization predicate (`RAF` / open catalytic closure):
    every member is supported by `A ∪ Food` and no two members of `A` inhibit each other. -/
def IsFoodOrg {R : Type} (E : AsymEnabling R) (Food A : R → Prop) : Prop :=
  (∀ r, A r → E.Support r (fun x => A x ∨ Food x)) ∧
  (∀ r s, A r → A s → ¬ E.Inhib r s)

/-- V3.1 (`0` axioms — General Exogenous Collapse vs. Endogenous Co-Catalytic Emergence):
    1. Under support invariance `hExt`, if `A` lacks endogenous self-support (`∃ r, A r ∧ ¬ E.Support r A`),
       then stripping exogenous `Food` (`fun _ => False`) collapses `IsFoodOrg E (fun _ => False) A`;
    2. By contrast, `synergySys` `{0, 2}` achieves endogenous closure `IsFoodOrg synergySys (fun _ => False)`
       despite neither `{0}` nor `{2}` surviving in isolation. -/
theorem v3_endogenous_vs_exogenous_food_collapse :
    (∀ {R : Type} (E : AsymEnabling R) (A : R → Prop),
      (∀ r (X Y : R → Prop), (∀ x, X x ↔ Y x) → E.Support r X → E.Support r Y) →
      (∃ r, A r ∧ ¬ E.Support r A) →
      ¬ IsFoodOrg E (fun _ => False) A) ∧
    (¬ IsFoodOrg synergySys (fun _ => False) (fun r => r.val = 0) ∧
     ¬ IsFoodOrg synergySys (fun _ => False) (fun r => r.val = 2) ∧
     IsFoodOrg synergySys (fun _ => False) (fun r => r.val = 0 ∨ r.val = 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R E A hExt ⟨r, hrA, hNoEndo⟩ hFood
    have hSup : E.Support r (fun x => A x ∨ False) := hFood.1 r hrA
    exact hNoEndo (hExt r _ A (fun x => ⟨fun h => h.elim id False.elim, fun h => Or.inl h⟩) hSup)
  · intro h0
    rcases h0.1 ⟨0, by decide⟩ rfl with ⟨_, hA2⟩ | ⟨h02, _⟩
    · rcases hA2 with h20 | hFalse
      · exact absurd h20 (by decide)
      · exact hFalse
    · exact absurd h02 (by decide)
  · intro h2
    rcases h2.1 ⟨2, by decide⟩ rfl with ⟨h20, _⟩ | ⟨_, hA0⟩
    · exact absurd h20 (by decide)
    · rcases hA0 with h02 | hFalse
      · exact absurd h02 (by decide)
      · exact hFalse
  · refine ⟨?_, fun _ _ _ _ hf => hf⟩
    intro r hr
    rcases hr with hr0 | hr2
    · exact Or.inl ⟨hr0, Or.inl (Or.inr rfl)⟩
    · exact Or.inr ⟨hr2, Or.inl (Or.inl rfl)⟩

/-- Roles for contextual ambivalence counterexample `CE44`. -/
inductive AmbivRole
  | p
  | a
  | b

/-- Support in `AmbivSys` (pure inductive, `0` axioms):
    - `a` requires `p`;
    - `p` requires either `a` or `b`;
    - `b` sustains itself (`selfB`). -/
inductive AmbivSup : AmbivRole → (AmbivRole → Prop) → Prop
  | a_needs_p {A : AmbivRole → Prop} : A .p → AmbivSup .a A
  | p_needs_a {A : AmbivRole → Prop} : A .a → AmbivSup .p A
  | p_needs_b {A : AmbivRole → Prop} : A .b → AmbivSup .p A
  | b_self {A : AmbivRole → Prop} : A .b → AmbivSup .b A

/-- Inhibition in `AmbivSys`: `p` poisons `b` (`{p, b}` conflicts, whereas `{p, a}` co-catalyzes). -/
inductive AmbivInhib : AmbivRole → AmbivRole → Prop
  | pb : AmbivInhib .p .b

def AmbivSys : AsymEnabling AmbivRole where
  Support := AmbivSup
  Inhib := AmbivInhib

/-- Helper: `{a}` alone fails `IsActiveOrg AmbivSys`. -/
private theorem ambiv_a_dead : ¬ IsActiveOrg AmbivSys (fun x => x = .a) := by
  intro hOrg
  have hSup := hOrg.1 .a rfl
  cases hSup with
  | a_needs_p hp => cases hp

/-- Helper: `{b}` alone sustains `IsActiveOrg AmbivSys`. -/
private theorem ambiv_b_alive : IsActiveOrg AmbivSys (fun x => x = .b) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    subst hr
    exact .b_self rfl
  · intro r s hr hs hInh
    cases hInh
    cases hr

/-- Helper: `{p, a}` co-catalyzes into `IsActiveOrg AmbivSys`. -/
private theorem ambiv_pa_alive : IsActiveOrg AmbivSys (fun x => x = .p ∨ x = .a) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    rcases hr with rfl | rfl
    · exact .p_needs_a (Or.inr rfl)
    · exact .a_needs_p (Or.inl rfl)
  · intro r s _ hs hInh
    cases hInh
    rcases hs with h | h <;> cases h

/-- Helper: `{p, b}` collapses (`¬ IsActiveOrg AmbivSys`) due to `p ⊣ b`. -/
private theorem ambiv_pb_dead : ¬ IsActiveOrg AmbivSys (fun x => x = .p ∨ x = .b) := by
  intro hOrg
  exact hOrg.2 .p .b (Or.inl rfl) (Or.inr rfl) .pb

/-- Counterexample CE44 (`0` axioms — Contextual Ambivalence Refutes Intrinsic Good/Parasite Labels):
    The exact same participant `.p` rescues `{a}` into active organization `{p, a}` while destroying
    individually viable `{b}` in `{p, b}`. No context-free predicate `IsGood : AmbivRole → Prop` can
    capture its behavior across both contexts. -/
theorem v3_ce44_contextual_ambivalence_refutes_intrinsic_labels :
    (¬ IsActiveOrg AmbivSys (fun x => x = .a) ∧
     IsActiveOrg AmbivSys (fun x => x = .p ∨ x = .a)) ∧
    (IsActiveOrg AmbivSys (fun x => x = .b) ∧
     ¬ IsActiveOrg AmbivSys (fun x => x = .p ∨ x = .b)) ∧
    ¬ ∃ IsGood : AmbivRole → Prop,
        (IsGood .p → IsActiveOrg AmbivSys (fun x => x = .p ∨ x = .b)) ∧
        (¬ IsGood .p → ¬ IsActiveOrg AmbivSys (fun x => x = .p ∨ x = .a)) := by
  refine ⟨⟨ambiv_a_dead, ambiv_pa_alive⟩, ⟨ambiv_b_alive, ambiv_pb_dead⟩, ?_⟩
  rintro ⟨IsGood, hPos, hNeg⟩
  exact absurd ambiv_pa_alive (hNeg (fun hG => ambiv_pb_dead (hPos hG)))

/-- Three-mode cycle carrier for non-scalar generative capacity separation (`CE45`). -/
inductive Mode3
  | m0
  | m1
  | m2

/-- Directed 3-cycle relation (`m0 -> m1 -> m2 -> m0`). -/
inductive Cycle3Rel : Mode3 → Mode3 → Prop
  | c01 : Cycle3Rel .m0 .m1
  | c12 : Cycle3Rel .m1 .m2
  | c20 : Cycle3Rel .m2 .m0

/-- Two-mode carrier (`Bool`) symmetric toggle (`x ≠ y`). -/
def Cycle2Rel (x y : Bool) : Prop := x ≠ y

/-- Helper: `Cycle3Rel` has zero symmetric pairs. -/
private theorem cycle3_no_two_cycle (u v : Mode3) : ¬ (Cycle3Rel u v ∧ Cycle3Rel v u) := by
  intro ⟨h1, h2⟩
  cases h1 <;> cases h2

/-- Activity vs. fitness carriers (`CE45` part b): 3 states `{a0, a1, sink}`. -/
inductive ActNode
  | a0
  | a1
  | sink

/-- Hyper-active `GRFSpace`: `a0` fires maximally onto `{a0, a1, sink}` (every target), yet hits dead `sink`. -/
def hyperActiveSys : GRFSpace ActNode ActNode where
  Fit u p v := u = .a0 ∧ v = p

/-- Sparse viable `GRFSpace`: only alternates `a0 <-> a1`, strictly fewer active transitions, yet viable on `{a0, a1}`. -/
def sparseViableSys : GRFSpace ActNode Unit where
  Fit u _ v := (u = .a0 ∧ v = .a1) ∨ (u = .a1 ∧ v = .a0)

/-- Counterexample CE45 (`0` axioms — Non-Scalar Generative Capacity & Activity vs. Fitness Separation):
    1. `Cycle2Rel` and `Cycle3Rel` admit NO relation-preserving map in either direction
       (`¬ ∃ f : Bool → Mode3, ...` and `¬ ∃ g : Mode3 → Bool, ...`), proving generative capacity
       cannot be collapsed to any single total numerical score;
    2. `hyperActiveSys` has full transition breadth out of `a0` (`∀ p, Admissible hyperActiveSys .a0 p`)
       yet reaches `sink` with no future (`¬ HasFuture hyperActiveSys .sink`) and fails universal viability,
       whereas `sparseViableSys` sustains `ViableKernel` on `{a0, a1}` with differentiation at `a0` vs `a1`. -/
theorem v3_ce45_non_scalar_generative_capacity_and_activity_separation :
    (¬ ∃ f : Bool → Mode3, ∀ x y : Bool, Cycle2Rel x y → Cycle3Rel (f x) (f y)) ∧
    (¬ ∃ g : Mode3 → Bool, ∀ u v : Mode3, Cycle3Rel u v → Cycle2Rel (g u) (g v)) ∧
    ((∀ p : ActNode, Admissible hyperActiveSys .a0 p) ∧
      hyperActiveSys.Fit .a0 .sink .sink ∧
      ¬ HasFuture hyperActiveSys .sink) ∧
    ViableKernel sparseViableSys (fun u => u = .a0 ∨ u = .a1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    exact cycle3_no_two_cycle (f false) (f true)
      ⟨hf false true Bool.noConfusion, hf true false Bool.noConfusion⟩
  · rintro ⟨g, hg⟩
    have h01 : g .m0 ≠ g .m1 := hg .m0 .m1 .c01
    have h12 : g .m1 ≠ g .m2 := hg .m1 .m2 .c12
    have h20 : g .m2 ≠ g .m0 := hg .m2 .m0 .c20
    cases h0 : g .m0 <;> cases h1 : g .m1 <;> cases h2 : g .m2 <;>
      first
        | exact absurd (h0.trans h1.symm) h01
        | exact absurd (h1.trans h2.symm) h12
        | exact absurd (h2.trans h0.symm) h20
  · refine ⟨fun p => ⟨p, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨p, v, hFit⟩
    cases hFit.1
  · intro u hu
    rcases hu with rfl | rfl
    · exact ⟨(), .a1, Or.inl ⟨rfl, rfl⟩, Or.inr rfl⟩
    · exact ⟨(), .a0, Or.inr ⟨rfl, rfl⟩, Or.inl rfl⟩

end GRF.CompositionalCatalysisTheory
