/-
  GRF/A2CrossScaleAndRivals.lean

  Phase A2 — Cross-Scale Derivative Quotient Lifting/Erasure,
  Phase T Inverse Blind Spot, Three-Component Wisdom Separation,
  and Honest Rival Bounds (State Augmentation `W × D` & Substance-First World)
  (`CE104–CE106`, `0` `Classical.choice`).

  Covers Phase A2 sections A2.9, A2.11h, A2.12, A2.13, and A2.14:
    - `CE104` (`a2_ce104_cross_scale_quotient_derivative_lifting_vs_erasure`):
      Applies `cross_scale_quotient_preserves_and_reflects_siw_strong` and
      `quotient_forward_preserves_siw_strong_under_noncollapse` to derivative micro-states
      `(cycle4Rel, pi4to2, flip2Rel)` vs. total derivative erasure `(unitCollapseRel)`,
      showing coarse-graining lifts viability downward only under reflection and destroys it
      forward when derivative distinctions collapse (`A2.11h`, `CE89`, `CE94`).
    - `CE105` (`a2_ce105_phase_t_inverse_blindspot_and_three_component_wisdom_split`):
      Demonstrates the Phase T inverse blind spot (both static snapshot reification `a = b` and
      form-erasing pure flux `fun _ _ => True` fail `IsSIW_Strong`, whereas co-constituted
      derivative relation succeeds), plus separates coherence, consequentiality, and
      non-trapped ongoing becoming (`A2.9`, `A2.12`, `CE93`).
    - `CE106` (`a2_ce106_honest_state_augmentation_equivalence_and_substance_rival`):
      Proves exact `rfl` isomorphism between derivative-augmented relational dynamics and
      ordinary state-space augmentation `(W × D) → (W × D) → Prop`, constructs a strong
      substance-first rival (`SubstFirstWorld`) satisfying `IsSIW_Strong` + `IsSIW_Recurrent`,
      and preserves `CE51` modal-information equivalence honestly without inflating GRF
      ontology claims (`A2.13`, `A2.14`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.FormalHardening
import GRF.MultiscaleOrganizationalFitting
import GRF.MultiscaleCorrectiveAudit
import GRF.ExplanatoryAsymmetry
import GRF.A2DerivativeConstitution

namespace GRF.A2CrossScaleAndRivals

open GRF.GRFWorldCore
open GRF.FormalHardening
open GRF.MultiscaleOrganizationalFitting
open GRF.MultiscaleCorrectiveAudit
open GRF.ExplanatoryAsymmetry
open GRF.A2DerivativeConstitution

/-! ### 1. A2.11h: Cross-Scale Derivative Lifting vs. Constant-Quotient Erasure (`CE104`) -/

/-- Fine-scale micro-relation on `Fin 4` tracking `(activeParity, derivSlot)` across a 4-cycle. -/
abbrev MicroDerivRel : Fin 4 → Fin 4 → Prop := cycle4Rel

/-- Binary non-collapsing macro quotient (`pi4to2` collapses parity `0,2 ↦ false`, `1,3 ↦ true`). -/
abbrev MacroDerivQuot : Fin 4 → Bool := pi4to2

/-- Counterexample & Theorem CE104 (`['propext', 'Quot.sound']` — Cross-Scale Derivative Lifting vs. Erasure):
    1. Both `MicroDerivRel` and non-collapsed `flip2Rel` satisfy `IsSIW_Strong`, with explicit
       fiber-lifting `IsSIW_Strong flip2Rel → IsSIW_Strong MicroDerivRel`;
    2. Constant quotient `πUnit4` collapsing all derivative micro-states satisfies all three
       `cross_scale_quotient_preserves_and_reflects_siw_strong` hypotheses (`hSurj, hPres, hRefl`)
       yet destroys `IsSIW_Strong` forward (`¬ IsSIW_Strong unitCollapseRel`, `A2.11h` / `CE94`). -/
theorem a2_ce104_cross_scale_quotient_derivative_lifting_vs_erasure :
    (IsSIW_Strong MicroDerivRel ∧ IsSIW_Strong flip2Rel) ∧
    (IsSIW_Strong flip2Rel → IsSIW_Strong MicroDerivRel) ∧
    ((∀ q : Unit, ∃ x : Fin 4, πUnit4 x = q) ∧
     (∀ x y : Fin 4, MicroDerivRel x y → unitCollapseRel (πUnit4 x) (πUnit4 y)) ∧
     (∀ x : Fin 4, ∀ q' : Unit, unitCollapseRel (πUnit4 x) q' →
       ∃ y : Fin 4, MicroDerivRel x y ∧ πUnit4 y = q') ∧
     ¬ IsSIW_Strong unitCollapseRel) := by
  let h94 := x_corr_ce94_quotient_forward_preservation_refuted_and_guarded_theorem
  refine ⟨⟨h94.1.2.2.2.1, h94.2⟩, ?_, h94.1.1, h94.1.2.1, h94.1.2.2.1, h94.1.2.2.2.2⟩
  refine cross_scale_quotient_preserves_and_reflects_siw_strong MicroDerivRel flip2Rel MacroDerivQuot
    ?_ ?_ ?_
  · intro q; cases q
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
  · intro x y hxy
    rcases x with ⟨vx, hx⟩; rcases y with ⟨vy, hy⟩
    change vy = (vx + 1) % 4 at hxy
    match vx, vy with
    | 0, 1 =>
      have hx0 : (⟨0, hx⟩ : Fin 4) = ⟨0, by decide⟩ := rfl
      have hy1 : (⟨1, hy⟩ : Fin 4) = ⟨1, by decide⟩ := rfl
      rw [hx0, hy1]; dsimp [flip2Rel, MacroDerivQuot, pi4to2]; exact Bool.noConfusion
    | 1, 2 =>
      have hx1 : (⟨1, hx⟩ : Fin 4) = ⟨1, by decide⟩ := rfl
      have hy2 : (⟨2, hy⟩ : Fin 4) = ⟨2, by decide⟩ := rfl
      rw [hx1, hy2]; dsimp [flip2Rel, MacroDerivQuot, pi4to2]; exact Bool.noConfusion
    | 2, 3 =>
      have hx2 : (⟨2, hx⟩ : Fin 4) = ⟨2, by decide⟩ := rfl
      have hy3 : (⟨3, hy⟩ : Fin 4) = ⟨3, by decide⟩ := rfl
      rw [hx2, hy3]; dsimp [flip2Rel, MacroDerivQuot, pi4to2]; exact Bool.noConfusion
    | 3, 0 =>
      have hx3 : (⟨3, hx⟩ : Fin 4) = ⟨3, by decide⟩ := rfl
      have hy0 : (⟨0, hy⟩ : Fin 4) = ⟨0, by decide⟩ := rfl
      rw [hx3, hy0]; dsimp [flip2Rel, MacroDerivQuot, pi4to2]; exact Bool.noConfusion
    | 0, 0 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 3, 1 | 3, 2 | 3, 3 =>
      exact absurd hxy (by decide)
    | n + 4, _ => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
    | _, n + 4 => exact absurd hy (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
  · intro x q' hq'
    rcases x with ⟨vx, hx⟩
    match vx, q' with
    | 0, true  =>
      have hx0 : (⟨0, hx⟩ : Fin 4) = ⟨0, by decide⟩ := rfl
      rw [hx0]; exact ⟨⟨1, by decide⟩, rfl, rfl⟩
    | 1, false =>
      have hx1 : (⟨1, hx⟩ : Fin 4) = ⟨1, by decide⟩ := rfl
      rw [hx1]; exact ⟨⟨2, by decide⟩, rfl, rfl⟩
    | 2, true  =>
      have hx2 : (⟨2, hx⟩ : Fin 4) = ⟨2, by decide⟩ := rfl
      rw [hx2]; exact ⟨⟨3, by decide⟩, rfl, rfl⟩
    | 3, false =>
      have hx3 : (⟨3, hx⟩ : Fin 4) = ⟨3, by decide⟩ := rfl
      rw [hx3]; exact ⟨⟨0, by decide⟩, (by decide : (0 : Nat) = (3 + 1) % 4), rfl⟩
    | 0, false =>
      have hx0 : (⟨0, hx⟩ : Fin 4) = ⟨0, by decide⟩ := rfl
      rw [hx0] at hq'; dsimp [flip2Rel, MacroDerivQuot, pi4to2] at hq'; exact absurd rfl hq'
    | 1, true =>
      have hx1 : (⟨1, hx⟩ : Fin 4) = ⟨1, by decide⟩ := rfl
      rw [hx1] at hq'; dsimp [flip2Rel, MacroDerivQuot, pi4to2] at hq'; exact absurd rfl hq'
    | 2, false =>
      have hx2 : (⟨2, hx⟩ : Fin 4) = ⟨2, by decide⟩ := rfl
      rw [hx2] at hq'; dsimp [flip2Rel, MacroDerivQuot, pi4to2] at hq'; exact absurd rfl hq'
    | 3, true =>
      have hx3 : (⟨3, hx⟩ : Fin 4) = ⟨3, by decide⟩ := rfl
      rw [hx3] at hq'; dsimp [flip2Rel, MacroDerivQuot, pi4to2] at hq'; exact absurd rfl hq'
    | n + 4, _ => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 4 n))

/-! ### 2. A2.9 / A2.12: Phase T Inverse Blind Spot & Three-Component Wisdom Separation (`CE105`) -/

/-- Inverse Epistemological Blind Spot 1 (Reifying Snapshot Reduction): reduces all derivative
    identity to static self-equality `a = b`, blocking genuine becoming `x ≠ y`. -/
def substantivalSnapReduce (a b : Fin 3) : Prop := a = b

/-- Inverse Epistemological Blind Spot 2 (Pure Flux Erasure): dissolves derivative constraints into
    indiscriminate adjacency `True`, erasing consequential differentiation `R x1 y ∧ ¬ R x2 y`. -/
def pureFluxForgetDeriv (_ _ : Bool) : Prop := True

/-- Co-constituted derivative-mediated relation preserving both differentiation and continuation. -/
def coConstitutedDerivRel (a b : Fin 3) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0)

/-- Consequential differentiation without ongoing continuation (`0 → 1`, halts at `1`). -/
def conseqOnlyOneShot (a b : Fin 2) : Prop := a = ⟨0, by decide⟩ ∧ b = ⟨1, by decide⟩

private theorem snapReduce_no_siw : ¬ IsSIW_Strong substantivalSnapReduce := by
  rintro ⟨_, _, _, ⟨_, _, _, _, hne, hEq⟩⟩
  exact hne hEq

private theorem pureFlux_no_siw : ¬ IsSIW_Strong pureFluxForgetDeriv := by
  rintro ⟨_, _, ⟨_, _, _, _, _, _, hnot⟩, _⟩
  exact hnot trivial

/-- Undifferentiated uniform loop on `Unit`: coherent everywhere with zero differentiation. -/
def silentUniformLoop (_ _ : Unit) : Prop := True

/-- Counterexample & Theorem CE105 (`['propext', 'Quot.sound']` — Phase T Inverse Blind Spot & 3-Way Wisdom Split):
    1. BOTH inverse epistemological extremes fail `IsSIW_Strong`:
       - Static snapshot reification (`substantivalSnapReduce`) fails (`¬ IsSIW_Strong`);
       - Form-erasing pure flux (`pureFluxForgetDeriv`) fails (`¬ IsSIW_Strong`);
       - Co-constituted derivative mediation (`coConstitutedDerivRel`) satisfies BOTH `IsSIW_Strong`
         and `IsSIW_Recurrent`;
    2. Three-way wisdom decomposition (`A2.12`):
       - Coherent continuation WITHOUT differentiation: `silentUniformLoop` (`∀ u, ∃ v, R u v` holds,
         `¬ ∃ x1 x2 y, R x1 y ∧ ¬ R x2 y`);
       - Consequential differentiation WITHOUT ongoing continuation: `conseqOnlyOneShot`
         (`∃ x1 x2 y, ...` holds, yet NO non-empty continuation core exists);
       - Coherent + locally consequential WITH stagnant trap branch (`branchIntoSink3`, `HasStagnantTrapBranch`)
         vs. open derivative progression (`openDerivStep`). -/
theorem a2_ce105_phase_t_inverse_blindspot_and_three_component_wisdom_split :
    (¬ IsSIW_Strong substantivalSnapReduce ∧
     ¬ IsSIW_Strong pureFluxForgetDeriv ∧
     IsSIW_Strong coConstitutedDerivRel ∧
     IsSIW_Recurrent coConstitutedDerivRel) ∧
    ((∀ u : Unit, ∃ v : Unit, silentUniformLoop u v) ∧
     (¬ ∃ x1 x2 y : Unit, silentUniformLoop x1 y ∧ ¬ silentUniformLoop x2 y)) ∧
    ((∃ x1 x2 y : Fin 2, conseqOnlyOneShot x1 y ∧ ¬ conseqOnlyOneShot x2 y) ∧
     (¬ ∃ C : Fin 2 → Prop, (∃ x, C x) ∧ ∀ x, C x → ∃ y, conseqOnlyOneShot x y ∧ C y)) ∧
    (IsSIW_Recurrent branchIntoSink3 ∧ HasStagnantTrapBranch branchIntoSink3 ∧
     IsSIW_Recurrent openDerivStep) := by
  refine ⟨⟨snapReduce_no_siw, pureFlux_no_siw, ?_, ?_⟩,
          ⟨fun _ => ⟨(), trivial⟩, fun ⟨_, _, _, _, hbad⟩ => hbad trivial⟩,
          ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨rfl, rfl⟩, ?_⟩, ?_⟩,
          ⟨x_corr_ce93_nonstagnant_core_vs_branch_stagnation_and_acyclic_becoming.1.1,
           x_corr_ce93_nonstagnant_core_vs_branch_stagnation_and_acyclic_becoming.1.2,
           a2_ce98_derivative_necessity_without_fundamentality_reversal.2.2.2.1.2⟩⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro x _; rcases x with ⟨vx, hx⟩
      match vx with
      | 0 => exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, trivial⟩
      | 1 => exact ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), trivial⟩
      | 2 => exact ⟨⟨0, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), trivial⟩
      | n + 3 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro hbad; rcases hbad with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, by decide, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨fun _ => True, ?_, ?_⟩
    · intro x _; rcases x with ⟨vx, hx⟩
      match vx with
      | 0 => exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, trivial, fun hEq => Nat.noConfusion (congrArg Fin.val hEq)⟩
      | 1 => exact ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), trivial, fun hEq => Nat.noConfusion (Nat.succ.inj (congrArg Fin.val hEq))⟩
      | 2 => exact ⟨⟨0, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), trivial, fun hEq => Nat.noConfusion (congrArg Fin.val hEq)⟩
      | n + 3 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro hbad; rcases hbad with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · intro hbad; exact absurd hbad.1 (by decide)
  · rintro ⟨C, ⟨x0, hx0⟩, hstep⟩
    obtain ⟨y1, h01, hy1⟩ := hstep x0 hx0
    obtain ⟨y2, h12, _⟩ := hstep y1 hy1
    have hf : y1 = ⟨1, by decide⟩ := h01.2
    have h0 : y1 = ⟨0, by decide⟩ := h12.1
    exact absurd (hf.symm.trans h0) (by decide)

/-! ### 3. A2.13 / A2.14: State Augmentation `W × D` Isomorphism & Strong Substance Rival (`CE106`) -/

/-- Derivative-augmented transition structure over `(W, D)`. -/
structure DerivAugmentedRel (W D : Type) where
  step : (W × D) → (W × D) → Prop

/-- Plain state-space relation on augmented state `W × D` (no explicit derivative ontology). -/
abbrev PlainStateAugRel (W D : Type) := (W × D) → (W × D) → Prop

def derivToStateAug {W D : Type} (G : DerivAugmentedRel W D) : PlainStateAugRel W D := G.step
def stateAugToDeriv {W D : Type} (R : PlainStateAugRel W D) : DerivAugmentedRel W D := ⟨R⟩

/-- Strongest Substance-First Rival (`A2.14`): objects carry enduring intrinsic attributes
    `(substanceId, propertySlot, stateTag)` whose property-update laws induce transitions. -/
structure SubstObject where
  idSlot : Fin 2
  tag : Fin 3
  deriving DecidableEq, Repr

def substFirstTransition (o1 o2 : SubstObject) : Prop :=
  o2.idSlot = o1.idSlot ∧ o2.tag.val = (o1.tag.val + 1) % 3

/-- Theorem & Counterexample CE106 (`0` axioms — Honest State Augmentation & Substance-First Rival):
    1. Exact `rfl` round-trip bijection proves derivative-augmented transition dynamics IS
       extensionally equivalent to ordinary state-space augmentation `(W × D) → (W × D) → Prop`;
    2. An explicit substance-first rival (`substFirstTransition` on enduring `SubstObject`)
       honestly satisfies BOTH `IsSIW_Strong` and `IsSIW_Recurrent`;
    3. Explicitly preserves the `CE51` modal equivalence boundary (`fromModal (toModal G) = G`),
       confirming that bare state-transition extension cannot decide ontological priority alone
       without asymmetric origin/intervention structure (`emergWithoutDeriv` vs. `emergWithDeriv`). -/
theorem a2_ce106_honest_state_augmentation_equivalence_and_substance_rival :
    ((∀ {W D : Type} (G : DerivAugmentedRel W D), stateAugToDeriv (derivToStateAug G) = G) ∧
     (∀ {W D : Type} (R : PlainStateAugRel W D), derivToStateAug (stateAugToDeriv R) = R)) ∧
    (IsSIW_Strong substFirstTransition ∧ IsSIW_Recurrent substFirstTransition) ∧
    ((∀ {W P : Type} (G : GRFSpace W P), fromModal (toModal G) = G) ∧
     (∀ {W P : Type} (M : CompleteModalInfo W P), toModal (fromModal M) = M)) := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨?_, ?_⟩,
          w4_ce51_complete_modal_info_recovers_fitness_while_restricted_obs_fails.2⟩
  · refine ⟨fun o => o.idSlot = ⟨0, by decide⟩, ?_, ?_, ?_⟩
    · rintro ⟨id0, ⟨vt, ht⟩⟩ hid
      have hid' : id0 = ⟨0, by decide⟩ := hid
      subst hid'
      match vt with
      | 0 => exact ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, ⟨rfl, rfl⟩, rfl⟩
      | 1 => exact ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩, ⟨rfl, rfl⟩, rfl⟩
      | 2 =>
        have ht2 : (⟨2, ht⟩ : Fin 3) = ⟨2, by decide⟩ := rfl
        rw [ht2]
        exact ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨rfl, by decide⟩, rfl⟩
      | n + 3 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · refine ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩,
        ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, rfl, rfl, ⟨rfl, rfl⟩, ?_⟩
      intro hbad; exact absurd hbad.2 (by decide)
    · refine ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩,
        rfl, rfl, ?_, ⟨rfl, rfl⟩⟩
      intro hEq; exact absurd (congrArg (fun o => o.tag.val) hEq) (by decide)
  · refine ⟨fun o => o.idSlot = ⟨0, by decide⟩, ?_, ?_⟩
    · rintro ⟨id0, ⟨vt, ht⟩⟩ hid
      have hid' : id0 = ⟨0, by decide⟩ := hid
      subst hid'
      match vt with
      | 0 => exact ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, ⟨rfl, rfl⟩, rfl,
          fun hEq => Nat.noConfusion (congrArg (fun o => o.tag.val) hEq)⟩
      | 1 => exact ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩, ⟨rfl, rfl⟩, rfl,
          fun hEq => Nat.noConfusion (Nat.succ.inj (congrArg (fun o => o.tag.val) hEq))⟩
      | 2 =>
        have ht2 : (⟨2, ht⟩ : Fin 3) = ⟨2, by decide⟩ := rfl
        rw [ht2]
        exact ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨rfl, by decide⟩, rfl,
          fun hEq => Nat.noConfusion (congrArg (fun o => o.tag.val) hEq)⟩
      | n + 3 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · refine ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩,
        ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, rfl, rfl, ⟨rfl, rfl⟩, ?_⟩
      intro hbad; exact absurd hbad.2 (by decide)

end GRF.A2CrossScaleAndRivals
