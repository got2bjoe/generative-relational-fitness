/-
  GRF/MultiScaleRecursiveFitness.lean

  Unified Participatory Core (Pass 5) — Multi-Scale Recursive Fitness Preservation,
  Positive Non-Extensional History Lifting, Endogenous Derived Interfaces, and
  Balanced vs. Strict Bounded Conservation.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - David Park (1981), *LNCS* 104, 167–183 & Robin Milner (1989), *Communication and Concurrency*
      (relational bisimulation and compositional chains)
    - John C. Baez & Blake S. Pollard (2017), *Rev. Math. Phys.* 29:1750028
      (open networks and multi-scale coarse-graining)
    - GRF Phases W, C2, and Unified Participatory Core Passes 1–4

  Scope:
    1. Multi-scale recursive fitness preservation: bundles `AlignedFitStep` and inductive
       `MultiScaleChain` to prove `IsSIW_Strong` transfers recursively across chains of
       arbitrary length (Theorem 1), demonstrates honestly that unaligned valid `FitBisim`
       links can still collapse onto a dead self-loop when core alignment is broken (Theorem 2),
       and instantiates a verified 3-scale chain `cyc8Core → cyc4Core → cyc2Core` (Theorem 3).
    2. Positive non-extensional history lifting: constructs `freeHistCore` over proof-relevant
       `HistElem C Base` proving soundness, completeness, and strict structural origin
       injectivity (Theorem 4; `C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN).
    3. Endogenous derived interface creation: shows a constituted derivative exhibits a brand-new
       `LeftIface` affordance absent from both base ingredients, their union, and their
       intersection — with zero pre-supplied `PortProfile` (Theorem 5).
    4. Balanced bounded conservation: pairs with `bounded_strict_conservation_forbids_siw_strong`
       to complete the exact bounded-conservation viability dichotomy (Theorem 6).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.UnifiedParticipatoryCore
import GRF.UnifiedCoreTheory
import GRF.RecursiveConstitutionAndInvariance
import GRF.CrossScaleFitnessAndConservation

namespace GRF.MultiScaleRecursiveFitness

open GRF.FormalHardening
open GRF.UnifiedParticipatoryCore
open GRF.UnifiedCoreTheory
open GRF.RecursiveConstitutionAndInvariance
open GRF.CrossScaleFitnessAndConservation

/-! ### Section 1: Multi-Scale Recursive Fitness Chains (Theorems 1–3) -/

/-- One aligned, fitness-preserving transformation link between two transition systems
    and their designated viable cores. -/
structure AlignedFitStep {P1 P2 : Type}
    (R1 : P1 → P1 → Prop) (R2 : P2 → P2 → Prop)
    (Core1 : P1 → Prop) (Core2 : P2 → Prop)
    (B : P1 → P2 → Prop) where
  bisim     : StepBisim R1 R2 B
  leftTotal : ∀ x1, Core1 x1 → ∃ x2, B x1 x2
  coreImg   : ∀ x1 x2, Core1 x1 → B x1 x2 → Core2 x2
  coreSurj  : ∀ x2, Core2 x2 → ∃ x1, Core1 x1 ∧ B x1 x2
  contrast  : HasFiberContrast R1 B Core1
  nonCol    : ∃ x1 y1, Core1 x1 ∧ Core1 y1 ∧ R1 x1 y1 ∧ ∀ x2, B x1 x2 → ¬ B y1 x2

/-- Arbitrary-length chain of aligned fitness-preserving multi-scale transformations. -/
inductive MultiScaleChain :
    ∀ {P1 P2 : Type}, (P1 → P1 → Prop) → (P2 → P2 → Prop) →
    (P1 → Prop) → (P2 → Prop) → Prop where
  | refl {P : Type} (R : P → P → Prop) (Core : P → Prop) :
      MultiScaleChain R R Core Core
  | step {P1 P2 P3 : Type}
      {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop} {R3 : P3 → P3 → Prop}
      {C1 : P1 → Prop} {C2 : P2 → Prop} {C3 : P3 → Prop}
      {B : P1 → P2 → Prop} :
      AlignedFitStep R1 R2 C1 C2 B →
      MultiScaleChain R2 R3 C2 C3 →
      MultiScaleChain R1 R3 C1 C3

/-- Theorem 1 (Recursive Multi-Scale Preservation of `IsSIW_Strong`, Arbitrary Chain Length):
    `MultiScaleChain` is closed under concatenation, propagates core viability through every
    scale, and preserves `IsSIW_Strong` inductively across chains of arbitrary finite length
    without requiring bijections or functional maps. -/
theorem multiScaleChain_preserves_siw_strong_recursively :
    (∀ {P1 P2 P3 : Type}
       {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop} {R3 : P3 → P3 → Prop}
       {C1 : P1 → Prop} {C2 : P2 → Prop} {C3 : P3 → Prop},
      MultiScaleChain R1 R2 C1 C2 →
      MultiScaleChain R2 R3 C2 C3 →
      MultiScaleChain R1 R3 C1 C3) ∧
    (∀ {P1 P2 : Type} {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop}
       {C1 : P1 → Prop} {C2 : P2 → Prop},
      MultiScaleChain R1 R2 C1 C2 →
      (∀ x, C1 x → ∃ y, R1 x y ∧ C1 y) →
      (∀ x, C2 x → ∃ y, R2 x y ∧ C2 y)) ∧
    (∀ {P1 P2 : Type} {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop}
       {C1 : P1 → Prop} {C2 : P2 → Prop},
      MultiScaleChain R1 R2 C1 C2 →
      (∀ x, C1 x → ∃ y, R1 x y ∧ C1 y) →
      IsSIW_Strong R1 →
      IsSIW_Strong R2) := by
  have hStepViab : ∀ {P1 P2 : Type} {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop}
      {C1 : P1 → Prop} {C2 : P2 → Prop} {B : P1 → P2 → Prop},
      AlignedFitStep R1 R2 C1 C2 B →
      (∀ x, C1 x → ∃ y, R1 x y ∧ C1 y) →
      (∀ x, C2 x → ∃ y, R2 x y ∧ C2 y) := by
    intro _ _ _ _ _ _ _ hLink hV1 x2 hx2
    obtain ⟨x1, hx1, hB1⟩ := hLink.coreSurj x2 hx2
    obtain ⟨y1, hR1, hy1⟩ := hV1 x1 hx1
    obtain ⟨y2, hR2, hB2⟩ := hLink.bisim.fwd x1 y1 x2 hB1 hR1
    exact ⟨y2, hR2, hLink.coreImg y1 y2 hy1 hB2⟩
  have hCat : ∀ {P1 P2 P3 : Type}
      {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop} {R3 : P3 → P3 → Prop}
      {C1 : P1 → Prop} {C2 : P2 → Prop} {C3 : P3 → Prop},
      MultiScaleChain R1 R2 C1 C2 →
      MultiScaleChain R2 R3 C2 C3 →
      MultiScaleChain R1 R3 C1 C3 := by
    intro _ _ _ _ _ _ _ _ _ h12 h23
    induction h12 with
    | refl => exact h23
    | step hLink _ ih => exact MultiScaleChain.step hLink (ih h23)
  have hViab : ∀ {P1 P2 : Type} {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop}
      {C1 : P1 → Prop} {C2 : P2 → Prop},
      MultiScaleChain R1 R2 C1 C2 →
      (∀ x, C1 x → ∃ y, R1 x y ∧ C1 y) →
      (∀ x, C2 x → ∃ y, R2 x y ∧ C2 y) := by
    intro _ _ _ _ _ _ hChain
    induction hChain with
    | refl => intro hV; exact hV
    | step hLink _ ih => intro hV1; exact ih (hStepViab hLink hV1)
  have hSIW : ∀ {P1 P2 : Type} {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop}
      {C1 : P1 → Prop} {C2 : P2 → Prop},
      MultiScaleChain R1 R2 C1 C2 →
      (∀ x, C1 x → ∃ y, R1 x y ∧ C1 y) →
      IsSIW_Strong R1 →
      IsSIW_Strong R2 := by
    intro _ _ _ _ _ _ hChain
    induction hChain with
    | refl => intro _ hS; exact hS
    | step hLink _ ih =>
      intro hV1 _
      have hS2 := fitBisim_universally_preserves_siw_strong _ _ _ _
        hLink.bisim hV1 hLink.leftTotal hLink.contrast hLink.nonCol
      exact ih (hStepViab hLink hV1) hS2
  exact ⟨hCat, hViab, hSIW⟩

/-- Intermediate disjoint-pair system on `Fin 4`: `0 ↔ 1` (`CoreA`) and `2 ↔ 3` (`CoreB`). -/
def twinPairRel (a b : Fin 4) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨
  (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2)

/-- Final system on `Fin 3`: dead self-loop `0 → 0` and separate viable cycle `1 ↔ 2` (`CoreC`). -/
def loopAndPairRel (a b : Fin 3) : Prop :=
  (a.val = 0 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1)

/-- Theorem 2 (Unaligned `FitBisim` Chaining Can Collapse `IsSIW_Strong` on the Image):
    Two individually valid `AlignedFitStep` links whose intermediate cores are *disjoint*
    (`CoreA = {0, 1}` vs. `CoreB = {2, 3}`) compose via `relComp` to map the entire initial
    viable core `cyc2Core` onto the single dead self-loop `0 : Fin 3`, failing `IsSIW_Strong`
    when restricted to the composed image — proving core alignment is genuinely necessary. -/
theorem unaligned_fitBisim_chaining_can_lose_siw_strong :
    let Env2 : Fin 2 → Prop := fun x => x.val = 0
    let Core1 : Fin 2 → Prop := fun _ => True
    let CoreA : Fin 4 → Prop := fun x => x.val < 2
    let CoreB : Fin 4 → Prop := fun x => 2 ≤ x.val
    let CoreC : Fin 3 → Prop := fun x => x.val = 1 ∨ x.val = 2
    let B12 : Fin 2 → Fin 4 → Prop := fun x y => (x.val = 0 ∧ y.val = 0) ∨ (x.val = 1 ∧ y.val = 1)
    let B23 : Fin 4 → Fin 3 → Prop := fun x y =>
      (x.val < 2 ∧ y.val = 0) ∨ (x.val = 2 ∧ y.val = 1) ∨ (x.val = 3 ∧ y.val = 2)
    AlignedFitStep (Step cyc2Core Env2) twinPairRel Core1 CoreA B12 ∧
    AlignedFitStep twinPairRel loopAndPairRel CoreB CoreC B23 ∧
    (∀ x1 x3, relComp B12 B23 x1 x3 → x3.val = 0) ∧
    ¬ IsSIW_Strong (fun x y : Fin 3 =>
      (∃ x1, relComp B12 B23 x1 x) ∧ (∃ x1, relComp B12 B23 x1 y) ∧ loopAndPairRel x y) := by
  let B12 : Fin 2 → Fin 4 → Prop := fun x y => (x.val = 0 ∧ y.val = 0) ∨ (x.val = 1 ∧ y.val = 1)
  let B23 : Fin 4 → Fin 3 → Prop := fun x y =>
    (x.val < 2 ∧ y.val = 0) ∨ (x.val = 2 ∧ y.val = 1) ∨ (x.val = 3 ∧ y.val = 2)
  have hImgZero : ∀ (x1 : Fin 2) (x3 : Fin 3), relComp B12 B23 x1 x3 → x3.val = 0 := by
    rintro x1 x3 ⟨x2, hx12, hx23⟩
    have hx2lt : x2.val < 2 := by
      rcases hx12 with ⟨_, h0⟩ | ⟨_, h1⟩
      · rw [h0]; decide
      · rw [h1]; decide
    rcases hx23 with ⟨_, h0⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact h0
    · rw [h2] at hx2lt; exact absurd hx2lt (by decide)
    · rw [h3] at hx2lt; exact absurd hx2lt (by decide)
  refine ⟨?_, ?_, hImgZero, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x1 y1 x2 (⟨hx0, hx2⟩ | ⟨hx1, hx2⟩) ⟨_, _, _, hNe⟩
      · cases y1 with
        | mk yv hyv =>
          match yv with
          | 0 => exact False.elim (hNe (Fin.ext hx0))
          | 1 => exact ⟨⟨1, by decide⟩, Or.inl ⟨hx2, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
      · cases y1 with
        | mk yv hyv =>
          match yv with
          | 0 => exact ⟨⟨0, by decide⟩, Or.inr (Or.inl ⟨hx2, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
          | 1 => exact False.elim (hNe (Fin.ext hx1))
    · rintro x2 y2 x1 (⟨hx0, hx2⟩ | ⟨hx1, hx2⟩) hR2
      · rcases hR2 with ⟨_, hy1⟩ | ⟨h10, _⟩ | ⟨h20, _⟩ | ⟨h30, _⟩
        · exact ⟨⟨1, by decide⟩,
            ⟨⟨0, by decide⟩, rfl, rfl, fun h => by
              have hv : x1.val = 1 := congrArg Fin.val h; rw [hx0] at hv; exact absurd hv (by decide)⟩,
            Or.inr ⟨rfl, hy1⟩⟩
        · rw [hx2] at h10; exact absurd h10 (by decide)
        · rw [hx2] at h20; exact absurd h20 (by decide)
        · rw [hx2] at h30; exact absurd h30 (by decide)
      · rcases hR2 with ⟨h01, _⟩ | ⟨_, hy0⟩ | ⟨h21, _⟩ | ⟨h31, _⟩
        · rw [hx2] at h01; exact absurd h01 (by decide)
        · exact ⟨⟨0, by decide⟩,
            ⟨⟨0, by decide⟩, rfl, rfl, fun h => by
              have hv : x1.val = 0 := congrArg Fin.val h; rw [hx1] at hv; exact absurd hv (by decide)⟩,
            Or.inl ⟨rfl, hy0⟩⟩
        · rw [hx2] at h21; exact absurd h21 (by decide)
        · rw [hx2] at h31; exact absurd h31 (by decide)
    · intro x1 _
      cases x1 with
      | mk xv hxv =>
        match xv with
        | 0 => exact ⟨⟨0, by decide⟩, Or.inl ⟨rfl, rfl⟩⟩
        | 1 => exact ⟨⟨1, by decide⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro _ _ _ (⟨_, h0⟩ | ⟨_, h1⟩)
      · rw [h0]; decide
      · rw [h1]; decide
    · intro x2 hx2
      cases x2 with
      | mk xv hxv =>
        match xv with
        | 0 => exact ⟨⟨0, by decide⟩, trivial, Or.inl ⟨rfl, rfl⟩⟩
        | 1 => exact ⟨⟨1, by decide⟩, trivial, Or.inr ⟨rfl, rfl⟩⟩
        | 2 => exact False.elim (Nat.lt_irrefl 2 hx2)
        | 3 => exact False.elim (Nat.not_lt_of_ge (by decide : 2 ≤ 3) hx2)
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩,
              trivial, trivial, Or.inr ⟨rfl, rfl⟩, ?_,
              ⟨⟨0, by decide⟩, rfl, rfl, fun h => by cases congrArg Fin.val h⟩, ?_⟩
      · rintro _ (⟨h10, _⟩ | ⟨_, hy1⟩)
        · exact absurd h10 (by decide)
        · exact Fin.ext hy1
      · rintro y1' (⟨_, h01⟩ | ⟨hy1, _⟩) ⟨_, _, _, hNe⟩
        · exact absurd h01 (by decide)
        · exact hNe (Fin.ext (Eq.symm hy1))
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial,
              ⟨⟨0, by decide⟩, rfl, rfl, fun h => by cases congrArg Fin.val h⟩, ?_⟩
      rintro _ (⟨_, h0⟩ | ⟨h01, _⟩) hB1
      · rcases hB1 with ⟨h10, _⟩ | ⟨_, h1⟩
        · exact absurd h10 (by decide)
        · rw [h0] at h1; exact absurd h1 (by decide)
      · exact absurd h01 (by decide)
  · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x2 y2 x3 (⟨hxlt, hx3⟩ | ⟨hx2, hx3⟩ | ⟨hx2, hx3⟩) hR2
      · rcases hR2 with ⟨_, hy1⟩ | ⟨_, hy0⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
        · exact ⟨⟨0, by decide⟩, Or.inl ⟨hx3, rfl⟩, Or.inl ⟨by rw [hy1]; decide, rfl⟩⟩
        · exact ⟨⟨0, by decide⟩, Or.inl ⟨hx3, rfl⟩, Or.inl ⟨by rw [hy0]; decide, rfl⟩⟩
        · rw [h2] at hxlt; exact absurd hxlt (by decide)
        · rw [h3] at hxlt; exact absurd hxlt (by decide)
      · rcases hR2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hy3⟩ | ⟨h3, _⟩
        · rw [hx2] at h0; exact absurd h0 (by decide)
        · rw [hx2] at h1; exact absurd h1 (by decide)
        · exact ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨hx3, rfl⟩), Or.inr (Or.inr ⟨hy3, rfl⟩)⟩
        · rw [hx2] at h3; exact absurd h3 (by decide)
      · rcases hR2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hy2⟩
        · rw [hx2] at h0; exact absurd h0 (by decide)
        · rw [hx2] at h1; exact absurd h1 (by decide)
        · rw [hx2] at h2; exact absurd h2 (by decide)
        · exact ⟨⟨1, by decide⟩, Or.inr (Or.inr ⟨hx3, rfl⟩), Or.inr (Or.inl ⟨hy2, rfl⟩)⟩
    · rintro x3 y3 x2 (⟨hxlt, hx3⟩ | ⟨hx2, hx3⟩ | ⟨hx2, hx3⟩) hR3
      · rcases hR3 with ⟨_, hy0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · cases x2 with
          | mk xv hxv =>
            match xv with
            | 0 => exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨by decide, hy0⟩⟩
            | 1 => exact ⟨⟨0, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨by decide, hy0⟩⟩
            | 2 => exact False.elim (Nat.lt_irrefl 2 hxlt)
            | 3 => exact False.elim (Nat.not_lt_of_ge (by decide : 2 ≤ 3) hxlt)
        · rw [hx3] at h1; exact absurd h1 (by decide)
        · rw [hx3] at h2; exact absurd h2 (by decide)
      · rcases hR3 with ⟨h0, _⟩ | ⟨_, hy2⟩ | ⟨h2, _⟩
        · rw [hx3] at h0; exact absurd h0 (by decide)
        · exact ⟨⟨3, by decide⟩, Or.inr (Or.inr (Or.inl ⟨hx2, rfl⟩)), Or.inr (Or.inr ⟨rfl, hy2⟩)⟩
        · rw [hx3] at h2; exact absurd h2 (by decide)
      · rcases hR3 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hy1⟩
        · rw [hx3] at h0; exact absurd h0 (by decide)
        · rw [hx3] at h1; exact absurd h1 (by decide)
        · exact ⟨⟨2, by decide⟩, Or.inr (Or.inr (Or.inr ⟨hx2, rfl⟩)), Or.inr (Or.inl ⟨rfl, hy1⟩)⟩
    · intro x2 hx2
      cases x2 with
      | mk xv hxv =>
        match xv with
        | 0 => exact False.elim (Nat.not_le_of_gt (by decide : 0 < 2) hx2)
        | 1 => exact False.elim (Nat.not_le_of_gt (by decide : 1 < 2) hx2)
        | 2 => exact ⟨⟨1, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        | 3 => exact ⟨⟨2, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · rintro _ _ hx2 (⟨hlt, _⟩ | ⟨_, h1⟩ | ⟨_, h2⟩)
      · exact False.elim (Nat.lt_irrefl 2 (Nat.lt_of_le_of_lt hx2 hlt))
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro _ (h1 | h2)
      · exact ⟨⟨2, by decide⟩, by decide, Or.inr (Or.inl ⟨rfl, h1⟩)⟩
      · exact ⟨⟨3, by decide⟩, by decide, Or.inr (Or.inr ⟨rfl, h2⟩)⟩
    · refine ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩,
              by decide, by decide, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_,
              Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      · rintro y2' (⟨hlt, _⟩ | ⟨h32, _⟩ | ⟨_, hy2⟩)
        · exact absurd hlt (by decide)
        · exact absurd h32 (by decide)
        · exact Fin.ext hy2
      · rintro y1' (⟨_, h20⟩ | ⟨_, h21⟩ | ⟨hy3, _⟩) hR2
        · cases h20
        · cases h21
        · rcases hR2 with ⟨h30, _⟩ | ⟨h31, _⟩ | ⟨h32, _⟩ | ⟨_, hy2⟩
          · exact absurd h30 (by decide)
          · exact absurd h31 (by decide)
          · exact absurd h32 (by decide)
          · rw [hy2] at hy3; exact absurd hy3 (by decide)
    · refine ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide, by decide,
              Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      rintro _ (⟨hlt, _⟩ | ⟨_, hx1⟩ | ⟨h23, _⟩) hB1
      · exact absurd hlt (by decide)
      · rcases hB1 with ⟨hlt', _⟩ | ⟨h32, _⟩ | ⟨_, hx2⟩
        · exact absurd hlt' (by decide)
        · exact absurd h32 (by decide)
        · rw [hx1] at hx2; exact absurd hx2 (by decide)
      · exact absurd h23 (by decide)
  · rintro ⟨_, _, _, ⟨x, y, _, _, hNe, ⟨x1, hx1⟩, ⟨y1, hy1⟩, _⟩⟩
    exact hNe (Fin.ext ((hImgZero x1 x hx1).trans (hImgZero y1 y hy1).symm))

/-- 8-cycle core on `Fin 8` (`0 → 1 → 2 → 3 → 4 → 5 → 6 → 7 → 0` with partner `0`). -/
def cyc8Core : ParticipatoryCore (Fin 8) where
  comp a e b :=
    e.val = 0 ∧
    ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨
     (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 4) ∨
     (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 6) ∨
     (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0))

private def next8 (x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨4, by decide⟩
  | 4 => ⟨5, by decide⟩ | 5 => ⟨6, by decide⟩ | 6 => ⟨7, by decide⟩ | _ => ⟨0, by decide⟩

private def next4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩

private def next2 (x : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩

/-- Quotient map `Fin 8 → Fin 4` (`x ↦ x mod 4`, choice-free explicit match). -/
def mod4Fn (x : Fin 8) : Fin 4 :=
  match x.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩
  | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩

/-- Quotient map `Fin 4 → Fin 2` (parity, choice-free explicit match). -/
def mod2Fn (x : Fin 4) : Fin 2 :=
  match x.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩

private theorem step8_iff (x y : Fin 8) :
    Step cyc8Core (fun u => u.val = 0) x y ↔ y = next8 x := by
  constructor
  · rintro ⟨_, _, _, h⟩
    cases x with | mk xv hxv =>
    match xv with
    | 0 => rcases h with ⟨_, hy⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
           · exact Fin.ext hy
           all_goals cases h
    | 1 => rcases h with ⟨h,_⟩ | ⟨_, hy⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
           case inr.inl => exact Fin.ext hy
           all_goals cases h
    | 2 => rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_, hy⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
           case inr.inr.inl => exact Fin.ext hy
           all_goals cases h
    | 3 => rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_, hy⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
           case inr.inr.inr.inl => exact Fin.ext hy
           all_goals cases h
    | 4 => rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_, hy⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
           case inr.inr.inr.inr.inl => exact Fin.ext hy
           all_goals cases h
    | 5 => rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_, hy⟩ | ⟨h,_⟩ | ⟨h,_⟩
           case inr.inr.inr.inr.inr.inl => exact Fin.ext hy
           all_goals cases h
    | 6 => rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_, hy⟩ | ⟨h,_⟩
           case inr.inr.inr.inr.inr.inr.inl => exact Fin.ext hy
           all_goals cases h
    | 7 => rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_, hy⟩
           case inr.inr.inr.inr.inr.inr.inr => exact Fin.ext hy
           all_goals cases h
  · intro h; subst h
    cases x with | mk xv hxv =>
    match xv with
    | 0 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | 1 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | 2 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    | 3 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    | 4 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    | 5 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
    | 6 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩
    | 7 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩

private theorem step4_iff (x y : Fin 4) :
    Step cyc4Core (fun u => u.val = 0) x y ↔ y = next4 x := by
  constructor
  · rintro ⟨_, _, _, h⟩
    cases x with | mk xv hxv =>
    match xv with
    | 0 => rcases h with ⟨_, hy⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
           · exact Fin.ext hy
           all_goals cases h
    | 1 => rcases h with ⟨h,_⟩ | ⟨_, hy⟩ | ⟨h,_⟩ | ⟨h,_⟩
           case inr.inl => exact Fin.ext hy
           all_goals cases h
    | 2 => rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_, hy⟩ | ⟨h,_⟩
           case inr.inr.inl => exact Fin.ext hy
           all_goals cases h
    | 3 => rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_, hy⟩
           case inr.inr.inr => exact Fin.ext hy
           all_goals cases h
  · intro h; subst h
    cases x with | mk xv hxv =>
    match xv with
    | 0 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | 1 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | 2 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    | 3 => exact ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private theorem step2_iff (x y : Fin 2) :
    Step cyc2Core (fun u => u.val = 0) x y ↔ y = next2 x := by
  constructor
  · rintro ⟨_, _, _, hNe⟩
    cases x with | mk xv hxv =>
    cases y with | mk yv hyv =>
    match xv, yv with
    | 0, 0 => exact False.elim (hNe rfl)
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => exact False.elim (hNe rfl)
  · intro h; subst h
    cases x with | mk xv hxv =>
    match xv with
    | 0 => exact ⟨⟨0, by decide⟩, rfl, rfl, fun h => by cases congrArg Fin.val h⟩
    | 1 => exact ⟨⟨0, by decide⟩, rfl, rfl, fun h => by cases congrArg Fin.val h⟩

private theorem mod4_next8 (x : Fin 8) : mod4Fn (next8 x) = next4 (mod4Fn x) := by
  cases x with | mk xv hxv =>
  match xv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private theorem mod2_next4 (x : Fin 4) : mod2Fn (next4 x) = next2 (mod2Fn x) := by
  cases x with | mk xv hxv =>
  match xv with
  | 0 | 1 | 2 | 3 => rfl

/-- Theorem 3 (Verified 3-Scale Chain `cyc8Core → cyc4Core → cyc2Core`):
    Constructs an explicit 2-hop `MultiScaleChain` linking `Fin 8 → Fin 4 → Fin 2` via
    non-injective quotient bisimulations and deduces `IsSIW_Strong (Step cyc2Core Env2)`
    directly from Theorem 1. -/
theorem three_scale_cycle_chain_preserves_siw_strong :
    let Env8 : Fin 8 → Prop := fun x => x.val = 0
    let Env2 : Fin 2 → Prop := fun x => x.val = 0
    MultiScaleChain (Step cyc8Core Env8) (Step cyc2Core Env2) (fun _ => True) (fun _ => True) ∧
    IsSIW_Strong (Step cyc2Core Env2) := by
  have hLink84 : AlignedFitStep
      (Step cyc8Core (fun x => x.val = 0))
      (Step cyc4Core (fun x => x.val = 0))
      (fun _ => True) (fun _ => True) (fun x y => y = mod4Fn x) := by
    refine ⟨⟨?_, ?_⟩, fun x _ => ⟨mod4Fn x, rfl⟩, fun _ _ _ _ => trivial,
            fun y _ => ?_, ?_, ?_⟩
    · intro x1 y1 x2 hB h1
      subst hB; rw [step8_iff] at h1; subst h1
      exact ⟨next4 (mod4Fn x1), (step4_iff _ _).mpr rfl, (mod4_next8 x1).symm⟩
    · intro x2 y2 x1 hB h2
      subst hB; rw [step4_iff] at h2; subst h2
      exact ⟨next8 x1, (step8_iff _ _).mpr rfl, (mod4_next8 x1).symm⟩
    · cases y with | mk yv hyv =>
      match yv with
      | 0 => exact ⟨⟨0, by decide⟩, trivial, rfl⟩
      | 1 => exact ⟨⟨1, by decide⟩, trivial, rfl⟩
      | 2 => exact ⟨⟨2, by decide⟩, trivial, rfl⟩
      | 3 => exact ⟨⟨3, by decide⟩, trivial, rfl⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩,
              trivial, trivial, rfl, ?_, (step8_iff _ _).mpr rfl, ?_⟩
      · intro _ h; exact h
      · intro y1' hy1' hStep
        rw [step8_iff] at hStep; subst hStep
        exact absurd (congrArg Fin.val hy1') (by decide)
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, (step8_iff _ _).mpr rfl, ?_⟩
      intro _ h1 h2
      exact absurd (congrArg Fin.val (h1.symm.trans h2)) (by decide)
  have hLink42 : AlignedFitStep
      (Step cyc4Core (fun x => x.val = 0))
      (Step cyc2Core (fun x => x.val = 0))
      (fun _ => True) (fun _ => True) (fun x y => y = mod2Fn x) := by
    refine ⟨⟨?_, ?_⟩, fun x _ => ⟨mod2Fn x, rfl⟩, fun _ _ _ _ => trivial,
            fun y _ => ?_, ?_, ?_⟩
    · intro x1 y1 x2 hB h1
      subst hB; rw [step4_iff] at h1; subst h1
      exact ⟨next2 (mod2Fn x1), (step2_iff _ _).mpr rfl, (mod2_next4 x1).symm⟩
    · intro x2 y2 x1 hB h2
      subst hB; rw [step2_iff] at h2; subst h2
      exact ⟨next4 x1, (step4_iff _ _).mpr rfl, (mod2_next4 x1).symm⟩
    · cases y with | mk yv hyv =>
      match yv with
      | 0 => exact ⟨⟨0, by decide⟩, trivial, rfl⟩
      | 1 => exact ⟨⟨1, by decide⟩, trivial, rfl⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩,
              trivial, trivial, rfl, ?_, (step4_iff _ _).mpr rfl, ?_⟩
      · intro _ h; exact h
      · intro y1' hy1' hStep
        rw [step4_iff] at hStep; subst hStep
        exact absurd (congrArg Fin.val hy1') (by decide)
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, (step4_iff _ _).mpr rfl, ?_⟩
      intro _ h1 h2
      exact absurd (congrArg Fin.val (h1.symm.trans h2)) (by decide)
  have hChain : MultiScaleChain
      (Step cyc8Core (fun x => x.val = 0))
      (Step cyc2Core (fun x => x.val = 0))
      (fun _ => True) (fun _ => True) :=
    MultiScaleChain.step hLink84 (MultiScaleChain.step hLink42 (MultiScaleChain.refl _ _))
  have hViab8 : ∀ x : Fin 8, True → ∃ y : Fin 8, Step cyc8Core (fun u => u.val = 0) x y ∧ True :=
    fun x _ => ⟨next8 x, (step8_iff x (next8 x)).mpr rfl, trivial⟩
  have hSIW8 : IsSIW_Strong (Step cyc8Core (fun u => u.val = 0)) := by
    refine ⟨fun _ => True, hViab8, ?_, ?_⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial,
        (step8_iff _ _).mpr rfl, ?_⟩
      intro hStep
      rw [step8_iff] at hStep
      exact absurd (congrArg Fin.val hStep) (by decide)
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, ?_,
        (step8_iff _ _).mpr rfl⟩
      intro h; cases congrArg Fin.val h
  exact ⟨hChain, multiScaleChain_preserves_siw_strong_recursively.2.2 hChain hViab8 hSIW8⟩

/-! ### Section 2: Positive Non-Extensional Provenance Lifting (Theorem 4) -/

/-- Free history-preserving lift of any `ParticipatoryCore P` onto `HistElem C Base`. -/
def freeHistCore {P : Type} (C : ParticipatoryCore P) (Base : P → Prop) :
    ParticipatoryCore (HistElem C Base) where
  comp a b c := ∃ h : C.comp a.1 b.1 c.1, c.2 = GenTree.step a.2 b.2 h

/-- Theorem 4 (Free History Lift: Sound, Complete, and Origin-Injective, Arbitrary `{P : Type}`):
    `freeHistCore` lifts every valid composition of `C` with full derivation provenance retained
    and guarantees that two lifts constituting the exact same history element share identical
    origin pairs `(a1 = a2 ∧ b1 = b2)`. (`C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN.) -/
theorem free_hist_core_lifts_comp_and_separates_distinct_origins {P : Type}
    (C : ParticipatoryCore P) (Base : P → Prop) :
    (∀ a b c : HistElem C Base, (freeHistCore C Base).comp a b c → C.comp a.1 b.1 c.1) ∧
    (∀ (a b : HistElem C Base) (c : P) (h : C.comp a.1 b.1 c),
      (freeHistCore C Base).comp a b ⟨c, GenTree.step a.2 b.2 h⟩) ∧
    (∀ a1 a2 b1 b2 c : HistElem C Base,
      (freeHistCore C Base).comp a1 b1 c →
      (freeHistCore C Base).comp a2 b2 c →
      a1 = a2 ∧ b1 = b2) := by
  refine ⟨fun _ _ _ ⟨h, _⟩ => h, fun _ _ _ h => ⟨h, rfl⟩, ?_⟩
  rintro ⟨xa1, ta1⟩ ⟨xa2, ta2⟩ ⟨xb1, tb1⟩ ⟨xb2, tb2⟩ ⟨xc, tc⟩ ⟨h1, heq1⟩ ⟨h2, heq2⟩
  have hstep : GenTree.step ta1 tb1 h1 = GenTree.step ta2 tb2 h2 := heq1.symm.trans heq2
  cases hstep
  exact ⟨rfl, rfl⟩

/-! ### Section 3: Endogenous Derived Interface Creation (Theorem 5) -/

/-- Core on `Fin 5` where derivative `2` (`0 + 1 ⇝ 2`) acquires a brand-new affordance `4`
    absent from both `0` and `1` — with zero pre-supplied `PortProfile`. -/
def ifaceGenCore : ParticipatoryCore (Fin 5) where
  comp a b c :=
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 2) ∨
    (a.val = 0 ∧ b.val = 3 ∧ c.val = 0) ∨
    (a.val = 1 ∧ b.val = 3 ∧ c.val = 1) ∨
    (a.val = 2 ∧ b.val = 4 ∧ c.val = 2)

/-- Theorem 5 (Endogenous Composition Creates a Novel Derived Interface):
    From `Base = {0, 1}` with zero imported port tables, constituted derivative `2`
    acquires affordance `4` (`LeftIface ifaceGenCore 2 4`) which belongs to neither
    base ingredient `0` nor `1` — separating `LeftIface 2` from `LeftIface 0`,
    `LeftIface 1`, their union, and their intersection. -/
theorem endogenous_composition_creates_novel_derived_interface :
    let Base : Fin 5 → Prop := fun x => x.val < 2
    let d : Fin 5 := ⟨2, by decide⟩
    let p : Fin 5 := ⟨4, by decide⟩
    IsDerivative ifaceGenCore Base d ∧
    LeftIface ifaceGenCore d p ∧
    ¬ LeftIface ifaceGenCore ⟨0, by decide⟩ p ∧
    ¬ LeftIface ifaceGenCore ⟨1, by decide⟩ p ∧
    ¬ (LeftIface ifaceGenCore ⟨0, by decide⟩ p ∨ LeftIface ifaceGenCore ⟨1, by decide⟩ p) ∧
    ¬ (LeftIface ifaceGenCore ⟨0, by decide⟩ p ∧ LeftIface ifaceGenCore ⟨1, by decide⟩ p) := by
  have hG2 : Gen ifaceGenCore (fun x => x.val < 2) ⟨2, by decide⟩ :=
    Gen.step (Gen.base (x := ⟨0, by decide⟩) (Nat.zero_lt_succ 1))
             (Gen.base (x := ⟨1, by decide⟩) (Nat.lt_succ_self 1))
             (Or.inl ⟨rfl, rfl, rfl⟩)
  have hNot0 : ¬ LeftIface ifaceGenCore ⟨0, by decide⟩ ⟨4, by decide⟩ := by
    rintro ⟨_, ⟨_, h41, _⟩ | ⟨_, h43, _⟩ | ⟨h01, _⟩ | ⟨h02, _⟩⟩
    · exact absurd h41 (by decide)
    · exact absurd h43 (by decide)
    · exact absurd h01 (by decide)
    · exact absurd h02 (by decide)
  have hNot1 : ¬ LeftIface ifaceGenCore ⟨1, by decide⟩ ⟨4, by decide⟩ := by
    rintro ⟨_, ⟨h10, _⟩ | ⟨h10, _⟩ | ⟨_, h43, _⟩ | ⟨h12, _⟩⟩
    · exact absurd h10 (by decide)
    · exact absurd h10 (by decide)
    · exact absurd h43 (by decide)
    · exact absurd h12 (by decide)
  exact ⟨⟨Nat.lt_irrefl 2, hG2⟩,
         ⟨⟨2, by decide⟩, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩,
         hNot0, hNot1,
         fun h => h.elim hNot0 hNot1,
         fun h => hNot0 h.1⟩

/-! ### Section 4: Balanced Bounded Conservation Dichotomy (Theorem 6) -/

/-- Theorem 6 (Balanced Conservation Permits Bounded `IsSIW_Strong`):
    Positive dual of `bounded_strict_conservation_forbids_siw_strong`: under a globally
    bounded valuation `val x ≤ 1` that is *balanced* (`val x = val y`) across every step,
    `cyc2Core` satisfies `IsSIW_Strong` — completing the exact dichotomy between strict
    monotonic dissipation and balanced conservation on bounded carriers. -/
theorem balanced_conservation_permits_bounded_siw_strong :
    let Env2 : Fin 2 → Prop := fun x => x.val = 0
    let val : Fin 2 → Nat := fun _ => 1
    (∀ x : Fin 2, val x ≤ 1) ∧
    (∀ x y : Fin 2, Step cyc2Core Env2 x y → val x = val y) ∧
    IsSIW_Strong (Step cyc2Core Env2) :=
  ⟨fun _ => Nat.le_refl 1,
   fun _ _ _ => rfl,
   stepBisim_alone_can_collapse_siw_strong.2.1⟩

end GRF.MultiScaleRecursiveFitness
