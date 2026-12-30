/-
  GRF/TrackedInvarianceAndMinimalHistory.lean

  Unified Participatory Core (Pass 6) — Tracked Consequential-Differentiation Invariance
  Across Multi-Scale Chains and Minimal Lossless Constitutive-History Forgetting.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - John Myhill (1957) & Anil Nerode (1958), *Proc. AMS* 9, 541–544
      (minimal behavioral congruence quotient)
    - David Park (1981), *LNCS* 104, 167–183 & Robin Milner (1989), *Communication and Concurrency*
      (relational bisimulation and invariant tracking)
    - John C. Baez & Blake S. Pollard (2017), *Rev. Math. Phys.* 29:1750028
      (coarse-graining and interior provenance)
    - GRF Phases W, C2, and Unified Participatory Core Passes 1–5

  Scope:
    1. Tracked vs. existential invariance: proves that preserving `IsSIW_Strong` across
       scales can still erase a *specific* consequential differentiation (Theorem 1), defines
       `TrackedDiffStep` and arbitrary-length `TrackedChain` transporting the exact witness
       triple intact across chains of any finite length (Theorem 2), and instantiates a
       3-scale chain `cyc8Core → cyc4Core → cyc2Core` preserving the exact same parity
       differentiation `(0, 1, 1)` (Theorem 3).
    2. Minimal lossless history forgetting (Myhill–Nerode for constitutive history): proves
       that *every* lossless summary quotient of a higher-order history core refines `CtxEq H`
       (Theorem 4), constructs the choice-free minimal quotient core `HistQuot H` (Theorem 5),
       and demonstrates a concrete partial-forgetting core strictly between full derivation
       trees and flat endpoints — forgetting swap provenance `(0+1 vs 1+0)` while preserving
       route provenance `(2 vs 3)` (Theorem 6; `C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.UnifiedParticipatoryCore
import GRF.UnifiedCoreTheory
import GRF.RecursiveConstitutionAndInvariance
import GRF.CrossScaleFitnessAndConservation
import GRF.MultiScaleRecursiveFitness

namespace GRF.TrackedInvarianceAndMinimalHistory

open GRF.FormalHardening
open GRF.UnifiedParticipatoryCore
open GRF.UnifiedCoreTheory
open GRF.RecursiveConstitutionAndInvariance
open GRF.CrossScaleFitnessAndConservation
open GRF.MultiScaleRecursiveFitness

/-! ### Section 1: Tracking the Same Consequential Differentiation Across Scales (Theorems 1–3) -/

/-- A specific consequential differentiation triple: `x` transitions to `y` while `x'` does not. -/
def DiffWitness {P : Type} (R : P → P → Prop) (x x' y : P) : Prop :=
  R x y ∧ ¬ R x' y

/-- Local successor helpers for the concrete cycle chain `cyc8Core → cyc4Core → cyc2Core`. -/
private def nxt8 (x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨4, by decide⟩
  | 4 => ⟨5, by decide⟩ | 5 => ⟨6, by decide⟩ | 6 => ⟨7, by decide⟩ | _ => ⟨0, by decide⟩

private def nxt4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩

private def nxt2 (x : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩

private theorem s8_iff (x y : Fin 8) :
    Step cyc8Core (fun u => u.val = 0) x y ↔ y = nxt8 x := by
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

private theorem s4_iff (x y : Fin 4) :
    Step cyc4Core (fun u => u.val = 0) x y ↔ y = nxt4 x := by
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

private theorem s2_iff (x y : Fin 2) :
    Step cyc2Core (fun u => u.val = 0) x y ↔ y = nxt2 x := by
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

private theorem mod4_nxt8 (x : Fin 8) : mod4Fn (nxt8 x) = nxt4 (mod4Fn x) := by
  cases x with | mk xv hxv =>
  match xv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private theorem mod2_nxt4 (x : Fin 4) : mod2Fn (nxt4 x) = nxt2 (mod2Fn x) := by
  cases x with | mk xv hxv =>
  match xv with
  | 0 | 1 | 2 | 3 => rfl

/-- Theorem 1 (Existential `IsSIW_Strong` Preservation Can Erase a Specific Differentiation):
    Under the valid parity `FitBisim` `mod2Fn : Fin 4 → Fin 2` preserving `IsSIW_Strong`,
    the specific contrast `(0, 2, 1)` holds in `cyc4Core` (`0 → 1`, `¬ (2 → 1)`) yet is
    erased in `cyc2Core` because `mod2Fn 0 = mod2Fn 2 = 0`. -/
theorem existential_siw_preservation_can_erase_specific_contrast :
    let Env4 : Fin 4 → Prop := fun x => x.val = 0
    let Env2 : Fin 2 → Prop := fun x => x.val = 0
    DiffWitness (Step cyc4Core Env4) ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ∧
    IsSIW_Strong (Step cyc2Core Env2) ∧
    ¬ DiffWitness (Step cyc2Core Env2)
        (mod2Fn ⟨0, by decide⟩) (mod2Fn ⟨2, by decide⟩) (mod2Fn ⟨1, by decide⟩) := by
  refine ⟨⟨(s4_iff _ _).mpr rfl, ?_⟩, cyc4_to_cyc2_realizes_nonbijective_fitBisim.2.2.1, ?_⟩
  · intro h
    rw [s4_iff] at h
    exact absurd (congrArg Fin.val h) (by decide)
  · rintro ⟨hYes, hNo⟩
    exact hNo hYes

/-- One transformation link explicitly tracking a specific differentiation triple across scales. -/
structure TrackedDiffStep {P1 P2 : Type}
    (R1 : P1 → P1 → Prop) (R2 : P2 → P2 → Prop) (B : P1 → P2 → Prop)
    (x1 x1' y1 : P1) (x2 x2' y2 : P2) where
  bisim : StepBisim R1 R2 B
  relX  : B x1 x2
  relX' : B x1' x2'
  relY  : B y1 y2
  uniqY : ∀ y2', B y1 y2' → y2' = y2
  sepY  : ∀ y1', B y1' y2 → ¬ R1 x1' y1'

/-- Arbitrary-length chain tracking the exact same consequential differentiation triple. -/
inductive TrackedChain :
    ∀ {P1 P2 : Type}, (P1 → P1 → Prop) → (P2 → P2 → Prop) → (P1 → P2 → Prop) →
    P1 → P1 → P1 → P2 → P2 → P2 → Prop where
  | refl {P : Type} (R : P → P → Prop) (x x' y : P) :
      TrackedChain R R Eq x x' y x x' y
  | step {P1 P2 P3 : Type}
      {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop} {R3 : P3 → P3 → Prop}
      {B12 : P1 → P2 → Prop} {B23 : P2 → P3 → Prop}
      {x1 x1' y1 : P1} {x2 x2' y2 : P2} {x3 x3' y3 : P3} :
      TrackedDiffStep R1 R2 B12 x1 x1' y1 x2 x2' y2 →
      TrackedChain R2 R3 B23 x2 x2' y2 x3 x3' y3 →
      TrackedChain R1 R3 (relComp B12 B23) x1 x1' y1 x3 x3' y3

/-- Theorem 2 (Tracked Chains Preserve the Exact Same Consequential Differentiation,
    Arbitrary Chain Length):
    Across any finite `TrackedChain`, the composed relation tracks all three elements of the
    triple and transports `DiffWitness` intact without collapsing or substituting a different
    contrast. -/
theorem trackedChain_preserves_same_consequential_differentiation
    {P1 P2 : Type} {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop} {B : P1 → P2 → Prop}
    {x1 x1' y1 : P1} {x2 x2' y2 : P2}
    (hChain : TrackedChain R1 R2 B x1 x1' y1 x2 x2' y2) :
    (B x1 x2 ∧ B x1' x2' ∧ B y1 y2) ∧
    (DiffWitness R1 x1 x1' y1 → DiffWitness R2 x2 x2' y2) := by
  induction hChain with
  | refl =>
    exact ⟨⟨rfl, rfl, rfl⟩, id⟩
  | step hLink _ ih =>
    refine ⟨⟨⟨_, hLink.relX, ih.1.1⟩, ⟨_, hLink.relX', ih.1.2.1⟩, ⟨_, hLink.relY, ih.1.2.2⟩⟩, ?_⟩
    rintro ⟨hR1, _⟩
    apply ih.2
    refine ⟨?_, ?_⟩
    · obtain ⟨y2', hR2, hBy2'⟩ := hLink.bisim.fwd _ _ _ hLink.relX hR1
      rw [hLink.uniqY y2' hBy2'] at hR2
      exact hR2
    · intro hR2'
      obtain ⟨y1', hR1', hBy1'⟩ := hLink.bisim.bwd _ _ _ hLink.relX' hR2'
      exact hLink.sepY y1' hBy1' hR1'

/-- Theorem 3 (Verified 3-Scale Chain Tracking the Exact Same Parity Contrast):
    Constructs a 2-hop `TrackedChain` across `cyc8Core → cyc4Core → cyc2Core` transporting
    the exact parity contrast `(0, 1, 1)` intact across both non-injective quotients
    (`Fin 8 → Fin 4 → Fin 2`), concluding `DiffWitness (Step cyc2Core Env2) 0 1 1` directly
    from Theorem 2. -/
theorem three_scale_chain_tracks_same_parity_contrast :
    let Env8 : Fin 8 → Prop := fun x => x.val = 0
    let Env2 : Fin 2 → Prop := fun x => x.val = 0
    ∃ B : Fin 8 → Fin 2 → Prop,
      TrackedChain (Step cyc8Core Env8) (Step cyc2Core Env2) B
        ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
        ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ∧
      DiffWitness (Step cyc2Core Env2) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ := by
  have hB84 : StepBisim (Step cyc8Core (fun u => u.val = 0))
      (Step cyc4Core (fun u => u.val = 0)) (fun x y => y = mod4Fn x) := by
    refine ⟨?_, ?_⟩
    · intro x1 y1 x2 hB h1
      subst hB; rw [s8_iff] at h1; subst h1
      exact ⟨nxt4 (mod4Fn x1), (s4_iff _ _).mpr rfl, (mod4_nxt8 x1).symm⟩
    · intro x2 y2 x1 hB h2
      subst hB; rw [s4_iff] at h2; subst h2
      exact ⟨nxt8 x1, (s8_iff _ _).mpr rfl, (mod4_nxt8 x1).symm⟩
  have hB42 : StepBisim (Step cyc4Core (fun u => u.val = 0))
      (Step cyc2Core (fun u => u.val = 0)) (fun x y => y = mod2Fn x) := by
    refine ⟨?_, ?_⟩
    · intro x1 y1 x2 hB h1
      subst hB; rw [s4_iff] at h1; subst h1
      exact ⟨nxt2 (mod2Fn x1), (s2_iff _ _).mpr rfl, (mod2_nxt4 x1).symm⟩
    · intro x2 y2 x1 hB h2
      subst hB; rw [s2_iff] at h2; subst h2
      exact ⟨nxt4 x1, (s4_iff _ _).mpr rfl, (mod2_nxt4 x1).symm⟩
  have hLink84 : TrackedDiffStep
      (Step cyc8Core (fun u => u.val = 0))
      (Step cyc4Core (fun u => u.val = 0))
      (fun x y => y = mod4Fn x)
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ := by
    refine ⟨hB84, rfl, rfl, rfl, ?_, ?_⟩
    · intro _ h; exact h
    · intro y1' hy1' hStep
      rw [s8_iff] at hStep; subst hStep
      exact absurd (congrArg Fin.val hy1') (by decide)
  have hLink42 : TrackedDiffStep
      (Step cyc4Core (fun u => u.val = 0))
      (Step cyc2Core (fun u => u.val = 0))
      (fun x y => y = mod2Fn x)
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ := by
    refine ⟨hB42, rfl, rfl, rfl, ?_, ?_⟩
    · intro _ h; exact h
    · intro y1' hy1' hStep
      rw [s4_iff] at hStep; subst hStep
      exact absurd (congrArg Fin.val hy1') (by decide)
  have hChain := TrackedChain.step hLink84 (TrackedChain.step hLink42 (TrackedChain.refl _ _ _ _))
  have hDiff8 : DiffWitness (Step cyc8Core (fun u => u.val = 0))
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ := by
    refine ⟨(s8_iff _ _).mpr rfl, ?_⟩
    intro h; rw [s8_iff] at h
    exact absurd (congrArg Fin.val h) (by decide)
  exact ⟨_, hChain, (trackedChain_preserves_same_consequential_differentiation hChain).2 hDiff8⟩

/-! ### Section 2: Minimal Lossless Constitutive-History Forgetting (Theorems 4–6) -/

/-- Theorem 4 (Myhill–Nerode Optimality: Every Lossless History Summary Refines `CtxEq H`):
    Universally across arbitrary `{P Q : Type}`, if any forgetting map `q : HistElem C Base → Q`
    losslessly reconstructs `H.comp`, then any two histories identified by `q` are necessarily
    contextually indistinguishable (`CtxEq H`). Thus `CtxEq H` is the *coarsest* lossless
    history quotient (`C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN). -/
theorem minimal_lossless_history_forgetting_is_ctxEq {P Q : Type}
    (C : ParticipatoryCore P) (Base : P → Prop)
    (H : ParticipatoryCore (HistElem C Base))
    (q : HistElem C Base → Q) (F : Q → Q → Q → Prop)
    (hLossless : ∀ a b c : HistElem C Base, H.comp a b c ↔ F (q a) (q b) (q c))
    (a b : HistElem C Base) (hq : q a = q b) :
    CtxEq H a b := by
  intro e z
  constructor
  · refine (hLossless a e z).trans ?_
    rw [hq]
    exact (hLossless b e z).symm
  · refine (hLossless e a z).trans ?_
    rw [hq]
    exact (hLossless e b z).symm

/-- Minimal behavioral quotient of constitutive histories modulo `CtxEq H`. -/
def HistQuot {P : Type} {C : ParticipatoryCore P} {Base : P → Prop}
    (H : ParticipatoryCore (HistElem C Base)) : Type :=
  Quot (CtxEq H)

/-- Induced participatory relation on `HistQuot H` (nested `Quot.lift`, zero `Classical.choice`). -/
def quotComp {P : Type} {C : ParticipatoryCore P} {Base : P → Prop}
    (H : ParticipatoryCore (HistElem C Base)) :
    HistQuot H → HistQuot H → HistQuot H → Prop :=
  Quot.lift
    (fun a =>
      Quot.lift
        (fun b q3 => ∃ c : HistElem C Base, Quot.mk (CtxEq H) c = q3 ∧ H.comp a b c)
        (by
          intro b1 b2 hb
          funext q3
          apply propext
          constructor
          · rintro ⟨c, hc, hcomp⟩
            exact ⟨c, hc, (ctxEq_input_congruence_universal H a a b1 b2 c
              ((ctxEq_equiv_and_unselective_collapse H).1 a) hb).mp hcomp⟩
          · rintro ⟨c, hc, hcomp⟩
            exact ⟨c, hc, (ctxEq_input_congruence_universal H a a b1 b2 c
              ((ctxEq_equiv_and_unselective_collapse H).1 a) hb).mpr hcomp⟩))
    (by
      intro a1 a2 ha
      funext q2
      refine Quot.inductionOn q2 fun b => ?_
      funext q3
      apply propext
      constructor
      · rintro ⟨c, hc, hcomp⟩
        exact ⟨c, hc, (ctxEq_input_congruence_universal H a1 a2 b b c ha
          ((ctxEq_equiv_and_unselective_collapse H).1 b)).mp hcomp⟩
      · rintro ⟨c, hc, hcomp⟩
        exact ⟨c, hc, (ctxEq_input_congruence_universal H a1 a2 b b c ha
          ((ctxEq_equiv_and_unselective_collapse H).1 b)).mpr hcomp⟩)

/-- Theorem 5 (Choice-Free Quotient Lift Over `HistQuot H`, Arbitrary `{P : Type}`):
    `quotComp H` faithfully lifts `H.comp` onto `HistQuot H = Quot (CtxEq H)` with zero
    `Classical.choice` (`['propext', 'Quot.sound']`), and input slots remain exactly
    congruent modulo `CtxEq H`. -/
theorem history_quotient_lifts_participation_without_choice {P : Type}
    (C : ParticipatoryCore P) (Base : P → Prop)
    (H : ParticipatoryCore (HistElem C Base)) :
    (∀ a b c : HistElem C Base,
      H.comp a b c → quotComp H (Quot.mk _ a) (Quot.mk _ b) (Quot.mk _ c)) ∧
    (∀ a b c : HistElem C Base,
      quotComp H (Quot.mk _ a) (Quot.mk _ b) (Quot.mk _ c) ↔
        ∃ c' : HistElem C Base, Quot.mk (CtxEq H) c' = Quot.mk (CtxEq H) c ∧ H.comp a b c') ∧
    (∀ a a' b b' c : HistElem C Base,
      CtxEq H a a' → CtxEq H b b' → (H.comp a b c ↔ H.comp a' b' c)) :=
  ⟨fun _ _ c h => ⟨c, rfl, h⟩,
   fun _ _ _ => Iff.rfl,
   ctxEq_input_congruence_universal H⟩

/-- Core on `Fin 5` admitting three distinct derivation trees of endpoint `4`:
    `t1` (`0+1⇝2⇝4`), `t2` (`1+0⇝2⇝4`), and `t3` (`0+1⇝3⇝4`). -/
def threeHistCore : ParticipatoryCore (Fin 5) where
  comp a b c :=
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 2) ∨
    (a.val = 1 ∧ b.val = 0 ∧ c.val = 2) ∨
    (a.val = 2 ∧ b.val = 1 ∧ c.val = 4) ∨
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 3) ∨
    (a.val = 3 ∧ b.val = 1 ∧ c.val = 4)

/-- Higher-order core sensitive only to whether a derivation passed through node `2`
    (forgetting whether `2` arose from `0+1` or `1+0`, while separating node `2` from `3`). -/
def histCoreMid : ParticipatoryCore (HistElem threeHistCore (fun x => x.val < 2)) where
  comp a b c :=
    UsesNode a.2 ⟨2, by decide⟩ ∧ UsesNode b.2 ⟨2, by decide⟩ ∧ UsesNode c.2 ⟨2, by decide⟩

/-- Theorem 6 (Partial History Forgetting Strictly Between Full Provenance and Flat Endpoints):
    Demonstrates exact selective forgetting on `histCoreMid`:
    - `t1` (`0+1⇝2⇝4`) and `t2` (`1+0⇝2⇝4`) are distinct trees (`t1 ≠ t2`), yet safely
      forgettable (`CtxEq histCoreMid ⟨4, t1⟩ ⟨4, t2⟩`);
    - `t1` and `t3` (`0+1⇝3⇝4`) share endpoint `4`, yet are irreducibly distinct
      (`¬ CtxEq histCoreMid ⟨4, t1⟩ ⟨4, t3⟩`);
    - hence flat endpoint projection loses consequential history (`¬ FactorsThroughEndpoints`). -/
theorem partial_history_forgetting_strictly_between_free_and_endpoint :
    let Base : Fin 5 → Prop := fun x => x.val < 2
    ∃ (t1 t2 t3 : GenTree threeHistCore Base ⟨4, by decide⟩),
      t1 ≠ t2 ∧
      CtxEq histCoreMid ⟨⟨4, by decide⟩, t1⟩ ⟨⟨4, by decide⟩, t2⟩ ∧
      ¬ CtxEq histCoreMid ⟨⟨4, by decide⟩, t1⟩ ⟨⟨4, by decide⟩, t3⟩ ∧
      ¬ FactorsThroughEndpoints histCoreMid := by
  let b0 : GenTree threeHistCore (fun x => x.val < 2) ⟨0, by decide⟩ :=
    GenTree.base (Nat.zero_lt_succ 1)
  let b1 : GenTree threeHistCore (fun x => x.val < 2) ⟨1, by decide⟩ :=
    GenTree.base (Nat.lt_succ_self 1)
  let d2a : GenTree threeHistCore (fun x => x.val < 2) ⟨2, by decide⟩ :=
    GenTree.step b0 b1 (Or.inl ⟨rfl, rfl, rfl⟩)
  let d2b : GenTree threeHistCore (fun x => x.val < 2) ⟨2, by decide⟩ :=
    GenTree.step b1 b0 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  let d3 : GenTree threeHistCore (fun x => x.val < 2) ⟨3, by decide⟩ :=
    GenTree.step b0 b1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  let t1 : GenTree threeHistCore (fun x => x.val < 2) ⟨4, by decide⟩ :=
    GenTree.step d2a b1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  let t2 : GenTree threeHistCore (fun x => x.val < 2) ⟨4, by decide⟩ :=
    GenTree.step d2b b1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  let t3 : GenTree threeHistCore (fun x => x.val < 2) ⟨4, by decide⟩ :=
    GenTree.step d3 b1 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
  have hU1 : UsesNode t1 ⟨2, by decide⟩ := Or.inr (Or.inl (Or.inl rfl))
  have hU2 : UsesNode t2 ⟨2, by decide⟩ := Or.inr (Or.inl (Or.inl rfl))
  have hNotU3 : ¬ UsesNode t3 ⟨2, by decide⟩ := by
    intro hu
    rcases hu with h4 | hD3 | hB1
    · cases h4
    · rcases hD3 with h3 | hB0 | hB1'
      · cases h3
      · cases hB0
      · cases hB1'
    · cases hB1
  have hNe12 : t1 ≠ t2 := by
    let firstLeaf : ∀ {x : Fin 5}, GenTree threeHistCore (fun u => u.val < 2) x → Nat
      | _, .base (x := u) _ => u.val
      | _, .step (.step (.base (x := u) _) _ _) _ _ => u.val
      | _, .step _ _ _ => 99
    intro h
    have hv : firstLeaf t1 = firstLeaf t2 := congrArg firstLeaf h
    exact absurd hv (by decide)
  have hEq12 : CtxEq histCoreMid ⟨⟨4, by decide⟩, t1⟩ ⟨⟨4, by decide⟩, t2⟩ := by
    intro _ _
    exact ⟨⟨fun ⟨_, hb, hc⟩ => ⟨hU2, hb, hc⟩, fun ⟨_, hb, hc⟩ => ⟨hU1, hb, hc⟩⟩,
           ⟨fun ⟨ha, _, hc⟩ => ⟨ha, hU2, hc⟩, fun ⟨ha, _, hc⟩ => ⟨ha, hU1, hc⟩⟩⟩
  have hNe13 : ¬ CtxEq histCoreMid ⟨⟨4, by decide⟩, t1⟩ ⟨⟨4, by decide⟩, t3⟩ := by
    intro hEq
    have h3 : histCoreMid.comp ⟨⟨4, by decide⟩, t3⟩ ⟨⟨4, by decide⟩, t1⟩ ⟨⟨4, by decide⟩, t1⟩ :=
      (hEq ⟨⟨4, by decide⟩, t1⟩ ⟨⟨4, by decide⟩, t1⟩).1.mp ⟨hU1, hU1, hU1⟩
    exact hNotU3 h3.1
  have hNoFact : ¬ FactorsThroughEndpoints histCoreMid := by
    intro hFact
    have hInv := (history_irreducibility_iff_ctxEq_on_derivations
      threeHistCore (fun x => x.val < 2) histCoreMid).mp hFact
    have h3 : histCoreMid.comp ⟨⟨4, by decide⟩, t3⟩ ⟨⟨4, by decide⟩, t1⟩ ⟨⟨4, by decide⟩, t1⟩ :=
      (hInv ⟨⟨4, by decide⟩, t1⟩ ⟨⟨4, by decide⟩, t3⟩
            ⟨⟨4, by decide⟩, t1⟩ ⟨⟨4, by decide⟩, t1⟩
            ⟨⟨4, by decide⟩, t1⟩ ⟨⟨4, by decide⟩, t1⟩ rfl rfl rfl).mp ⟨hU1, hU1, hU1⟩
    exact hNotU3 h3.1
  exact ⟨t1, t2, t3, hNe12, hEq12, hNe13, hNoFact⟩

end GRF.TrackedInvarianceAndMinimalHistory
