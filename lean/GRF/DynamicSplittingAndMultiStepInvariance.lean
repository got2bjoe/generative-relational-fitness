/-
  GRF/DynamicSplittingAndMultiStepInvariance.lean

  Unified Participatory Core (Pass 8) — Environment-Relative Equivalence Splitting Under
  Endogenous Constitution & Automatic Multi-Step Upgrade of `ExactContrastBisim`.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - John Myhill (1957) & Anil Nerode (1958), *Proc. AMS* 9, 541–544
      (context-relative behavioral equivalence)
    - David Park (1981), *LNCS* 104, 167–183 & Robin Milner (1989), *Communication and Concurrency*
      (bisimulation and multi-step reachability)
    - GRF Phases W, C2, and Unified Participatory Core Passes 1–7

  Scope:
    1. Dynamic equivalence under changing conditions: defines environment-relative three-role
       equivalence `EnvCtxEq C Env`, proves equivalence, antitonicity, and convergence to
       global `FullCtxEq` (Theorem 1), shows endogenous constitution splitting two previously
       indistinguishable participants and a cut collapsing them back (Theorem 2), and proves
       premature forgetting forbids reconstructing future distinctions (Theorem 3).
    2. Multi-step invariance upgrade: proves `StepBisim` preserves and reflects `n`-step
       reachability (Theorem 4), proves that 1-step `ExactContrastBisim` *automatically*
       preserves ALL positive finite-path `(n + 1)`-step differentiations with zero extra
       hypotheses (Theorem 5), and verifies genuine non-bijective depth-0 compression under
       `ExactContrastBisim` (Theorem 6; `C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.UnifiedParticipatoryCore
import GRF.UnifiedCoreTheory
import GRF.RecursiveConstitutionAndInvariance
import GRF.CrossScaleFitnessAndConservation
import GRF.TrackedInvarianceAndMinimalHistory
import GRF.ThreeRoleQuotientAndExactInvariance

namespace GRF.DynamicSplittingAndMultiStepInvariance

open GRF.FormalHardening
open GRF.UnifiedParticipatoryCore
open GRF.UnifiedCoreTheory
open GRF.RecursiveConstitutionAndInvariance
open GRF.CrossScaleFitnessAndConservation
open GRF.TrackedInvarianceAndMinimalHistory
open GRF.ThreeRoleQuotientAndExactInvariance

/-! ### Section 1: Dynamic Environment-Relative Equivalence & Premature Forgetting (Theorems 1–3) -/

/-- Three-role contextual equivalence restricted to partners drawn from `Env`. -/
def EnvCtxEq {P : Type} (C : ParticipatoryCore P) (Env : P → Prop) (x y : P) : Prop :=
  ∀ a b : P, Env a → Env b →
    (C.comp x a b ↔ C.comp y a b) ∧
    (C.comp a x b ↔ C.comp a y b) ∧
    (C.comp a b x ↔ C.comp a b y)

/-- Theorem 1 (`EnvCtxEq` Equivalence, Antitonicity & Global Limit, Arbitrary `{P : Type}`):
    Enlarging available participation conditions can only refine (split) equivalence classes,
    never merge already-distinguished participants; at `Env = True`, `EnvCtxEq` coincides
    exactly with global `FullCtxEq`. -/
theorem envCtxEq_antitone_and_full_limit {P : Type} (C : ParticipatoryCore P) :
    (∀ Env : P → Prop,
      (∀ x, EnvCtxEq C Env x x) ∧
      (∀ x y, EnvCtxEq C Env x y → EnvCtxEq C Env y x) ∧
      (∀ x y z, EnvCtxEq C Env x y → EnvCtxEq C Env y z → EnvCtxEq C Env x z)) ∧
    (∀ Env1 Env2 : P → Prop,
      (∀ u, Env1 u → Env2 u) →
      ∀ x y, EnvCtxEq C Env2 x y → EnvCtxEq C Env1 x y) ∧
    (∀ x y, FullCtxEq C x y ↔ EnvCtxEq C (fun _ => True) x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Env
    refine ⟨?_, ?_, ?_⟩
    · intro x _ _ _ _; exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    · intro x y hxy a b ha hb
      exact ⟨(hxy a b ha hb).1.symm, (hxy a b ha hb).2.1.symm, (hxy a b ha hb).2.2.symm⟩
    · intro x y z hxy hyz a b ha hb
      exact ⟨(hxy a b ha hb).1.trans (hyz a b ha hb).1,
             (hxy a b ha hb).2.1.trans (hyz a b ha hb).2.1,
             (hxy a b ha hb).2.2.trans (hyz a b ha hb).2.2⟩
  · intro Env1 Env2 hSub x y hxy a b ha hb
    exact hxy a b (hSub a ha) (hSub b hb)
  · intro x y
    exact ⟨fun h a b _ _ => h a b, fun h a b => h a b trivial trivial⟩

/-- Core on `Fin 5`: `Base = {0, 1}` constitutes derivative probe `2` (`0 + 1 ⇝ 2`);
    `3` reacts with `2` (`3 + 2 ⇝ 0`) while `4` does not. -/
def splitProbeCore : ParticipatoryCore (Fin 5) where
  comp a b c :=
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 2) ∨
    (a.val = 3 ∧ b.val = 2 ∧ c.val = 0)

/-- Theorem 2 (Endogenous Constitution Splits & Cut Collapses Equivalence):
    - Under `Base = {0, 1}`, participants `3` and `4` are indistinguishable (`EnvCtxEq`).
    - Constituting derivative probe `2` (`0 + 1 ⇝ 2`) and adjoining it to `Base` splits
      `3` and `4` (`¬ EnvCtxEq`).
    - Surgically removing `2` collapses them back into indistinguishability. -/
theorem endogenous_constitution_splits_and_cut_collapses_equivalence :
    let Base : Fin 5 → Prop := fun x => x.val < 2
    let p2 : Fin 5 := ⟨2, by decide⟩
    let x3 : Fin 5 := ⟨3, by decide⟩
    let x4 : Fin 5 := ⟨4, by decide⟩
    EnvCtxEq splitProbeCore Base x3 x4 ∧
    IsDerivative splitProbeCore Base p2 ∧
    ¬ EnvCtxEq splitProbeCore (addEnv Base p2) x3 x4 ∧
    EnvCtxEq splitProbeCore (fun u => addEnv Base p2 u ∧ u.val ≠ 2) x3 x4 := by
  have hG2 : Gen splitProbeCore (fun x => x.val < 2) ⟨2, by decide⟩ :=
    Gen.step (Gen.base (x := ⟨0, by decide⟩) (Nat.zero_lt_succ 1))
             (Gen.base (x := ⟨1, by decide⟩) (Nat.lt_succ_self 1))
             (Or.inl ⟨rfl, rfl, rfl⟩)
  have hEqWithout2 : ∀ (Env : Fin 5 → Prop), (∀ u, Env u → u.val < 2) →
      EnvCtxEq splitProbeCore Env ⟨3, by decide⟩ ⟨4, by decide⟩ := by
    intro Env hSub a b ha hb
    have haLt : a.val < 2 := hSub a ha
    have hbLt : b.val < 2 := hSub b hb
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro (⟨h30, _⟩ | ⟨_, hb2, _⟩)
      · exact absurd h30 (by decide)
      · rw [hb2] at haLt; exact absurd haLt (by decide)
    · rintro (⟨h40, _⟩ | ⟨h43, _⟩)
      · exact absurd h40 (by decide)
      · exact absurd h43 (by decide)
    · rintro (⟨_, h31, _⟩ | ⟨_, h32, _⟩)
      · exact absurd h31 (by decide)
      · exact absurd h32 (by decide)
    · rintro (⟨_, h41, _⟩ | ⟨_, h42, _⟩)
      · exact absurd h41 (by decide)
      · exact absurd h42 (by decide)
    · rintro (⟨_, _, h32⟩ | ⟨_, _, h30⟩)
      · exact absurd h32 (by decide)
      · exact absurd h30 (by decide)
    · rintro (⟨_, _, h42⟩ | ⟨_, _, h40⟩)
      · exact absurd h42 (by decide)
      · exact absurd h40 (by decide)
  refine ⟨hEqWithout2 _ (fun _ h => h), ⟨Nat.lt_irrefl 2, hG2⟩, ?_, ?_⟩
  · intro hEq
    have h420 : splitProbeCore.comp ⟨4, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ :=
      (hEq ⟨2, by decide⟩ ⟨0, by decide⟩ (Or.inr rfl) (Or.inl (Nat.zero_lt_succ 1))).1.mp
        (Or.inr ⟨rfl, rfl, rfl⟩)
    rcases h420 with ⟨h40, _⟩ | ⟨h43, _⟩
    · exact absurd h40 (by decide)
    · exact absurd h43 (by decide)
  · apply hEqWithout2
    rintro u ⟨hBase | hEq2, hNe2⟩
    · exact hBase
    · rw [hEq2] at hNe2; exact absurd rfl hNe2

/-- Whether a summary map `q` faithfully reconstructs `C.comp` against all `Env`-partners
    at participants `x` and `y`. -/
def ReconstructsOnPair {P Q : Type} (C : ParticipatoryCore P) (Env : P → Prop)
    (q : P → Q) (F : Q → Q → Q → Prop) (x y : P) : Prop :=
  ∀ a b : P, Env a → Env b →
    (C.comp x a b ↔ F (q x) (q a) (q b)) ∧
    (C.comp y a b ↔ F (q y) (q a) (q b)) ∧
    (C.comp a x b ↔ F (q a) (q x) (q b)) ∧
    (C.comp a y b ↔ F (q a) (q y) (q b)) ∧
    (C.comp a b x ↔ F (q a) (q b) (q x)) ∧
    (C.comp a b y ↔ F (q a) (q b) (q y))

/-- Theorem 3 (Premature Environment Quotient Forbids Recovering Future Distinctions,
    Arbitrary `{P Q : Type}`):
    If a summary map `q` permanently merges `x` and `y` (`q x = q y`), then no relation `F`
    over the compressed representation can recover any distinction between `x` and `y` that
    later emerges under an expanded environment `Env2`. -/
theorem premature_env_quotient_forbids_future_distinction {P Q : Type}
    (C : ParticipatoryCore P) (Env2 : P → Prop) (q : P → Q) (x y : P)
    (hMerged : q x = q y) (hSplit : ¬ EnvCtxEq C Env2 x y) :
    ¬ ∃ F : Q → Q → Q → Prop, ReconstructsOnPair C Env2 q F x y := by
  rintro ⟨F, hF⟩
  apply hSplit
  intro a b ha hb
  rcases hF a b ha hb with ⟨hx1, hy1, hx2, hy2, hx3, hy3⟩
  refine ⟨?_, ?_, ?_⟩
  · refine hx1.trans ?_; rw [hMerged]; exact hy1.symm
  · refine hx2.trans ?_; rw [hMerged]; exact hy2.symm
  · refine hx3.trans ?_; rw [hMerged]; exact hy3.symm

/-! ### Section 2: Automatic Multi-Step Upgrade of `ExactContrastBisim` (Theorems 4–6) -/

/-- Exact `n`-step reachability inside a binary transition relation `R`. -/
def ReachStep {P : Type} (R : P → P → Prop) : Nat → P → P → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z : P, R x z ∧ ReachStep R n z y

/-- An `n`-step consequential differentiation triple. -/
def DiffWitnessN {P : Type} (R : P → P → Prop) (n : Nat) (x x' y : P) : Prop :=
  ReachStep R n x y ∧ ¬ ReachStep R n x' y

private theorem reachStep_snoc {P : Type} {R : P → P → Prop} {n : Nat} {x w y : P}
    (hPre : ReachStep R n x w) (hLast : R w y) : ReachStep R (n + 1) x y := by
  induction n generalizing x with
  | zero =>
    subst hPre
    exact ⟨y, hLast, rfl⟩
  | succ k ih =>
    rcases hPre with ⟨z, hxz, hzw⟩
    exact ⟨z, hxz, ih hzw⟩

private theorem reachStep_unsnoc {P : Type} {R : P → P → Prop} {n : Nat} {x y : P}
    (h : ReachStep R (n + 1) x y) : ∃ w : P, ReachStep R n x w ∧ R w y := by
  induction n generalizing x with
  | zero =>
    rcases h with ⟨z, hxz, hzy⟩
    subst hzy
    exact ⟨x, rfl, hxz⟩
  | succ k ih =>
    rcases h with ⟨z, hxz, hzy⟩
    obtain ⟨w, hzw, hwy⟩ := ih hzy
    exact ⟨w, ⟨z, hxz, hzw⟩, hwy⟩

/-- Theorem 4 (`StepBisim` Preserves and Reflects `n`-Step Reachability, Arbitrary `{P1 P2 : Type}`): -/
theorem stepBisim_preserves_and_reflects_n_step_reachability {P1 P2 : Type}
    (R1 : P1 → P1 → Prop) (R2 : P2 → P2 → Prop) (B : P1 → P2 → Prop)
    (hB : StepBisim R1 R2 B) :
    (∀ n x1 x2 y1, B x1 x2 → ReachStep R1 n x1 y1 →
      ∃ y2, ReachStep R2 n x2 y2 ∧ B y1 y2) ∧
    (∀ n x1 x2 y2, B x1 x2 → ReachStep R2 n x2 y2 →
      ∃ y1, ReachStep R1 n x1 y1 ∧ B y1 y2) := by
  refine ⟨?_, ?_⟩
  · intro n
    induction n with
    | zero =>
      intro x1 x2 y1 hBx hy
      subst hy
      exact ⟨x2, rfl, hBx⟩
    | succ k ih =>
      rintro x1 x2 y1 hBx ⟨z1, hxz, hzy⟩
      obtain ⟨z2, hxz2, hBz⟩ := hB.fwd x1 z1 x2 hBx hxz
      obtain ⟨y2, hzy2, hBy⟩ := ih z1 z2 y1 hBz hzy
      exact ⟨y2, ⟨z2, hxz2, hzy2⟩, hBy⟩
  · intro n
    induction n with
    | zero =>
      intro x1 x2 y2 hBx hy
      subst hy
      exact ⟨x1, rfl, hBx⟩
    | succ k ih =>
      rintro x1 x2 y2 hBx ⟨z2, hxz, hzy⟩
      obtain ⟨z1, hxz1, hBz⟩ := hB.bwd x2 z2 x1 hBx hxz
      obtain ⟨y1, hzy1, hBy⟩ := ih z1 z2 y2 hBz hzy
      exact ⟨y1, ⟨z1, hxz1, hzy1⟩, hBy⟩

/-- Theorem 5 (`ExactContrastBisim` Automatically Preserves ALL Positive Path Differentiations,
    Arbitrary `{P1 P2 : Type}`, `0` axioms):
    One-step `ExactContrastBisim` requires zero extra hypotheses to preserve every
    `(n + 1)`-step consequential differentiation simultaneously across all `n : Nat`. -/
theorem exactContrastBisim_automatically_preserves_all_positive_path_differentiations
    {P1 P2 : Type} {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop} {B : P1 → P2 → Prop}
    (hE : ExactContrastBisim R1 R2 B) :
    ∀ (n : Nat) (x1 x1' y1 : P1),
      DiffWitnessN R1 (n + 1) x1 x1' y1 →
      ∃ x2 x2' y2 : P2,
        B x1 x2 ∧ B x1' x2' ∧ B y1 y2 ∧ DiffWitnessN R2 (n + 1) x2 x2' y2 := by
  intro n x1 x1' y1 ⟨hReach1, hNotReach1'⟩
  have hNR := stepBisim_preserves_and_reflects_n_step_reachability R1 R2 B hE.bisim
  obtain ⟨x2, hBx1⟩ := hE.leftTotal x1
  obtain ⟨x2', hBx1'⟩ := hE.leftTotal x1'
  obtain ⟨y2, hReach2, hBy1⟩ := hNR.1 (n + 1) x1 x2 y1 hBx1 hReach1
  refine ⟨x2, x2', y2, hBx1, hBx1', hBy1, hReach2, ?_⟩
  intro hReach2'
  obtain ⟨w2', hPre2', hLast2'⟩ := reachStep_unsnoc hReach2'
  obtain ⟨w1', hPre1', hBw1'⟩ := hNR.2 n x1' x2' w2' hBx1' hPre2'
  obtain ⟨y1', hLast1', hBy1'⟩ := hE.bisim.bwd w2' y2 w1' hBw1' hLast2'
  obtain ⟨w1, _, hLast1⟩ := reachStep_unsnoc hReach1
  have hNotLast : ¬ R1 w1' y1 := fun r => hNotReach1' (reachStep_snoc hPre1' r)
  exact hE.sep w1 w1' y1 y2 hBy1 hLast1 hNotLast y1' hBy1' hLast1'

/-- Non-bijective source relation on `Fin 3`: `0 → 1`, `1 → 0`, `2 → 1`. -/
def compressRel (a b : Fin 3) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 2 ∧ b.val = 1)

/-- Target 2-cycle relation on `Fin 2`: `0 ↔ 1`. -/
def cyc2Rel (a b : Fin 2) : Prop := a ≠ b

/-- Theorem 6 (`ExactContrastBisim` Allows Non-Bijective Depth-0 Compression While
    Preserving ALL Positive Path Differentiations):
    `compressRel` (`Fin 3`) compresses distinct nodes `0 ≠ 2` onto `0 : Fin 2` under
    `ExactContrastBisim`, yet by Theorem 5 preserves every `(n + 1)`-step differentiation
    for all `n : Nat`. -/
theorem exactContrastBisim_allows_depth_zero_compression :
    let B : Fin 3 → Fin 2 → Prop := fun x y =>
      ((x.val = 0 ∨ x.val = 2) ∧ y.val = 0) ∨ (x.val = 1 ∧ y.val = 1)
    ExactContrastBisim compressRel cyc2Rel B ∧
    (B ⟨0, by decide⟩ ⟨0, by decide⟩ ∧ B ⟨2, by decide⟩ ⟨0, by decide⟩ ∧
      (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩) ∧
    (∀ (n : Nat) (x1 x1' y1 : Fin 3),
      DiffWitnessN compressRel (n + 1) x1 x1' y1 →
      ∃ x2 x2' y2 : Fin 2,
        B x1 x2 ∧ B x1' x2' ∧ B y1 y2 ∧ DiffWitnessN cyc2Rel (n + 1) x2 x2' y2) := by
  let B : Fin 3 → Fin 2 → Prop := fun x y =>
    ((x.val = 0 ∨ x.val = 2) ∧ y.val = 0) ∨ (x.val = 1 ∧ y.val = 1)
  have hE : ExactContrastBisim compressRel cyc2Rel B := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro x1 y1 x2 (⟨hxE, hx0⟩ | ⟨hx1, hx1'⟩) hR1
      · rcases hR1 with ⟨_, hy1⟩ | ⟨h1, _⟩ | ⟨_, hy1⟩
        · exact ⟨⟨1, by decide⟩, fun h => by
            have hv := congrArg Fin.val h; rw [hx0] at hv; exact absurd hv (by decide),
            Or.inr ⟨hy1, rfl⟩⟩
        · rcases hxE with h0 | h2
          · rw [h0] at h1; exact absurd h1 (by decide)
          · rw [h2] at h1; exact absurd h1 (by decide)
        · exact ⟨⟨1, by decide⟩, fun h => by
            have hv := congrArg Fin.val h; rw [hx0] at hv; exact absurd hv (by decide),
            Or.inr ⟨hy1, rfl⟩⟩
      · rcases hR1 with ⟨h0, _⟩ | ⟨_, hy0⟩ | ⟨h2, _⟩
        · rw [hx1] at h0; exact absurd h0 (by decide)
        · exact ⟨⟨0, by decide⟩, fun h => by
            have hv := congrArg Fin.val h; rw [hx1'] at hv; exact absurd hv (by decide),
            Or.inl ⟨Or.inl hy0, rfl⟩⟩
        · rw [hx1] at h2; exact absurd h2 (by decide)
    · rintro x2 y2 x1 (⟨hxE, hx0⟩ | ⟨hx1, hx1'⟩) hNe
      · cases y2 with | mk yv hyv =>
        match yv with
        | 0 => exact False.elim (hNe (Fin.ext hx0))
        | 1 =>
          rcases hxE with h0 | h2
          · exact ⟨⟨1, by decide⟩, Or.inl ⟨h0, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨⟨1, by decide⟩, Or.inr (Or.inr ⟨h2, rfl⟩), Or.inr ⟨rfl, rfl⟩⟩
      · cases y2 with | mk yv hyv =>
        match yv with
        | 0 => exact ⟨⟨0, by decide⟩, Or.inr (Or.inl ⟨hx1, rfl⟩), Or.inl ⟨Or.inl rfl, rfl⟩⟩
        | 1 => exact False.elim (hNe (Fin.ext hx1'))
    · intro x1
      cases x1 with | mk xv hxv =>
      match xv with
      | 0 => exact ⟨⟨0, by decide⟩, Or.inl ⟨Or.inl rfl, rfl⟩⟩
      | 1 => exact ⟨⟨1, by decide⟩, Or.inr ⟨rfl, rfl⟩⟩
      | 2 => exact ⟨⟨0, by decide⟩, Or.inl ⟨Or.inr rfl, rfl⟩⟩
    · rintro x1 x2 x2' (⟨hxE, h0⟩ | ⟨hx1, h1⟩) (⟨hxE', h0'⟩ | ⟨hx1', h1'⟩)
      · exact Fin.ext (h0.trans h0'.symm)
      · rcases hxE with h | h <;> (rw [hx1'] at h; exact absurd h (by decide))
      · rcases hxE' with h | h <;> (rw [hx1] at h; exact absurd h (by decide))
      · exact Fin.ext (h1.trans h1'.symm)
    · rintro x1 x1' y1 y2 hBy1 hR1 hNR1 y1' hBy1' hR1'
      rcases hBy1 with ⟨hyE, hy0⟩ | ⟨hy1, hy1'⟩
      · rcases hyE with hy_0 | hy_2
        · rcases hBy1' with ⟨hyE', _⟩ | ⟨_, h11⟩
          · rcases hyE' with hy'_0 | hy'_2
            · have heq : y1' = y1 := Fin.ext (hy'_0.trans hy_0.symm)
              rw [heq] at hR1'; exact hNR1 hR1'
            · rcases hR1' with ⟨_, h21⟩ | ⟨_, h20⟩ | ⟨_, h21⟩
              · rw [hy'_2] at h21; exact absurd h21 (by decide)
              · rw [hy'_2] at h20; exact absurd h20 (by decide)
              · rw [hy'_2] at h21; exact absurd h21 (by decide)
          · rw [hy0] at h11; exact absurd h11 (by decide)
        · rcases hR1 with ⟨_, h21⟩ | ⟨_, h20⟩ | ⟨_, h21⟩
          · rw [hy_2] at h21; exact absurd h21 (by decide)
          · rw [hy_2] at h20; exact absurd h20 (by decide)
          · rw [hy_2] at h21; exact absurd h21 (by decide)
      · rcases hBy1' with ⟨_, h01⟩ | ⟨hy1'', _⟩
        · rw [hy1'] at h01; exact absurd h01 (by decide)
        · have heq : y1' = y1 := Fin.ext (hy1''.trans hy1.symm)
          rw [heq] at hR1'; exact hNR1 hR1'
  exact ⟨hE,
         ⟨Or.inl ⟨Or.inl rfl, rfl⟩, Or.inl ⟨Or.inr rfl, rfl⟩,
          fun h => by cases congrArg Fin.val h⟩,
         exactContrastBisim_automatically_preserves_all_positive_path_differentiations hE⟩

end GRF.DynamicSplittingAndMultiStepInvariance
