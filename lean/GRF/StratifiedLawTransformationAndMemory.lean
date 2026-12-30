/-
  GRF/StratifiedLawTransformationAndMemory.lean

  Unified Participatory Core (Pass 10) — Law-Invariant Equivalence Under Changing
  Operative Laws, Provisional Memory Recovery Across Law Transitions, and Two-Level
  Stratified Cross-Scale Morphisms.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - John Myhill (1957) & Anil Nerode (1958), *Proc. AMS* 9, 541–544
      (behavioral congruence and lossless abstraction)
    - David Park (1981), *LNCS* 104, 167–183 & Robin Milner (1989), *Communication and Concurrency*
      (structure-preserving transition transfer)
    - GRF Phases W, C2, and Unified Participatory Core Passes 1–9

  Scope:
    Extends Pass 9's fixed-law results from changing *environments* to changing *operative
    laws* inside `StratifiedCore P M`:
      1. Defines law-invariant equivalence `StratCtxEq S BaseM` (three-role `FullCtxEq`
         across every meta-generated law `m ∈ Gen S.metaCore BaseM`), proving equivalence,
         antitonicity in `BaseM`, and refinement of every `EnvCtxEq` under every reachable law
         (Theorem 1).
      2. Proves law-invariant permanent forgetting holds across every reachable law and every
         environment **iff** `StratCtxEq S BaseM` (Theorem 2).
      3. Proves a meta-law split forbids any premature level-0 quotient (Theorem 3), and
         exhibits `lawSplitStrat` where `0` and `1` are globally `FullCtxEq` under `m0`,
         split by meta-constituted law `m2`, yet recovered losslessly by `LayeredMem` (Theorem 4).
      4. Defines composable two-level morphisms `StratCoreHom` preserving both meta-level law
         generation and level-0 generation (Theorem 5), plus `IsSIW_Strong` transfer under
         constituted laws (Theorem 6; `C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN).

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
import GRF.DynamicSplittingAndMultiStepInvariance
import GRF.ProvisionalMemoryAndTraceInvariance

namespace GRF.StratifiedLawTransformationAndMemory

open GRF.FormalHardening
open GRF.UnifiedParticipatoryCore
open GRF.UnifiedCoreTheory
open GRF.RecursiveConstitutionAndInvariance
open GRF.CrossScaleFitnessAndConservation
open GRF.TrackedInvarianceAndMinimalHistory
open GRF.ThreeRoleQuotientAndExactInvariance
open GRF.DynamicSplittingAndMultiStepInvariance
open GRF.ProvisionalMemoryAndTraceInvariance

/-! ### Section 1: Law-Invariant Equivalence & Splitting Under Law Transformation (Theorems 1–4) -/

/-- Three-role equivalence that persists across every law generated from `BaseM`. -/
def StratCtxEq {P M : Type} (S : StratifiedCore P M) (BaseM : M → Prop) (x y : P) : Prop :=
  ∀ m : M, Gen S.metaCore BaseM m → FullCtxEq (S.level0 m) x y

/-- Monotonicity of `Gen` under enlargement of its base generator set. -/
private theorem gen_mono_base {A : Type} {C : ParticipatoryCore A} {B1 B2 : A → Prop}
    (hSub : ∀ u, B1 u → B2 u) {x : A} (hx : Gen C B1 x) : Gen C B2 x := by
  induction hx with
  | base hb => exact Gen.base (hSub _ hb)
  | step _ _ hab iha ihb => exact Gen.step iha ihb hab

/-- Theorem 1 (`StratCtxEq` Equivalence, Antitonicity & Refinement, Arbitrary `{P M : Type}`):
    `StratCtxEq S BaseM` is an equivalence relation, is antitone as available meta-rules grow
    (`BaseM1 ⊆ BaseM2`), and refines `EnvCtxEq (S.level0 m) Env` for every reachable law `m`
    and every environment `Env`. -/
theorem stratCtxEq_equiv_antitone_and_refines_every_reachable_law {P M : Type}
    (S : StratifiedCore P M) :
    (∀ BaseM : M → Prop,
      (∀ x, StratCtxEq S BaseM x x) ∧
      (∀ x y, StratCtxEq S BaseM x y → StratCtxEq S BaseM y x) ∧
      (∀ x y z, StratCtxEq S BaseM x y → StratCtxEq S BaseM y z → StratCtxEq S BaseM x z)) ∧
    (∀ BaseM1 BaseM2 : M → Prop,
      (∀ u, BaseM1 u → BaseM2 u) →
      ∀ x y, StratCtxEq S BaseM2 x y → StratCtxEq S BaseM1 x y) ∧
    (∀ (BaseM : M → Prop) (m : M) (Env : P → Prop) (x y : P),
      Gen S.metaCore BaseM m → StratCtxEq S BaseM x y → EnvCtxEq (S.level0 m) Env x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro BaseM
    refine ⟨?_, ?_, ?_⟩
    · intro x m _; exact (fullCtxEq_equiv_and_three_role_congruence (S.level0 m)).1 x
    · intro x y hxy m hm
      exact (fullCtxEq_equiv_and_three_role_congruence (S.level0 m)).2.1 x y (hxy m hm)
    · intro x y z hxy hyz m hm
      exact (fullCtxEq_equiv_and_three_role_congruence (S.level0 m)).2.2.1 x y z
        (hxy m hm) (hyz m hm)
  · intro BaseM1 BaseM2 hSub x y hxy m hm
    exact hxy m (gen_mono_base hSub hm)
  · intro BaseM m Env x y hm hxy
    exact (safe_permanent_forgetting_iff_global_fullCtxEq (S.level0 m) x y).mpr (hxy m hm) Env

/-- Theorem 2 (Law-Invariant Permanent Forgetting Iff `StratCtxEq`, Arbitrary `{P M : Type}`):
    Two participants remain indistinguishable across *every* meta-generated operative law and
    *every* environment **if and only if** `StratCtxEq S BaseM x y`. -/
theorem law_invariant_forgetting_iff_stratCtxEq {P M : Type}
    (S : StratifiedCore P M) (BaseM : M → Prop) (x y : P) :
    (∀ (m : M) (Env : P → Prop), Gen S.metaCore BaseM m → EnvCtxEq (S.level0 m) Env x y) ↔
      StratCtxEq S BaseM x y := by
  constructor
  · intro hAll m hm
    exact (safe_permanent_forgetting_iff_global_fullCtxEq (S.level0 m) x y).mp
      (fun Env => hAll m Env hm)
  · intro hStrat m Env hm
    exact (safe_permanent_forgetting_iff_global_fullCtxEq (S.level0 m) x y).mpr
      (hStrat m hm) Env

/-- Theorem 3 (Meta-Law Split Forbids Premature Level-0 Quotient, Arbitrary `{P M Q : Type}`):
    If `q : P → Q` merges `x` and `y` (`q x = q y`) while some meta-generated law `m1`
    distinguishes them (`¬ FullCtxEq (S.level0 m1) x y`), then `¬ StratCtxEq S BaseM x y`
    and no relation `F` on `Q` can exactly reconstruct `S.level0 m1`. -/
theorem meta_law_split_forbids_premature_law0_quotient {P M Q : Type}
    (S : StratifiedCore P M) (BaseM : M → Prop) (q : P → Q)
    (m1 : M) (x y : P)
    (hm1 : Gen S.metaCore BaseM m1)
    (hMerged : q x = q y)
    (hSplit : ¬ FullCtxEq (S.level0 m1) x y) :
    ¬ StratCtxEq S BaseM x y ∧
    ¬ ∃ F : Q → Q → Q → Prop, ∀ a b c : P, (S.level0 m1).comp a b c ↔ F (q a) (q b) (q c) := by
  refine ⟨fun hS => hSplit (hS m1 hm1), ?_⟩
  rintro ⟨F, hF⟩
  exact hSplit (minimal_exact_three_role_quotient_is_fullCtxEq (S.level0 m1) q F hF x y hMerged)

/-- Stratified witness where `0` and `1` are globally `FullCtxEq` under base law `m0`,
    yet meta-level composition `0 + 1 ⇝ 2` constitutes law `m2` that separates `0` from `1`. -/
def lawSplitStrat : StratifiedCore (Fin 3) (Fin 3) where
  metaCore := ⟨fun a b c => a.val = 0 ∧ b.val = 1 ∧ c.val = 2⟩
  level0 m :=
    if m.val = 2 then ⟨fun a b c => a.val = 0 ∧ b.val = 2 ∧ c.val = 2⟩
    else ⟨fun _ _ _ => False⟩

/-- Theorem 4 (Globally `FullCtxEq` Under `m0`, Split by Constituted Law `m2`, Recovered by
    `LayeredMem`):
    Demonstrates the exact difference between fixed-law forgetting (`FullCtxEq`) and
    law-invariant forgetting (`StratCtxEq`): `0` and `1` are globally indistinguishable across
    ALL environments under `m0`, split once meta-law `m2` is constituted, cannot be separated
    from the compressed summary `q0`, yet are recovered *exactly* via `LayeredMem`. -/
theorem global_fullCtxEq_under_m0_split_by_constituted_law_m2_yet_recovered_by_layered_mem :
    let BaseM : Fin 3 → Prop := fun m => m.val < 2
    let m0 : Fin 3 := ⟨0, by decide⟩
    let m2 : Fin 3 := ⟨2, by decide⟩
    let x0 : Fin 3 := ⟨0, by decide⟩
    let x1 : Fin 3 := ⟨1, by decide⟩
    let q0 : Fin 3 → Bool := fun x => x.val == 2
    let enc : Fin 3 → LayeredMem Bool (Fin 3) := fun x => ⟨q0 x, x⟩
    FullCtxEq (lawSplitStrat.level0 m0) x0 x1 ∧
    IsDerivative lawSplitStrat.metaCore BaseM m2 ∧
    ¬ FullCtxEq (lawSplitStrat.level0 m2) x0 x1 ∧
    ¬ StratCtxEq lawSplitStrat BaseM x0 x1 ∧
    (q0 x0 = q0 x1 ∧
     ¬ ∃ F : Bool → Bool → Bool → Prop,
       ∀ a b c : Fin 3, (lawSplitStrat.level0 m2).comp a b c ↔ F (q0 a) (q0 b) (q0 c)) ∧
    (∀ a b c : Fin 3,
      (lawSplitStrat.level0 m2).comp a b c ↔
        (lawSplitStrat.level0 m2).comp (enc a).prov (enc b).prov (enc c).prov) := by
  have hG2 : Gen lawSplitStrat.metaCore (fun m => m.val < 2) ⟨2, by decide⟩ :=
    Gen.step (Gen.base (x := ⟨0, by decide⟩) (Nat.zero_lt_succ 1))
             (Gen.base (x := ⟨1, by decide⟩) (Nat.lt_succ_self 1))
             ⟨rfl, rfl, rfl⟩
  have hFull0 : FullCtxEq (lawSplitStrat.level0 ⟨0, by decide⟩)
      ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  have hNotFull2 : ¬ FullCtxEq (lawSplitStrat.level0 ⟨2, by decide⟩)
      ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    intro hF
    have h122 : (lawSplitStrat.level0 ⟨2, by decide⟩).comp
        ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ :=
      (hF ⟨2, by decide⟩ ⟨2, by decide⟩).1.mp ⟨rfl, rfl, rfl⟩
    exact absurd h122.1 (by decide)
  have hNoQuot := meta_law_split_forbids_premature_law0_quotient
    lawSplitStrat (fun m => m.val < 2) (fun x => x.val == 2)
    ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ hG2 rfl hNotFull2
  exact ⟨hFull0, ⟨Nat.lt_irrefl 2, hG2⟩, hNotFull2, hNoQuot.1,
         ⟨rfl, hNoQuot.2⟩, fun _ _ _ => Iff.rfl⟩

/-! ### Section 2: Stratified Two-Level Morphisms Under Changing Laws (Theorems 5–6) -/

/-- Structure-preserving morphism between two stratified cores (meta-level + every level-0 law). -/
structure StratCoreHom {P1 P2 M1 M2 : Type}
    (S1 : StratifiedCore P1 M1) (S2 : StratifiedCore P2 M2) where
  metaHom    : CoreHom S1.metaCore S2.metaCore
  fnP        : P1 → P2
  presLevel0 : ∀ (m : M1) (a b c : P1),
    (S1.level0 m).comp a b c → (S2.level0 (metaHom.fn m)).comp (fnP a) (fnP b) (fnP c)

/-- Composition of two stratified core morphisms. -/
def stratHomComp {P1 P2 P3 M1 M2 M3 : Type}
    {S1 : StratifiedCore P1 M1} {S2 : StratifiedCore P2 M2} {S3 : StratifiedCore P3 M3}
    (h12 : StratCoreHom S1 S2) (h23 : StratCoreHom S2 S3) : StratCoreHom S1 S3 where
  metaHom := compCoreHom h12.metaHom h23.metaHom
  fnP := h23.fnP ∘ h12.fnP
  presLevel0 m a b c h := h23.presLevel0 (h12.metaHom.fn m) _ _ _ (h12.presLevel0 m a b c h)

/-- Helper: every `CoreHom` preserves `Gen` (pure zero-axiom induction). -/
private theorem coreHom_pres_gen {A B : Type} {C1 : ParticipatoryCore A} {C2 : ParticipatoryCore B}
    (h : CoreHom C1 C2) (Base : A → Prop) {x : A} (hx : Gen C1 Base x) :
    Gen C2 (img Base h.fn) (h.fn x) := by
  induction hx with
  | base hb => exact Gen.base ⟨_, hb, rfl⟩
  | step _ _ hab iha ihb => exact Gen.step iha ihb (h.pres _ _ _ hab)

/-- Theorem 5 (`StratCoreHom` Composes & Transfers Both Meta-Law and Level-0 Generation,
    Arbitrary `{P1 P2 P3 M1 M2 M3 : Type}`, `0` axioms): -/
theorem stratCoreHom_composes_and_transfers_two_level_generation :
    (∀ {P1 P2 P3 M1 M2 M3 : Type}
       {S1 : StratifiedCore P1 M1} {S2 : StratifiedCore P2 M2} {S3 : StratifiedCore P3 M3},
      StratCoreHom S1 S2 → StratCoreHom S2 S3 → Nonempty (StratCoreHom S1 S3)) ∧
    (∀ {P1 P2 M1 M2 : Type}
       {S1 : StratifiedCore P1 M1} {S2 : StratifiedCore P2 M2}
       (h : StratCoreHom S1 S2) (BaseM : M1 → Prop) (m : M1),
      Gen S1.metaCore BaseM m → Gen S2.metaCore (img BaseM h.metaHom.fn) (h.metaHom.fn m)) ∧
    (∀ {P1 P2 M1 M2 : Type}
       {S1 : StratifiedCore P1 M1} {S2 : StratifiedCore P2 M2}
       (h : StratCoreHom S1 S2) (m : M1) (BaseP : P1 → Prop) (x : P1),
      Gen (S1.level0 m) BaseP x →
      Gen (S2.level0 (h.metaHom.fn m)) (img BaseP h.fnP) (h.fnP x)) :=
  ⟨fun h12 h23 => ⟨stratHomComp h12 h23⟩,
   fun h BaseM _ hm => coreHom_pres_gen h.metaHom BaseM hm,
   fun h m BaseP _ hx => coreHom_pres_gen ⟨h.fnP, h.presLevel0 m⟩ BaseP hx⟩

/-- Theorem 6 (`StratCoreHom` Transfers `IsSIW_Strong` Under Constituted Laws,
    Arbitrary `{P1 P2 M1 M2 : Type}`, `0` axioms): -/
theorem stratCoreHom_transfers_siw_strong_under_constituted_laws {P1 P2 M1 M2 : Type}
    {S1 : StratifiedCore P1 M1} {S2 : StratifiedCore P2 M2}
    (h : StratCoreHom S1 S2) (BaseM : M1 → Prop) (m : M1) (EnvP : P1 → Prop)
    (hm : Gen S1.metaCore BaseM m)
    (hRefl : ∀ x y : P1,
      Step (S1.level0 m) EnvP x y ↔
        Step (S2.level0 (h.metaHom.fn m)) (img EnvP h.fnP) (h.fnP x) (h.fnP y))
    (hNonCol : ∀ x y : P1, Step (S1.level0 m) EnvP x y → x ≠ y → h.fnP x ≠ h.fnP y) :
    Gen S2.metaCore (img BaseM h.metaHom.fn) (h.metaHom.fn m) ∧
    (IsSIW_Strong (Step (S1.level0 m) EnvP) →
     IsSIW_Strong (Step (S2.level0 (h.metaHom.fn m)) (img EnvP h.fnP))) := by
  refine ⟨coreHom_pres_gen h.metaHom BaseM hm, ?_⟩
  rintro ⟨Core1, hCont, ⟨x1, x2, y, hx1, hx2, hR1, hNR1⟩, ⟨xa, xb, hxa, hxb, hNe, hRab⟩⟩
  refine ⟨img Core1 h.fnP, ?_, ?_, ?_⟩
  · rintro _ ⟨u, huC, rfl⟩
    obtain ⟨v, hRuv, hvC⟩ := hCont u huC
    exact ⟨h.fnP v, (hRefl u v).mp hRuv, v, hvC, rfl⟩
  · exact ⟨h.fnP x1, h.fnP x2, h.fnP y, ⟨x1, hx1, rfl⟩, ⟨x2, hx2, rfl⟩,
      (hRefl x1 y).mp hR1, fun hR2 => hNR1 ((hRefl x2 y).mpr hR2)⟩
  · exact ⟨h.fnP xa, h.fnP xb, ⟨xa, hxa, rfl⟩, ⟨xb, hxb, rfl⟩,
      hNonCol xa xb hRab hNe, (hRefl xa xb).mp hRab⟩

end GRF.StratifiedLawTransformationAndMemory
