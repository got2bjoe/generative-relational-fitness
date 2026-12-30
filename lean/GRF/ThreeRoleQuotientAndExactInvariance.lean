/-
  GRF/ThreeRoleQuotientAndExactInvariance.lean

  Unified Participatory Core (Pass 7) — Three-Role Behavioral Congruence (`FullCtxEq`),
  Exact Quotient Reconstruction Without Outcome Slack, Global All-Differentiation
  Invariance Under Composition, and Exact `Step` Reflection.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - John Myhill (1957) & Anil Nerode (1958), *Proc. AMS* 9, 541–544
      (minimal behavioral congruence quotient)
    - David Park (1981), *LNCS* 104, 167–183 & Robin Milner (1989), *Communication and Concurrency*
      (relational bisimulation and invariant preservation)
    - GRF Phases W, C2, and Unified Participatory Core Passes 1–6

  Scope:
    1. Extends Pass 6's two-role input congruence `CtxEq` to full three-role congruence
       `FullCtxEq` (left input, right input, AND outcome slot): proves equivalence,
       three-slot congruence, and Myhill–Nerode optimality (Theorems 1–2).
    2. Constructs the choice-free minimal quotient `FullQuot C = Quot (FullCtxEq C)` with
       *exact* reconstruction `fullQuotComp (mk a) (mk b) (mk c) ↔ C.comp a b c` (Theorem 3),
       and proves the two-role quotient can hallucinate a non-existent outcome while the
       three-role quotient stays exact (Theorem 4).
    3. Defines `ExactContrastBisim` preserving *every* consequential differentiation
       simultaneously, closed under arbitrary relational composition (Theorem 5).
    4. Proves `fullQuotHom C` preserves and reflects `Step` exactly and preserves
       `IsSIW_Strong` under non-collapse (Theorem 6; `C2_NON_EXTENSIONAL_COMPOSITION`
       remains OPEN).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.UnifiedParticipatoryCore
import GRF.UnifiedCoreTheory
import GRF.RecursiveConstitutionAndInvariance
import GRF.CrossScaleFitnessAndConservation
import GRF.TrackedInvarianceAndMinimalHistory

namespace GRF.ThreeRoleQuotientAndExactInvariance

open GRF.FormalHardening
open GRF.UnifiedParticipatoryCore
open GRF.UnifiedCoreTheory
open GRF.RecursiveConstitutionAndInvariance
open GRF.CrossScaleFitnessAndConservation
open GRF.TrackedInvarianceAndMinimalHistory

/-! ### Section 1: Three-Role Behavioral Congruence & Exact Quotient (Theorems 1–4) -/

/-- Full three-role contextual equivalence covering left input, right input, and outcome. -/
def FullCtxEq {P : Type} (C : ParticipatoryCore P) (x y : P) : Prop :=
  ∀ a b : P,
    (C.comp x a b ↔ C.comp y a b) ∧
    (C.comp a x b ↔ C.comp a y b) ∧
    (C.comp a b x ↔ C.comp a b y)

/-- Theorem 1 (`FullCtxEq` Is an Equivalence, Refines `CtxEq`, and Is a 3-Role Congruence,
    Arbitrary `{P : Type}`): -/
theorem fullCtxEq_equiv_and_three_role_congruence {P : Type} (C : ParticipatoryCore P) :
    (∀ x, FullCtxEq C x x) ∧
    (∀ x y, FullCtxEq C x y → FullCtxEq C y x) ∧
    (∀ x y z, FullCtxEq C x y → FullCtxEq C y z → FullCtxEq C x z) ∧
    (∀ x y, FullCtxEq C x y → CtxEq C x y) ∧
    (∀ a a' b b' c c',
      FullCtxEq C a a' → FullCtxEq C b b' → FullCtxEq C c c' →
      (C.comp a b c ↔ C.comp a' b' c')) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x _ _; exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · intro x y hxy a b
    exact ⟨(hxy a b).1.symm, (hxy a b).2.1.symm, (hxy a b).2.2.symm⟩
  · intro x y z hxy hyz a b
    exact ⟨(hxy a b).1.trans (hyz a b).1,
           (hxy a b).2.1.trans (hyz a b).2.1,
           (hxy a b).2.2.trans (hyz a b).2.2⟩
  · intro x y hxy e z
    exact ⟨(hxy e z).1, (hxy e z).2.1⟩
  · intro a a' b b' c c' ha hb hc
    exact (ha b c).1.trans ((hb a' c).2.1.trans (hc a' b').2.2)

/-- Theorem 2 (Myhill–Nerode Optimality for Exact Three-Role Forgetting, Arbitrary `{P Q : Type}`):
    Any summary map `q : P → Q` that exactly reconstructs `C.comp` across all three roles
    must refine `FullCtxEq C` — so `FullCtxEq C` is the coarsest exact three-role quotient. -/
theorem minimal_exact_three_role_quotient_is_fullCtxEq {P Q : Type}
    (C : ParticipatoryCore P) (q : P → Q) (F : Q → Q → Q → Prop)
    (hExact : ∀ a b c : P, C.comp a b c ↔ F (q a) (q b) (q c))
    (x y : P) (hq : q x = q y) :
    FullCtxEq C x y := by
  intro a b
  refine ⟨?_, ?_, ?_⟩
  · refine (hExact x a b).trans ?_; rw [hq]; exact (hExact y a b).symm
  · refine (hExact a x b).trans ?_; rw [hq]; exact (hExact a y b).symm
  · refine (hExact a b x).trans ?_; rw [hq]; exact (hExact a b y).symm

/-- Minimal exact three-role behavioral quotient `FullQuot C = Quot (FullCtxEq C)`. -/
def FullQuot {P : Type} (C : ParticipatoryCore P) : Type :=
  Quot (FullCtxEq C)

/-- Exact lifted ternary composition on `FullQuot C` (3-nested `Quot.lift`, zero choice). -/
def fullQuotComp {P : Type} (C : ParticipatoryCore P) :
    FullQuot C → FullQuot C → FullQuot C → Prop :=
  Quot.lift (fun a =>
    Quot.lift (fun b =>
      Quot.lift (fun c => C.comp a b c)
        (by
          intro c1 c2 hc
          exact propext (hc a b).2.2))
      (by
        intro b1 b2 hb
        funext q3
        refine Quot.inductionOn q3 fun c => ?_
        exact propext (hb a c).2.1))
    (by
      intro a1 a2 ha
      funext q2
      refine Quot.inductionOn q2 fun b => ?_
      funext q3
      refine Quot.inductionOn q3 fun c => ?_
      exact propext (ha b c).1)

/-- Theorem 3 (Exact Three-Role Quotient Reconstruction Without `Classical.choice`,
    Arbitrary `{P : Type}`):
    `fullQuotComp` reconstructs every individual outcome relation *exactly* with zero
    existential slack (`['propext', 'Quot.sound']`). -/
theorem fullQuot_exact_reconstruction_without_choice {P : Type} (C : ParticipatoryCore P) :
    ∀ a b c : P,
      fullQuotComp C (Quot.mk (FullCtxEq C) a) (Quot.mk (FullCtxEq C) b) (Quot.mk (FullCtxEq C) c) ↔
        C.comp a b c :=
  fun _ _ _ => Iff.rfl

/-- Minimal core on `Fin 3` separating 2-role `CtxEq` from 3-role `FullCtxEq`:
    `0 + 0 ⇝ 1` only; elements `1` and `2` are both completely inert as inputs. -/
def roleSplitCore : ParticipatoryCore (Fin 3) where
  comp a b c := a.val = 0 ∧ b.val = 0 ∧ c.val = 1

/-- Theorem 4 (Two-Role `CtxEq` Hallucinates an Outcome Where Three-Role `FullCtxEq` Is Exact):
    On `roleSplitCore`:
    - `1` and `2` are `CtxEq`-equivalent (inert inputs),
    - `0 + 0 ⇝ 2` is FALSE in `roleSplitCore`,
    - yet the 2-role quotient relation accepts `2` via `Quot.mk (CtxEq _) 1 = Quot.mk (CtxEq _) 2`,
    - whereas `¬ FullCtxEq roleSplitCore 1 2` and `fullQuotComp` rejects `2` exactly. -/
theorem two_role_ctxEq_hallucinates_outcome_where_three_role_fullCtxEq_is_exact :
    let q2 := Quot.mk (CtxEq roleSplitCore)
    let q3 := Quot.mk (FullCtxEq roleSplitCore)
    CtxEq roleSplitCore ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
    ¬ roleSplitCore.comp ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
    (∃ c' : Fin 3, q2 c' = q2 ⟨2, by decide⟩ ∧
      roleSplitCore.comp ⟨0, by decide⟩ ⟨0, by decide⟩ c') ∧
    ¬ FullCtxEq roleSplitCore ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
    ¬ fullQuotComp roleSplitCore
        (q3 ⟨0, by decide⟩) (q3 ⟨0, by decide⟩) (q3 ⟨2, by decide⟩) := by
  have hCtx12 : CtxEq roleSplitCore ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    intro _ _
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨h10, _⟩; exact absurd h10 (by decide)
    · rintro ⟨h20, _⟩; exact absurd h20 (by decide)
    · rintro ⟨_, h10, _⟩; exact absurd h10 (by decide)
    · rintro ⟨_, h20, _⟩; exact absurd h20 (by decide)
  have hNot002 : ¬ roleSplitCore.comp ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    rintro ⟨_, _, h21⟩; exact absurd h21 (by decide)
  have hNotFull12 : ¬ FullCtxEq roleSplitCore ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    intro hF
    exact hNot002 ((hF ⟨0, by decide⟩ ⟨0, by decide⟩).2.2.mp ⟨rfl, rfl, rfl⟩)
  refine ⟨hCtx12, hNot002, ?_, hNotFull12, ?_⟩
  · exact ⟨⟨1, by decide⟩, Quot.sound hCtx12, rfl, rfl, rfl⟩
  · intro hQ
    exact hNot002 ((fullQuot_exact_reconstruction_without_choice roleSplitCore
      ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩).mp hQ)

/-! ### Section 2: Global All-Differentiation Invariance Under Composition (Theorem 5) -/

/-- Functional, left-total bisimulation that simultaneously separates *every*
    consequential differentiation triple `(x1, x1', y1)`. -/
structure ExactContrastBisim {P1 P2 : Type}
    (R1 : P1 → P1 → Prop) (R2 : P2 → P2 → Prop) (B : P1 → P2 → Prop) where
  bisim     : StepBisim R1 R2 B
  leftTotal : ∀ x1, ∃ x2, B x1 x2
  func      : ∀ x1 x2 x2', B x1 x2 → B x1 x2' → x2 = x2'
  sep       : ∀ x1 x1' y1 y2, B y1 y2 → R1 x1 y1 → ¬ R1 x1' y1 → ∀ y1', B y1' y2 → ¬ R1 x1' y1'

/-- Theorem 5 (`ExactContrastBisim` Composes, Preserves ALL Differentiations, and Transfers
    `IsSIW_Strong`, Arbitrary `{P1 P2 P3 : Type}`): -/
theorem exactContrastBisim_composes_and_preserves_all_differentiations :
    (∀ {P1 P2 P3 : Type} {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop} {R3 : P3 → P3 → Prop}
       {B12 : P1 → P2 → Prop} {B23 : P2 → P3 → Prop},
      ExactContrastBisim R1 R2 B12 →
      ExactContrastBisim R2 R3 B23 →
      ExactContrastBisim R1 R3 (relComp B12 B23)) ∧
    (∀ {P1 P2 : Type} {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop} {B : P1 → P2 → Prop},
      ExactContrastBisim R1 R2 B →
      ∀ x1 x1' y1, DiffWitness R1 x1 x1' y1 →
        ∃ x2 x2' y2, B x1 x2 ∧ B x1' x2' ∧ B y1 y2 ∧ DiffWitness R2 x2 x2' y2) ∧
    (∀ {P1 P2 : Type} {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop} {B : P1 → P2 → Prop},
      ExactContrastBisim R1 R2 B →
      (∀ x1 y1 x2, R1 x1 y1 → x1 ≠ y1 → B x1 x2 → ¬ B y1 x2) →
      IsSIW_Strong R1 →
      IsSIW_Strong R2) := by
  have hPres : ∀ {P1 P2 : Type} {R1 : P1 → P1 → Prop} {R2 : P2 → P2 → Prop} {B : P1 → P2 → Prop},
      ExactContrastBisim R1 R2 B →
      ∀ x1 x1' y1, DiffWitness R1 x1 x1' y1 →
        ∃ x2 x2' y2, B x1 x2 ∧ B x1' x2' ∧ B y1 y2 ∧ DiffWitness R2 x2 x2' y2 := by
    intro _ _ _ _ _ hE x1 x1' y1 ⟨hR1, hNR1⟩
    obtain ⟨x2, hBx1⟩ := hE.leftTotal x1
    obtain ⟨x2', hBx1'⟩ := hE.leftTotal x1'
    obtain ⟨y2, hR2, hBy1⟩ := hE.bisim.fwd x1 y1 x2 hBx1 hR1
    refine ⟨x2, x2', y2, hBx1, hBx1', hBy1, hR2, ?_⟩
    intro hR2'
    obtain ⟨y1', hR1', hBy1'⟩ := hE.bisim.bwd x2' y2 x1' hBx1' hR2'
    exact hE.sep x1 x1' y1 y2 hBy1 hR1 hNR1 y1' hBy1' hR1'
  refine ⟨?_, hPres, ?_⟩
  · intro _ _ _ _ R2 _ _ _ h12 h23
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro x1 y1 x3 ⟨x2, hx12, hx23⟩ h1
      obtain ⟨y2, hy2, hy12⟩ := h12.bisim.fwd x1 y1 x2 hx12 h1
      obtain ⟨y3, hy3, hy23⟩ := h23.bisim.fwd x2 y2 x3 hx23 hy2
      exact ⟨y3, hy3, y2, hy12, hy23⟩
    · rintro x3 y3 x1 ⟨x2, hx12, hx23⟩ h3
      obtain ⟨y2, hy2, hy23⟩ := h23.bisim.bwd x3 y3 x2 hx23 h3
      obtain ⟨y1, hy1, hy12⟩ := h12.bisim.bwd x2 y2 x1 hx12 hy2
      exact ⟨y1, hy1, y2, hy12, hy23⟩
    · intro x1
      obtain ⟨x2, h1⟩ := h12.leftTotal x1
      obtain ⟨x3, h2⟩ := h23.leftTotal x2
      exact ⟨x3, x2, h1, h2⟩
    · rintro x1 x3 x3' ⟨x2, hx12, hx23⟩ ⟨x2', hx12', hx23'⟩
      have heq2 : x2 = x2' := h12.func x1 x2 x2' hx12 hx12'
      subst heq2
      exact h23.func x2 x3 x3' hx23 hx23'
    · rintro x1 x1' y1 y3 ⟨y2, hy12, hy23⟩ hR1 hNR1 y1' ⟨y2', hy12', hy23'⟩ hR1'
      obtain ⟨x2, hBx1⟩ := h12.leftTotal x1
      obtain ⟨x2', hBx1'⟩ := h12.leftTotal x1'
      obtain ⟨y2f, hR2, hBy2f⟩ := h12.bisim.fwd x1 y1 x2 hBx1 hR1
      have heqF : y2f = y2 := h12.func y1 y2f y2 hBy2f hy12
      rw [heqF] at hR2
      have hNR2 : ¬ R2 x2' y2 := by
        intro hR2'
        obtain ⟨y1b, hR1b, hBy1b⟩ := h12.bisim.bwd x2' y2 x1' hBx1' hR2'
        exact h12.sep x1 x1' y1 y2 hy12 hR1 hNR1 y1b hBy1b hR1b
      obtain ⟨y2f', hR2', hBy2f'⟩ := h12.bisim.fwd x1' y1' x2' hBx1' hR1'
      have heqF' : y2f' = y2' := h12.func y1' y2f' y2' hBy2f' hy12'
      rw [heqF'] at hR2'
      exact h23.sep x2 x2' y2 y3 hy23 hR2 hNR2 y2' hy23' hR2'
  · intro _ _ _ _ _ hE hNonCol ⟨Core1, hViab, ⟨x1, x1', y1, hx1, hx1', hR1, hNR1⟩,
      ⟨xa, xb, hxa, hxb, hNe, hRab⟩⟩
    obtain ⟨y2, hBy2⟩ := hE.leftTotal y1
    have hContrast : HasFiberContrast _ _ Core1 :=
      ⟨x1, x1', y1, y2, hx1, hx1', hBy2,
       fun y2' hBy2' => hE.func y1 y2' y2 hBy2' hBy2,
       hR1,
       hE.sep x1 x1' y1 y2 hBy2 hR1 hNR1⟩
    exact fitBisim_universally_preserves_siw_strong _ _ _ Core1
      hE.bisim hViab (fun x _ => hE.leftTotal x) hContrast
      ⟨xa, xb, hxa, hxb, hRab, fun x2 => hNonCol xa xb x2 hRab hNe⟩

/-! ### Section 3: Exact Quotient Core Morphism & `Step` Reflection (Theorem 6) -/

/-- The quotient `ParticipatoryCore` induced by `FullCtxEq C`. -/
def fullQuotCore {P : Type} (C : ParticipatoryCore P) : ParticipatoryCore (FullQuot C) where
  comp := fullQuotComp C

/-- Canonical structure-preserving projection `C → fullQuotCore C`. -/
def fullQuotHom {P : Type} (C : ParticipatoryCore P) : CoreHom C (fullQuotCore C) where
  fn := Quot.mk (FullCtxEq C)
  pres _ _ _ h := h

/-- Theorem 6 (Exact `Step` Reflection and `IsSIW_Strong` Preservation on `FullQuot C`,
    Arbitrary `{P : Type}`):
    `fullQuotHom C` reflects `comp` AND `Step` *exactly* with zero extra assumptions,
    and preserves `IsSIW_Strong` whenever active transitions are not `FullCtxEq`-collapsed. -/
theorem fullQuot_exact_step_reflection_and_siw_preservation {P : Type}
    (C : ParticipatoryCore P) (Env : P → Prop) :
    (∀ a b c : P,
      (fullQuotCore C).comp ((fullQuotHom C).fn a) ((fullQuotHom C).fn b) ((fullQuotHom C).fn c) ↔
        C.comp a b c) ∧
    (∀ x y : P,
      Step C Env x y ↔
        Step (fullQuotCore C) (img Env (fullQuotHom C).fn)
          ((fullQuotHom C).fn x) ((fullQuotHom C).fn y)) ∧
    ((∀ x y : P, Step C Env x y → x ≠ y →
        (fullQuotHom C).fn x ≠ (fullQuotHom C).fn y) →
     IsSIW_Strong (Step C Env) →
     IsSIW_Strong (Step (fullQuotCore C) (img Env (fullQuotHom C).fn))) := by
  have hStep : ∀ x y : P,
      Step C Env x y ↔
        Step (fullQuotCore C) (img Env (fullQuotHom C).fn)
          ((fullQuotHom C).fn x) ((fullQuotHom C).fn y) := by
    intro x y
    constructor
    · rintro ⟨e, he, hcomp⟩
      exact ⟨(fullQuotHom C).fn e, ⟨e, he, rfl⟩, hcomp⟩
    · rintro ⟨e2, ⟨e1, he1, heEq⟩, hcomp⟩
      subst heEq
      exact ⟨e1, he1, hcomp⟩
  refine ⟨fun _ _ _ => Iff.rfl, hStep, ?_⟩
  intro hNonCol hSIW
  exact (coreHom_transfers_generation_and_siw_across_non_isomorphic_substrates
    (fullQuotHom C) Env Env).2.1 hStep hNonCol hSIW

end GRF.ThreeRoleQuotientAndExactInvariance
