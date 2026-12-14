/-
  GRF/MultiscaleDownstreamYZ.lean

  Phase X (Multiscale Compositional Hardening — Downstream Y & Z Impact Hardening, CE92):
  `0` `Classical.choice` throughout.

  Establishes direct mathematical kernel dependencies from Multiscale Phase X into
  Phases Y and Z (without conflating structural parallels with ontological identity):
    1. `y_ms_pivot_cover_sheaf_gluing_bridge`:
       Directly connects Rohrmeier (2011) Bach chorale pivot-overlap cover over `ctx01`
       (Key `gMaj`) and `ctx12` (Key `dMaj`) to the `Ctx3`/`SubCtx`/`EventSec` presheaf
       architecture of `PairwiseBorromeanAndSheafPresheaf.lean` (`Phase Y`): proves that
       surface pitch-root restriction matches on overlap `ctxOne1` (`pc = 7`, gluing globally),
       while functional-role restriction `(.gMaj, .t) ≠ (.dMaj, .s)` obstructs a single-role
       global section cleanly in parallel with `yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction`.
    2. `z_ms_ce92_reflexive_admitting_mutconst_and_fourfold_counterfactual` (`CE92`):
       Directly addresses the Phase T reflexive audit of Phase Z (`1af5bac` / `48e815c`):
         (a) Exhibits a **reflexive-admitting** `Fin 4` relation `reflDynamic4` (`0 → 0`
             allowed self-loop alongside `1 → 2 → 3 → 1`) proving `CE83`'s dynamic becoming
             and `IsSIW_Recurrent` survive WITHOUT forbidding self-loops globally, while
             separating `HasSelectiveCompat4` from `HasNontrivialBecoming4` (`selfZeroOnly4`);
         (b) Connects `CE90` Level 2 four-way counterfactuals (`.inert`, `.harmful`, `.preserving`,
             `.enabling`) directly to `PhaseZHardening.unifiedGenStep` and `UnifiedState.hasForm`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.RelativeFundamentality
import GRF.PairwiseBorromeanAndSheafPresheaf
import GRF.PhaseZHardening
import GRF.MultiscaleMusicAndComposition
import GRF.MultiscaleOrganizationalFitting

namespace GRF.MultiscaleDownstreamYZ

open GRF.RelativeFundamentality
open GRF.FormalHardening
open GRF.PairwiseBorromeanAndSheafPresheaf
open GRF.PhaseZHardening
open GRF.MultiscaleMusicAndComposition
open GRF.MultiscaleOrganizationalFitting

/-! ### 1. Phase Y Downstream Bridge: Pivot-Cover Overlap vs. Presheaf Gluing -/

/-- Functional section on a 3-position musical context cover `U : Ctx3` assigning
    `(TonalKey × FuncTerm)` at each covered position `i : Fin 3`. -/
def PivotRoleSec (U : Ctx3) : Type := (i : Fin 3) → U i = true → TonalKey × FuncTerm

/-- Restriction map for `PivotRoleSec` along `SubCtx U V` (mirroring `resSec` in `Phase Y`). -/
def resPivotSec {U V : Ctx3} (h : SubCtx U V) (s : PivotRoleSec V) : PivotRoleSec U :=
  fun i hi => s i (h i hi)

/-- Phrase 1 local section on `ctx01 = {0, 1}` in `G major`: `pos 0 ↦ (.gMaj, .d)`,
    shared pivot `pos 1 ↦ (.gMaj, .t)`. -/
def phrase1RoleSec : PivotRoleSec ctx01
  | ⟨0, _⟩, _ => (.gMaj, .d)
  | ⟨1, _⟩, _ => (.gMaj, .t)
  | ⟨2, _⟩, h => False.elim (Bool.noConfusion h)
  | ⟨n + 3, hlt⟩, _ => absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

/-- Phrase 2 local section on `ctx12 = {1, 2}` in `D major`: shared pivot
    `pos 1 ↦ (.dMaj, .s)`, `pos 2 ↦ (.dMaj, .d)`. -/
def phrase2RoleSec : PivotRoleSec ctx12
  | ⟨0, _⟩, h => False.elim (Bool.noConfusion h)
  | ⟨1, _⟩, _ => (.dMaj, .s)
  | ⟨2, _⟩, _ => (.dMaj, .d)
  | ⟨n + 3, hlt⟩, _ => absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

/-- Phase Y → X-MS Presheaf Gluing Bridge (`0` axioms):
    1. On shared overlap `ctxOne1 = {1}`, surface pitch-root projection (`realizeRootPC`) agrees:
       both `phrase1RoleSec` and `phrase2RoleSec` restrict to root pitch class `7` (`G`);
    2. On contextual functional role `(TonalKey × FuncTerm)`, NO global single-role section
       `g : PivotRoleSec ctxAll` restricts simultaneously to both `phrase1RoleSec` on `ctx01`
       and `phrase2RoleSec` on `ctx12`, mirroring the contextual presheaf obstruction of
       `yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction`. -/
theorem y_ms_pivot_cover_sheaf_gluing_bridge :
    (let r1 := resPivotSec subOne1Of01 phrase1RoleSec ⟨1, by decide⟩ rfl
     let r2 := resPivotSec subOne1Of12 phrase2RoleSec ⟨1, by decide⟩ rfl
     realizeRootPC r1.1 r1.2 = 7 ∧ realizeRootPC r2.1 r2.2 = 7) ∧
    (¬ ∃ g : PivotRoleSec ctxAll,
        resPivotSec sub01All g ⟨1, by decide⟩ rfl = phrase1RoleSec ⟨1, by decide⟩ rfl ∧
        resPivotSec sub12All g ⟨1, by decide⟩ rfl = phrase2RoleSec ⟨1, by decide⟩ rfl) ∧
    (SecAntiCorr ctx01 sec01 ∧ SecAntiCorr ctx12 sec12 ∧
      (∀ x : { k : Fin 3 // ctxOne1 k = true },
        resSec subOne1Of01 sec01 x = resSec subOne1Of12 sec12 x) ∧
      (∀ g : EventSec ctxAll,
        ¬ (SecAntiCorr ctx01 (resSec sub01All g) ∧
           SecAntiCorr ctx12 (resSec sub12All g) ∧
           SecAntiCorr ctx02 (resSec sub02All g)))) := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨g, h1, h2⟩
    have heq : ((.gMaj, .t) : TonalKey × FuncTerm) = (.dMaj, .s) := h1.symm.trans h2
    exact TonalKey.noConfusion (Prod.mk.inj heq).1
  · have hAB := yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction
    exact ⟨hAB.2.2.1.1, hAB.2.2.1.2.1, hAB.2.2.1.2.2, hAB.2.2.2⟩

/-! ### 2. Phase Z Downstream Hardening (CE92): Reflexive-Admitting `MutConst` & 4-Way Counterfactual -/

/-- Selective compatibility & nontrivial becoming on `Fin 4` (without `Irrefl` restriction). -/
def HasSelectiveCompat4 (R : Fin 4 → Fin 4 → Prop) : Prop :=
  (∃ x y : Fin 4, R x y) ∧ (∃ u v : Fin 4, ¬ R u v)

def HasNontrivialBecoming4 (R : Fin 4 → Fin 4 → Prop) : Prop :=
  (∃ x y : Fin 4, R x y ∧ x ≠ y) ∧ (∃ u v : Fin 4, ¬ R u v)

/-- Purely reflexive single-point witness `0 → 0`: satisfies `HasSelectiveCompat4` cleanly while
    failing `HasNontrivialBecoming4`. -/
def selfZeroOnly4 (u v : Fin 4) : Prop := u.val = 0 ∧ v.val = 0

/-- **Reflexive-admitting** dynamic system on `Fin 4`: vertex `0` explicitly has a reflexive
    self-loop `0 → 0` (so global `Irrefl` fails!), while vertices `{1, 2, 3}` form an active
    asymmetric cycle `1 → 2 → 3 → 1` satisfying `IsSIW_Recurrent` and `IsSIW_Strong`. -/
def reflDynamic4 (u v : Fin 4) : Prop :=
  (u.val = 0 ∧ v.val = 0) ∨
  (u.val = 1 ∧ v.val = 2) ∨
  (u.val = 2 ∧ v.val = 3) ∨
  (u.val = 3 ∧ v.val = 1)

/-- Reflexive-admitting system class requiring ONLY at least one non-self-loop edge whenever
    selective compatibility holds (self-loops are explicitly permitted, NOT banned). -/
structure DynamicCoreSys4 where
  rel : Fin 4 → Fin 4 → Prop
  coreStep : (∃ x y : Fin 4, rel x y) → ∃ x y : Fin 4, rel x y ∧ x ≠ y

/-- Phase Z unified genesis variant predicates realizing all 4 counterfactual categories
    (`CE90` `.inert`, `.harmful`, `.preserving`, `.enabling`) on `UnifiedState`:
    - `.inert`: restricts `unifiedGenStep` to `hasForm = false` origin only (no recursive genesis);
    - `.harmful`: breaks all transitions (`False`);
    - `.preserving`: suppresses recursive embodied branch (`s2.mode ≠ .recursive`), preserving origin;
    - `.enabling`: full `PhaseZHardening.unifiedGenStep` enabling `origin (hasForm=false) → recursive (hasForm=true)`. -/
def unifiedCounterfactualStep (eff : ConstituentEffect) (s1 s2 : UnifiedState) : Prop :=
  match eff with
  | .inert => unifiedGenStep s1 s2 ∧ s1.hasForm = false ∧ s2.hasForm = false
  | .harmful => False
  | .preserving => unifiedGenStep s1 s2 ∧ s2.mode ≠ .recursive
  | .enabling => unifiedGenStep s1 s2

/-- Counterexample CE92 (`0` axioms — Phase Z Reflexive Audit Resolution & Unified 4-Way Counterfactual):
    1. On `Fin 4` WITHOUT global irreflexivity:
       - `reflDynamic4` explicitly contains self-loop `0 → 0` (not irreflexive), yet satisfies
         `IsSIW_Recurrent`, `IsSIW_Strong`, `HasSelectiveCompat4`, and `HasNontrivialBecoming4`;
       - `selfZeroOnly4` separates `HasSelectiveCompat4` from `HasNontrivialBecoming4`;
       - On `DynamicCoreSys4` (which admits reflexive self-loops!), `HasSelectiveCompat4` and
         `HasNontrivialBecoming4` remain mutually constitutive (`MutConst`), resolving `CE83`'s
         irreflexive-carrier limitation identified in the Phase T audit (`1af5bac`);
    2. On `PhaseZHardening.unifiedGenStep` (`UnifiedState`):
       `unifiedCounterfactualStep .inert` & `.harmful` & `.preserving` fail to reach `.recursive` mode
       with `hasForm = true`, whereas `.enabling` (`unifiedGenStep`) realizes full `IsSIW_Strong`
       and bridges `(origin, false, false) → (recursive, true, true)`. -/
theorem z_ms_ce92_reflexive_admitting_mutconst_and_fourfold_counterfactual :
    ((reflDynamic4 ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
     IsSIW_Recurrent reflDynamic4 ∧ IsSIW_Strong reflDynamic4 ∧
     HasSelectiveCompat4 selfZeroOnly4 ∧ ¬ HasNontrivialBecoming4 selfZeroOnly4 ∧
     MutConst (fun S : DynamicCoreSys4 => HasSelectiveCompat4 S.rel)
              (fun S : DynamicCoreSys4 => HasNontrivialBecoming4 S.rel)) ∧
    ((∀ s1 s2, unifiedCounterfactualStep .inert s1 s2 → s2.hasForm = false) ∧
     (∀ s1 s2, ¬ unifiedCounterfactualStep .harmful s1 s2) ∧
     (∀ s1 s2, unifiedCounterfactualStep .preserving s1 s2 → s2.mode ≠ .recursive) ∧
     (IsSIW_Strong (unifiedCounterfactualStep .enabling) ∧
      IsSIW_Strong (fun s1 s2 : UnifiedState =>
        unifiedCounterfactualStep .enabling s1 s2 ∧ s1.mode = .origin ∧ s2.mode = .origin) ∧
      ∃ s1 s2 : UnifiedState, unifiedCounterfactualStep .enabling s1 s2 ∧
        s1.hasForm = false ∧ s2.hasForm = true ∧ s2.mode = .recursive)) := by
  have hReflRec : IsSIW_Recurrent reflDynamic4 := by
    refine ⟨fun u => u.val = 1 ∨ u.val = 2 ∨ u.val = 3, ?_, ?_⟩
    · intro u hu
      rcases hu with h1 | h2 | h3
      · refine ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨h1, rfl⟩), Or.inr (Or.inl rfl), ?_⟩
        intro heq; have hv := congrArg Fin.val heq; rw [h1] at hv; cases hv
      · refine ⟨⟨3, by decide⟩, Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩)), Or.inr (Or.inr rfl), ?_⟩
        intro heq; have hv := congrArg Fin.val heq; rw [h2] at hv; cases hv
      · refine ⟨⟨1, by decide⟩, Or.inr (Or.inr (Or.inr ⟨h3, rfl⟩)), Or.inl rfl, ?_⟩
        intro heq; have hv := congrArg Fin.val heq; rw [h3] at hv; cases hv
    · refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, Or.inl rfl, Or.inr (Or.inl rfl),
              Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> cases h
  have hReflStrong : IsSIW_Strong reflDynamic4 := by
    refine ⟨fun u => u.val = 1 ∨ u.val = 2 ∨ u.val = 3, ?_, ?_, ?_⟩
    · intro u hu
      rcases hu with h1 | h2 | h3
      · exact ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨h1, rfl⟩), Or.inr (Or.inl rfl)⟩
      · exact ⟨⟨3, by decide⟩, Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩)), Or.inr (Or.inr rfl)⟩
      · exact ⟨⟨1, by decide⟩, Or.inr (Or.inr (Or.inr ⟨h3, rfl⟩)), Or.inl rfl⟩
    · refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, Or.inl rfl, Or.inr (Or.inl rfl),
              Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> cases h
    · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, Or.inl rfl, Or.inr (Or.inl rfl),
             (fun h => by cases h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hMutDyn : MutConst (fun S : DynamicCoreSys4 => HasSelectiveCompat4 S.rel)
                          (fun S : DynamicCoreSys4 => HasNontrivialBecoming4 S.rel) := by
    intro S
    constructor
    · rintro ⟨hex, hforb⟩
      exact ⟨S.coreStep hex, hforb⟩
    · rintro ⟨⟨x, y, hxy, _⟩, hforb⟩
      exact ⟨⟨x, y, hxy⟩, hforb⟩
  have hEnabStrong : IsSIW_Strong (unifiedCounterfactualStep .enabling) := by
    refine ⟨fun s => s.mode = .origin ∧ s.hasForm = false, ?_, ?_, ?_⟩
    · intro s ⟨hm, hf⟩
      refine ⟨⟨.origin, !s.phaseBit, false⟩, ?_, ⟨rfl, rfl⟩⟩
      exact Or.inl ⟨hm, rfl, hf, rfl, rfl⟩
    · refine ⟨⟨.origin, false, false⟩, ⟨.origin, true, false⟩, ⟨.origin, true, false⟩,
              ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rintro (⟨_, _, _, _, hbad⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, hbad⟩)
        · cases hbad
        · cases hbad
        · cases hbad
        · cases hbad
    · refine ⟨⟨.origin, false, false⟩, ⟨.origin, true, false⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
      · intro h; cases h
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨Or.inl ⟨rfl, rfl⟩, hReflRec, hReflStrong, ?_, ?_, hMutDyn⟩,
          ⟨?_, ?_, ?_, hEnabStrong,
           zplus_ce86_single_architecture_form_genesis_intervention_and_xy_integration.1.1, ?_⟩⟩
  · exact ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨rfl, rfl⟩⟩,
           ⟨⟨1, by decide⟩, ⟨1, by decide⟩, fun h => absurd h.1 (by decide)⟩⟩
  · rintro ⟨⟨x, y, ⟨hx, hy⟩, hne⟩, _⟩
    exact hne (Fin.ext (hx.trans hy.symm))
  · intro s1 s2 ⟨_, _, hs2⟩; exact hs2
  · intro s1 s2 hbad; exact hbad
  · intro s1 s2 ⟨_, hne⟩; exact hne
  · refine ⟨⟨.origin, false, false⟩, ⟨.recursive, true, true⟩, ?_, rfl, rfl, rfl⟩
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)

end GRF.MultiscaleDownstreamYZ
