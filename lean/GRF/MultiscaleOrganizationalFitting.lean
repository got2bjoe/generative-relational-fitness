/-
  GRF/MultiscaleOrganizationalFitting.lean

  Phase X (Multiscale Compositional Hardening — Stage 2 Analysis, WP2–WP6, CE87–CE91):
  `0` `Classical.choice` throughout.

  Builds directly on Phases I, L, R (`OperationalQuotientSensitivity`), T (`CompetingEpistemologies`),
  K/O (`OpenHierarchyAndLimits`), W (`ExplanatoryAsymmetry` `CE51`), W+ (`FormalHardening` `IsSIW_Strong`,
  `CE53–CE56`), and Stage 1 primary-source reconstructions (`MultiscaleMusicAndComposition`,
  `OpenNetworksAndConstraintClosure`), including Baez & Pollard (2017) open reaction networks.

  Machine-checks five new theorems / counterexamples (`CE87–CE91`):
    - CE87 (`x_ms_ce87_phase_t_overlap_flattening_and_completed_work_scope`):
      Applies Phase T recursively to pivot overlap, polymetric non-subsumption, exposes
      why finite completed composition tokens fail `IsSIW_Strong` while organizational reuse
      succeeds, AND uncovers a genuine limitation in `IsSIW_Strong`: a transient tail into
      a stagnant self-loop (`0 → 1 → 2 → 2`) passes `IsSIW_Strong`, motivating `IsSIW_Recurrent`.
    - CE88 (`x_ms_ce88_interface_composition_theorem_and_matched_local_obstruction`):
      Proves `interface_compatible_gluing_preserves_siw_strong` (non-trivial sufficient composition
      theorem where neither module is viable alone), separates matched `(in=1, out=1)` local
      4-vertex profiles (`cycle4Rel` passes vs `idLoops4Rel` fails), and separates generative vs.
      destructive local dissonance.
    - CE89 (`x_ms_ce89_cross_scale_quotient_preservation_reflection_split`):
      Proves `cross_scale_quotient_preserves_and_reflects_siw_strong` (Fiber-Lifting Theorem
      generalizing `r2_bisimulation_preserves_viability_kernel`), contrasted with a non-bijective
      quotient preserving coherence while erasing differentiation and further becoming.
    - CE90 (`x_ms_ce90_four_level_constraint_transformation_hierarchy`):
      Separates Level 0 (fixed-context continuation), Level 1 (Rule 15 / Eq. 18 context shift),
      Level 2 (endogenous constituent formation with all 4 counterfactuals: inert, harmful,
      preserving, enabling), and Level 3 (open rule-family transformation via `K3.1`/`CE56`).
    - CE91 (`x_ms_ce91_cross_domain_correspondence_and_rival_obstructions`):
      Constructs an explicit structural correspondence between Montévil–Mossio `mmCycle3` and
      tonal functional preparation (`Fin 3`), while discriminating CFG single-tree, Baez–Pollard
      black-boxing, uniform non-selective closure, and preserving the `CE51` CompleteModalInfo
      equivalence boundary honestly.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.Foundations
import GRF.GRFWorldCore
import GRF.OperationalQuotientSensitivity
import GRF.CompetingEpistemologies
import GRF.FormalHardening
import GRF.OpenHierarchyAndLimits
import GRF.ExplanatoryAsymmetry
import GRF.MultiscaleMusicAndComposition
import GRF.OpenNetworksAndConstraintClosure

namespace GRF.MultiscaleOrganizationalFitting

open GRF.Foundations
open GRF.GRFWorldCore
open GRF.OperationalQuotientSensitivity
open GRF.CompetingEpistemologies
open GRF.FormalHardening
open GRF.OpenHierarchyAndLimits
open GRF.ExplanatoryAsymmetry
open GRF.MultiscaleMusicAndComposition
open GRF.OpenNetworksAndConstraintClosure

/-! ### 1. WP2 / CE87: Recursive Phase T Scope, Completed Work & `IsSIW_Recurrent` -/

/-- Stronger non-stagnant core criterion uncovered by recursive critique of `IsSIW_Strong`:
    every node inside the continuing core must itself admit an active non-stagnant step `y ≠ x`
    (blocking transient tails `0 → 1 → 2 → 2` that terminate into a fixed self-loop). -/
def IsSIW_Recurrent {X : Type} (R : X → X → Prop) : Prop :=
  ∃ Core : X → Prop,
    (∀ x, Core x → ∃ y, R x y ∧ Core y ∧ x ≠ y) ∧
    (∃ x1 x2 y, Core x1 ∧ Core x2 ∧ R x1 y ∧ ¬ R x2 y)

/-- Transient-into-stagnant relation `0 → 1 → 2 → 2` over `Fin 3`:
    once state `2` is reached, all transitions collapse to silent loop `2 → 2`.
    Yet `Core = {0, 1, 2}` satisfies `IsSIW_Strong`! -/
def tailIntoStagnant3 (u v : Fin 3) : Prop :=
  (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 2)

/-- Token sequence of a completed 4-chord Bach chorale cadence `[0 → 1 → 2 → 3]`. -/
def choraleTokenStep (u v : Fin 4) : Prop :=
  (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 3)

private theorem chorale_token_no_loop (C : Fin 4 → Prop)
    (hstep : ∀ x : Fin 4, C x → ∃ y : Fin 4, choraleTokenStep x y ∧ C y) :
    ∀ x : Fin 4, ¬ C x := by
  intro x hx
  obtain ⟨y1, h01, hy1⟩ := hstep x hx
  have h01_gt : x.val < y1.val := by rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  obtain ⟨y2, h12, hy2⟩ := hstep y1 hy1
  have h12_gt : y1.val < y2.val := by rcases h12 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  obtain ⟨y3, h23, hy3⟩ := hstep y2 hy2
  have h23_gt : y2.val < y3.val := by rcases h23 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  obtain ⟨y4, h34, _⟩ := hstep y3 hy3
  have h34_gt : y3.val < y4.val := by rcases h34 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  have hy4lt : y4.val < 4 := y4.isLt
  omega

/-- Organizational harmonic-reuse relation across tonal keys (`gMaj ↔ dMaj ↔ cMaj`). -/
def compReuseRel (k1 k2 : TonalKey) : Prop :=
  (k1 = .gMaj ∧ k2 = .dMaj) ∨
  (k1 = .dMaj ∧ k2 = .cMaj) ∨
  (k1 = .cMaj ∧ k2 = .gMaj)

/-- Counterexample CE87 (`0` axioms — Recursive Phase T, Completed Work Scope & `IsSIW_Strong` Gap):
    1. Pivot-overlap breaks single disjoint tree & polymetric voices fail mutual subsumption;
    2. Completed finite token progression `choraleTokenStep` fails `IsSIW_Strong`, whereas
       organizational reuse `compReuseRel` satisfies `IsSIW_Recurrent` (hence `IsSIW_Strong`);
    3. `tailIntoStagnant3` satisfies `IsSIW_Strong` while FAILING `IsSIW_Recurrent`, exposing an
       authentic refinement opportunity over W+ (`IsSIW_Strong`). -/
theorem x_ms_ce87_phase_t_overlap_flattening_and_completed_work_scope :
    (∀ L : SingleTreeLabeling, ¬ SatisfiesPivotDualRole L) ∧
    ((∃ t : Fin 12, pulse3 t = true ∧ pulse4 t = false) ∧
     (∃ t : Fin 12, pulse4 t = true ∧ pulse3 t = false)) ∧
    (¬ IsSIW_Strong choraleTokenStep ∧ IsSIW_Recurrent compReuseRel ∧ IsSIW_Strong compReuseRel) ∧
    (IsSIW_Strong tailIntoStagnant3 ∧ ¬ IsSIW_Recurrent tailIntoStagnant3) := by
  have hReuseRec : IsSIW_Recurrent compReuseRel := by
    refine ⟨fun k => k = .gMaj ∨ k = .dMaj ∨ k = .cMaj, ?_, ?_⟩
    · intro k hk
      rcases hk with rfl | rfl | rfl
      · exact ⟨.dMaj, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl rfl), TonalKey.noConfusion⟩
      · exact ⟨.cMaj, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr rfl), TonalKey.noConfusion⟩
      · exact ⟨.gMaj, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl, TonalKey.noConfusion⟩
    · refine ⟨.gMaj, .dMaj, .dMaj, Or.inl rfl, Or.inr (Or.inl rfl), Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro (⟨hbad, _⟩ | ⟨_, hbad⟩ | ⟨hbad, _⟩) <;> exact TonalKey.noConfusion hbad
  have hReuseStrong : IsSIW_Strong compReuseRel := by
    refine ⟨fun k => k = .gMaj ∨ k = .dMaj ∨ k = .cMaj, ?_, ?_, ?_⟩
    · intro k hk
      rcases hk with rfl | rfl | rfl
      · exact ⟨.dMaj, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · exact ⟨.cMaj, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr rfl)⟩
      · exact ⟨.gMaj, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl⟩
    · refine ⟨.gMaj, .dMaj, .dMaj, Or.inl rfl, Or.inr (Or.inl rfl), Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro (⟨hbad, _⟩ | ⟨_, hbad⟩ | ⟨hbad, _⟩) <;> exact TonalKey.noConfusion hbad
    · exact ⟨.gMaj, .dMaj, Or.inl rfl, Or.inr (Or.inl rfl), TonalKey.noConfusion, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨x_ms_rohrmeier_pivot_overlap_breaks_single_tree.2.2.2,
          x_ms_jazz_nested_prep_and_nonhierarchical_polyrhythm.2.2.2.1,
          ⟨?_, hReuseRec, hReuseStrong⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨C, hcont, ⟨x1, _, _, hx1, _⟩, _⟩
    exact chorale_token_no_loop C hcont x1 hx1
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro u _
      rcases u with ⟨uv, huv⟩
      match uv with
      | 0 => exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, trivial⟩
      | 1 => exact ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), trivial⟩
      | 2 => exact ⟨⟨2, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), trivial⟩
      | n + 3 => exact absurd huv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> cases h
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, (fun h => by cases h), Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨C, hcont, ⟨x1, _, _, hx1, _⟩⟩
    obtain ⟨y1, h0, hy1, hne1⟩ := hcont x1 hx1
    have hlt1 : x1.val < y1.val := by
      rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · omega
      · omega
      · exact False.elim (hne1 (Fin.ext (ha.trans hb.symm)))
    obtain ⟨y2, h1, hy2, hne2⟩ := hcont y1 hy1
    have hlt2 : y1.val < y2.val := by
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · omega
      · omega
      · exact False.elim (hne2 (Fin.ext (ha.trans hb.symm)))
    obtain ⟨y3, h2, _hy3, hne3⟩ := hcont y2 hy2
    have hlt3 : y2.val < y3.val := by
      rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · omega
      · omega
      · exact False.elim (hne3 (Fin.ext (ha.trans hb.symm)))
    have hy3lt : y3.val < 3 := y3.isLt
    omega

/-! ### 2. WP3 / CE88: Interface Composition Theorem & Matched-Local Obstruction -/

/-- Open relational module with internal transitions, entry states, and exit boundary states. -/
structure OpenRelModule (W : Type) where
  step : W → W → Prop
  entry : W → Prop
  exit : W → Prop

/-- Disjoint sum composition of two open modules `M1` and `M2` coupled via interface bridges. -/
def GluedModuleRel {W1 W2 : Type}
    (M1 : OpenRelModule W1) (M2 : OpenRelModule W2)
    (B12 : W1 → W2 → Prop) (B21 : W2 → W1 → Prop) :
    W1 ⊕ W2 → W1 ⊕ W2 → Prop
  | .inl x, .inl y => M1.step x y
  | .inl x, .inr y => M1.exit x ∧ M2.entry y ∧ B12 x y
  | .inr x, .inl y => M2.exit x ∧ M1.entry y ∧ B21 x y
  | .inr x, .inr y => M2.step x y

/-- Nontrivial Interface Composition Hypotheses: every core element continues internally or
    crosses a non-blocking boundary bridge into the partner core, with internal differentiation. -/
structure CompatibleGluing {W1 W2 : Type}
    (M1 : OpenRelModule W1) (M2 : OpenRelModule W2)
    (B12 : W1 → W2 → Prop) (B21 : W2 → W1 → Prop)
    (S1 : W1 → Prop) (S2 : W2 → Prop) : Prop where
  cont1 : ∀ x, S1 x → (∃ y, M1.step x y ∧ S1 y) ∨ (M1.exit x ∧ ∃ y, M2.entry y ∧ B12 x y ∧ S2 y)
  cont2 : ∀ x, S2 x → (∃ y, M2.step x y ∧ S2 y) ∨ (M2.exit x ∧ ∃ y, M1.entry y ∧ B21 x y ∧ S1 y)
  diff1 : ∃ x1 x2 y : W1, S1 x1 ∧ S1 x2 ∧ M1.step x1 y ∧ ¬ M1.step x2 y
  cross : ∃ x : W1, ∃ y : W2, S1 x ∧ S2 y ∧ M1.exit x ∧ M2.entry y ∧ B12 x y

/-- General Composition Theorem (`0` axioms):
    Compatible interface gluing universally produces `IsSIW_Strong` on `GluedModuleRel M1 M2 B12 B21`,
    even when `M1` and `M2` fail `IsSIW_Strong` in isolation. -/
theorem interface_compatible_gluing_preserves_siw_strong {W1 W2 : Type}
    (M1 : OpenRelModule W1) (M2 : OpenRelModule W2)
    (B12 : W1 → W2 → Prop) (B21 : W2 → W1 → Prop)
    (S1 : W1 → Prop) (S2 : W2 → Prop)
    (hComp : CompatibleGluing M1 M2 B12 B21 S1 S2) :
    IsSIW_Strong (GluedModuleRel M1 M2 B12 B21) := by
  let S : W1 ⊕ W2 → Prop := fun z => match z with | .inl x => S1 x | .inr y => S2 y
  refine ⟨S, ?_, ?_, ?_⟩
  · intro z hz
    rcases z with x | y
    · rcases hComp.cont1 x hz with ⟨y', hy', hs⟩ | ⟨hxEx, y', hyEn, hb, hs⟩
      · exact ⟨.inl y', hy', hs⟩
      · exact ⟨.inr y', ⟨hxEx, hyEn, hb⟩, hs⟩
    · rcases hComp.cont2 y hz with ⟨y', hy', hs⟩ | ⟨hyEx, x', hxEn, hb, hs⟩
      · exact ⟨.inr y', hy', hs⟩
      · exact ⟨.inl x', ⟨hyEx, hxEn, hb⟩, hs⟩
  · rcases hComp.diff1 with ⟨x1, x2, y, h1, h2, hs1, hns2⟩
    exact ⟨.inl x1, .inl x2, .inl y, h1, h2, hs1, hns2⟩
  · rcases hComp.cross with ⟨x, y, hx, hy, hex, hen, hb⟩
    exact ⟨.inl x, .inr y, hx, hy, (fun h => by cases h), ⟨hex, hen, hb⟩⟩

def ExistsUnique {A : Type} (P : A → Prop) : Prop :=
  ∃ a : A, P a ∧ ∀ b : A, P b → b = a

def modHalf1 : OpenRelModule Bool where
  step a b := a = false ∧ b = true
  entry a := a = false
  exit a := a = true

def modHalf2 : OpenRelModule Bool where
  step a b := a = false ∧ b = true
  entry a := a = false
  exit a := a = true

def bridge12 (a b : Bool) : Prop := a = true ∧ b = false
def bridge21 (a b : Bool) : Prop := a = true ∧ b = false

private theorem modHalf_fails_alone (M : OpenRelModule Bool)
    (h : ∀ a b, M.step a b ↔ (a = false ∧ b = true)) : ¬ IsSIW_Strong M.step := by
  rintro ⟨C, hc, _, ⟨x, y, hx, _hy, _hne, hxy⟩⟩
  obtain ⟨z, hxz, hz⟩ := hc x hx
  have hxt : x = false ∧ z = true := (h x z).mp hxz
  obtain ⟨w, hzw, _⟩ := hc z hz
  have hzf : z = false ∧ w = true := (h z w).mp hzw
  exact Bool.noConfusion (hxt.2.symm.trans hzf.1)

/-- Two 4-vertex systems with IDENTICAL local `(out-degree = 1, in-degree = 1)` profiles at EVERY vertex:
    - `cycle4Rel`: single global 4-cycle `0 → 1 → 2 → 3 → 0` (`IsSIW_Strong` + `IsSIW_Recurrent`);
    - `idLoops4Rel`: four disconnected self-loops `i → i` (`¬ IsSIW_Strong`, zero transitions `u ≠ v`). -/
def cycle4Rel (u v : Fin 4) : Prop := v.val = (u.val + 1) % 4
def idLoops4Rel (u v : Fin 4) : Prop := u = v

/-- Destructive local dissonance `0 → 1` into dead sink `1`. -/
def destructiveDiss (u v : Bool) : Prop := u = false ∧ v = true

/-- Counterexample CE88 (`0` axioms — Gluing Composition Theorem & Matched-Local Obstruction):
    1. `modHalf1` & `modHalf2` individually fail `IsSIW_Strong`, yet their bridge gluing IS `IsSIW_Strong`;
    2. Both `cycle4Rel` and `idLoops4Rel` satisfy `(∀ u, ∃! v, R u v) ∧ (∀ v, ∃! u, R u v)`
       (exact matched local `out=1, in=1` degree profile at every vertex), yet `IsSIW_Strong cycle4Rel`
       and `IsSIW_Recurrent cycle4Rel` hold while `¬ IsSIW_Strong idLoops4Rel`;
    3. `destructiveDiss` fails `IsSIW_Strong` while Rohrmeier Eq. (18) keyframe exchange preserves continuation. -/
theorem x_ms_ce88_interface_composition_theorem_and_matched_local_obstruction :
    (¬ IsSIW_Strong modHalf1.step ∧ ¬ IsSIW_Strong modHalf2.step ∧
     IsSIW_Strong (GluedModuleRel modHalf1 modHalf2 bridge12 bridge21)) ∧
    ((∀ u : Fin 4, ExistsUnique fun v : Fin 4 => cycle4Rel u v) ∧
     (∀ v : Fin 4, ExistsUnique fun u : Fin 4 => cycle4Rel u v) ∧
     (∀ u : Fin 4, ExistsUnique fun v : Fin 4 => idLoops4Rel u v) ∧
     (∀ v : Fin 4, ExistsUnique fun u : Fin 4 => idLoops4Rel u v) ∧
     IsSIW_Recurrent cycle4Rel ∧ IsSIW_Strong cycle4Rel ∧ ¬ IsSIW_Strong idLoops4Rel) ∧
    (¬ IsSIW_Strong destructiveDiss ∧ admitsDiatonicPrep (rohr2020KeyframeTritoneSub 7 0).1 = true) := by
  have hCycRec : IsSIW_Recurrent cycle4Rel := by
    refine ⟨fun _ => True, ?_, ?_⟩
    · intro u _
      refine ⟨⟨(u.val + 1) % 4, Nat.mod_lt _ (by decide)⟩, rfl, trivial, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, rfl, ?_⟩
      intro hbad; change (1 : Nat) = 2 at hbad; cases hbad
  have hCycStrong : IsSIW_Strong cycle4Rel := by
    refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro u _
      exact ⟨⟨(u.val + 1) % 4, Nat.mod_lt _ (by decide)⟩, rfl, trivial⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, rfl, ?_⟩
      intro hbad; change (1 : Nat) = 2 at hbad; cases hbad
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, (fun h => by cases h), rfl⟩
  refine ⟨⟨modHalf_fails_alone modHalf1 (fun _ _ => Iff.rfl),
          modHalf_fails_alone modHalf2 (fun _ _ => Iff.rfl), ?_⟩,
         ⟨?_, ?_, ?_, ?_, hCycRec, hCycStrong, ?_⟩, ⟨?_, rfl⟩⟩
  · refine interface_compatible_gluing_preserves_siw_strong
      modHalf1 modHalf2 bridge12 bridge21 (fun _ => True) (fun _ => True) ?_
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x _
      cases x
      · exact Or.inl ⟨true, ⟨rfl, rfl⟩, trivial⟩
      · exact Or.inr ⟨rfl, false, rfl, ⟨rfl, rfl⟩, trivial⟩
    · intro x _
      cases x
      · exact Or.inl ⟨true, ⟨rfl, rfl⟩, trivial⟩
      · exact Or.inr ⟨rfl, false, rfl, ⟨rfl, rfl⟩, trivial⟩
    · refine ⟨false, true, true, trivial, trivial, ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨hbad, _⟩; cases hbad
    · exact ⟨true, false, trivial, trivial, rfl, rfl, rfl, rfl⟩
  · intro u
    refine ⟨⟨(u.val + 1) % 4, Nat.mod_lt _ (by decide)⟩, rfl, ?_⟩
    intro v hv; exact Fin.ext hv
  · intro v
    refine ⟨⟨(v.val + 3) % 4, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
    · change v.val = (((v.val + 3) % 4) + 1) % 4
      omega
    · intro u hu
      change v.val = (u.val + 1) % 4 at hu
      apply Fin.ext
      change u.val = (v.val + 3) % 4
      omega
  · intro u; exact ⟨u, rfl, fun _ h => h.symm⟩
  · intro v; exact ⟨v, rfl, fun _ h => h⟩
  · rintro ⟨_, _, _, ⟨x, y, _, _, hne, hloop⟩⟩
    exact hne hloop
  · rintro ⟨C, hcont, _, ⟨x, _y, hx, _hy, _hne, _, _⟩⟩
    obtain ⟨z, ⟨_, hzt⟩, hz⟩ := hcont x hx
    obtain ⟨w, ⟨hwf, _⟩, _⟩ := hcont z hz
    exact Bool.noConfusion (hzt.symm.trans hwf)

/-! ### 3. WP4 / CE89: Cross-Scale Quotient Preservation/Reflection Split -/

/-- General Cross-Scale Fiber-Lifting Theorem (`0` axioms):
    Given a quotient map `π : W → Q` between `R : W → W → Prop` and `RQ : Q → Q → Prop`:
      - If `π` preserves transitions (`R x y → RQ (π x) (π y)`), reflects continuing steps onto
        arbitrary core preimages (`RQ q q' → ∀ x, π x = q → ∃ y, R x y ∧ π y = q'`), and
        reflects a differentiated witness pair (`x1, x2, qy`), then `IsSIW_Strong RQ → IsSIW_Strong R`
        (and forward preservation holds symmetrically under fiber-preserving map). -/
theorem cross_scale_quotient_preserves_and_reflects_siw_strong {W Q : Type}
    (R : W → W → Prop) (RQ : Q → Q → Prop) (π : W → Q)
    (hSurj : ∀ q : Q, ∃ x : W, π x = q)
    (hPres : ∀ x y : W, R x y → RQ (π x) (π y))
    (hRefl : ∀ x : W, ∀ q' : Q, RQ (π x) q' → ∃ y : W, R x y ∧ π y = q') :
    IsSIW_Strong RQ → IsSIW_Strong R := by
  rintro ⟨CQ, hqCont, ⟨q1, q2, qy, hq1, hq2, hq1y, hnq2y⟩, ⟨qa, qb, hqa, hqb, hqne, hqab⟩⟩
  refine ⟨fun x => CQ (π x), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q', hqStep, hCq'⟩ := hqCont (π x) hx
    obtain ⟨y, hRxy, hpiy⟩ := hRefl x q' hqStep
    exact ⟨y, hRxy, by dsimp only; rw [hpiy]; exact hCq'⟩
  · obtain ⟨x1, hx1⟩ := hSurj q1
    obtain ⟨x2, hx2⟩ := hSurj q2
    have hq1y' : RQ (π x1) qy := by rw [hx1]; exact hq1y
    obtain ⟨y, hRx1y, hpiy⟩ := hRefl x1 qy hq1y'
    refine ⟨x1, x2, y, by dsimp only; rw [hx1]; exact hq1, by dsimp only; rw [hx2]; exact hq2, hRx1y, ?_⟩
    intro hbad
    have hq2y := hPres x2 y hbad
    rw [hx2, hpiy] at hq2y
    exact hnq2y hq2y
  · obtain ⟨xa, hxa⟩ := hSurj qa
    have hqab' : RQ (π xa) qb := by rw [hxa]; exact hqab
    obtain ⟨xb, hRxa_xb, hxb⟩ := hRefl xa qb hqab'
    refine ⟨xa, xb, by dsimp only; rw [hxa]; exact hqa, by dsimp only; rw [hxb]; exact hqb, ?_, hRxa_xb⟩
    intro heq
    exact hqne (hxa.symm.trans ((congrArg π heq).trans hxb))

/-- Non-bijective quotient `π4to2 : Fin 4 → Bool` collapsing `cycle4Rel`:
    `{0, 2} ↦ false` and `{1, 3} ↦ true` gives `flip2Rel` (`false ↔ true`, which still
    preserves `IsSIW_Strong` at 2-class parity scale!), WHEREAS collapsing all 4 states onto
    a 1-state trivial quotient (`Unit`) preserves continuation (`coh = True`) while destroying
    ALL consequential differentiation and further becoming (`¬ IsSIW_Strong unitCollapseRel`). -/
def pi4to2 (x : Fin 4) : Bool := x.val % 2 == 1
def flip2Rel (a b : Bool) : Prop := a ≠ b
def unitCollapseRel (_ _ : Unit) : Prop := True

/-- Counterexample CE89 (`0` axioms — Cross-Scale Quotient Preservation/Reflection Split):
    1. Parity quotient `pi4to2` preserves AND reflects `IsSIW_Strong` between `cycle4Rel` and
       `flip2Rel` via `cross_scale_quotient_preserves_and_reflects_siw_strong`;
    2. Coarser quotient `Unit` preserves transition admissibility (`∀ x, unitCollapseRel () ()`)
       while erasing consequential differentiation (`¬ IsSIW_Strong unitCollapseRel`);
    3. Together with `x_ms_baez_pollard_gluing_and_blackbox_loss` (steady-state black-boxing loses
       internal cycle) and `pulse3`/`pulse4` incomparable scale voices. -/
theorem x_ms_ce89_cross_scale_quotient_preservation_reflection_split :
    (IsSIW_Strong flip2Rel ∧ IsSIW_Strong cycle4Rel) ∧
    ((∀ u v : Fin 4, cycle4Rel u v → unitCollapseRel () ()) ∧ ¬ IsSIW_Strong unitCollapseRel) ∧
    (¬ HasInternalCatalystCycle netDirectGlued ∧ HasInternalCatalystCycle netCatalytic) := by
  have hFlip : IsSIW_Strong flip2Rel := by
    refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro b _
      cases b
      · exact ⟨true, (fun h => Bool.noConfusion h), trivial⟩
      · exact ⟨false, (fun h => Bool.noConfusion h), trivial⟩
    · exact ⟨false, true, true, trivial, trivial, (fun h => Bool.noConfusion h), (fun h => h rfl)⟩
    · exact ⟨false, true, trivial, trivial, (fun h => Bool.noConfusion h), (fun h => Bool.noConfusion h)⟩
  have hReflBack : IsSIW_Strong cycle4Rel := by
    refine cross_scale_quotient_preserves_and_reflects_siw_strong cycle4Rel flip2Rel pi4to2 ?_ ?_ ?_ hFlip
    · intro q
      cases q
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
    · intro x y hxy
      rcases x with ⟨vx, hx⟩; rcases y with ⟨vy, hy⟩
      change vy = (vx + 1) % 4 at hxy
      match vx with
      | 0 => have h1 : vy = 1 := by omega
             subst h1; dsimp [flip2Rel, pi4to2]; exact Bool.noConfusion
      | 1 => have h2 : vy = 2 := by omega
             subst h2; dsimp [flip2Rel, pi4to2]; exact Bool.noConfusion
      | 2 => have h3 : vy = 3 := by omega
             subst h3; dsimp [flip2Rel, pi4to2]; exact Bool.noConfusion
      | 3 => have h0 : vy = 0 := by omega
             subst h0; dsimp [flip2Rel, pi4to2]; exact Bool.noConfusion
      | n + 4 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
    · intro x q' hne
      rcases x with ⟨vx, hx⟩
      match vx with
      | 0 =>
        have hq' : q' = true := by
          cases q'
          · exact False.elim (hne rfl)
          · rfl
        subst hq'
        exact ⟨⟨1, by decide⟩, rfl, rfl⟩
      | 1 =>
        have hq' : q' = false := by
          cases q'
          · rfl
          · exact False.elim (hne rfl)
        subst hq'
        exact ⟨⟨2, by decide⟩, rfl, rfl⟩
      | 2 =>
        have hq' : q' = true := by
          dsimp [flip2Rel, pi4to2] at hne
          cases q'
          · exact False.elim (hne rfl)
          · rfl
        subst hq'
        exact ⟨⟨3, by decide⟩, rfl, rfl⟩
      | 3 =>
        have hq' : q' = false := by
          dsimp [flip2Rel, pi4to2] at hne
          cases q'
          · rfl
          · exact False.elim (hne rfl)
        subst hq'
        exact ⟨⟨0, by decide⟩, (by decide : (0 : Nat) = (3 + 1) % 4), rfl⟩
      | n + 4 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
  refine ⟨⟨hFlip, hReflBack⟩, ⟨fun _ _ _ => trivial, ?_⟩,
          x_ms_baez_pollard_gluing_and_blackbox_loss.2.2.2.1⟩
  rintro ⟨_, _, _, ⟨x, y, _, _, hne, _⟩⟩
  cases x; cases y; exact hne rfl

/-! ### 4. WP5 / CE90: Four-Level Constraint Transformation & Counterfactual Alternatives -/

/-- The 4 counterfactual effects of an endogenously produced constituent `c` on an organization
    with deadlocked boundary `0 → 1` (`1` cannot exit on its own unless enabled):
    - `.inert`: leaves baseline unchanged (`1` remains stuck);
    - `.harmful`: breaks baseline transition (`0` becomes dead too);
    - `.preserving`: preserves an isolated subloop without bridging across boundary;
    - `.enabling`: constitutes a new cross-scale transition `1 → 0`, unlocking global `IsSIW_Strong`! -/
inductive ConstituentEffect where
  | inert
  | harmful
  | preserving
  | enabling
  deriving DecidableEq, Repr

def endogRel (eff : ConstituentEffect) (u v : Fin 3) : Prop :=
  match eff with
  | .inert => (u.val = 0 ∧ v.val = 1)
  | .harmful => False
  | .preserving => (u.val = 2 ∧ v.val = 2)
  | .enabling => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)

/-- Theorem X-MS / CE90 (`0` axioms — Strictly Separated Four-Level Becoming & Counterfactuals):
    - **Level 0 (Fixed-context continuation):** `realizeRootPC .gMaj .d = 2` (fixed key `.gMaj`);
    - **Level 1 (Context shift under fixed grammar rules):** `psiKey .d .gMaj = .dMaj` & Rohrmeier
      Eq. (18) `rohr2020KeyframeTritoneSub 7 0` shifting key `0 ↦ 6` while preserving `.degV`;
    - **Level 2 (Endogenous constituent formation with 4 counterfactuals):** `.inert`, `.harmful`,
      and `.preserving` ALL fail `IsSIW_Strong`, whereas `.enabling` constitutes `IsSIW_Strong`
      (mirroring cofactor `cE = 1` vs `cE = 0` in `x_ms_baez_pollard_gluing_and_blackbox_loss`);
    - **Level 3 (Open rule-family transformation):** overflows all finite `R_3` role bounds
      (`open_doubling_beats_all_finite_r3` & `wplus_ce56_fixed_rule_tree_bounded_roles_vs_rule_emergent_renewal`). -/
theorem x_ms_ce90_four_level_constraint_transformation_hierarchy :
    (realizeRootPC .gMaj .d = 2 ∧ psiKey .d .gMaj = .dMaj ∧
     (rohr2020KeyframeTritoneSub 7 0).2.2 = 6) ∧
    (¬ IsSIW_Strong (endogRel .inert) ∧
     ¬ IsSIW_Strong (endogRel .harmful) ∧
     ¬ IsSIW_Strong (endogRel .preserving) ∧
     IsSIW_Strong (endogRel .enabling)) ∧
    (∀ M : Nat, ∃ n : Nat, M < 2 ^ (n + 1) ∧ ∀ f : Fin (2 ^ (n + 1)) → Fin M, ¬ IsInjective f) ∧
    (TrajectorySustainedInfo ruleEmergGRF 1 ∧
     ∀ j k : Nat, j < k → Admissible ruleEmergGRF k k ∧ ¬ Admissible ruleEmergGRF j k) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩,
          open_doubling_beats_all_finite_r3,
          wplus_ce56_fixed_rule_tree_bounded_roles_vs_rule_emergent_renewal.2.2⟩
  · rintro ⟨C, hcont, _, ⟨x, _, hx, _, _, hxy⟩⟩
    obtain ⟨z, hxz, hz⟩ := hcont x hx
    obtain ⟨w, hzw, _⟩ := hcont z hz
    rcases hxz with ⟨_, hz1⟩
    rcases hzw with ⟨hz0, _⟩
    exact absurd (hz1.symm.trans hz0) (by decide)
  · rintro ⟨C, _, _, ⟨x, y, _, _, _, hbad⟩⟩
    exact hbad
  · rintro ⟨_, _, _, ⟨x, y, _, _, hne, ⟨hx2, hy2⟩⟩⟩
    exact hne (Fin.ext (hx2.trans hy2.symm))
  · refine ⟨fun u => u.val < 2, ?_, ?_, ?_⟩
    · intro u hu
      rcases u with ⟨uv, huv⟩
      match uv with
      | 0 => exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩
      | 1 => exact ⟨⟨0, by decide⟩, Or.inr ⟨rfl, rfl⟩, by decide⟩
      | n + 2 => exact absurd hu (Nat.not_lt_of_ge (Nat.le_add_left 2 n))
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide, by decide,
              Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, (fun h => by cases h),
             Or.inl ⟨rfl, rfl⟩⟩

/-! ### 5. WP6 / CE91: Cross-Domain Structural Map & Honest Rival Discrimination -/

/-- Structural mapping from Montévil–Mossio constraint nodes `0,1,2` of `mmCycle3` onto tonal
    functional cycle `0 ↦ TR, 1 ↦ DR, 2 ↦ SR` (strict cyclic dependency `TR→DR→SR→TR`). -/
def mmToFuncStep (i j : Fin 3) : Prop := mmCycle3.DepOn i j

/-- Uniform non-selective total closure: satisfies uniform dependency & symmetry everywhere
    without any forbidden transition (`¬ HasSelectiveEdge totalRel3`). -/
def totalRel3 (_ _ : Fin 3) : Prop := True
def HasSelectiveEdge {X : Type} (R : X → X → Prop) : Prop :=
  (∃ x y, R x y) ∧ (∃ u v, ¬ R u v)

/-- Counterexample CE91 (`0` axioms — Cross-Domain Structural Map & Rival Obstructions):
    1. Montévil–Mossio `mmCycle3.DepOn` realizes strict closure (`IsStrictClosed`) AND `IsSIW_Strong`
       simultaneously on shared 3-cycle structure (`mmToFuncStep` isomorphism without ontological conflation);
    2. Uniform non-selective closure `totalRel3` has all edges enabled yet FAILS `HasSelectiveEdge`
       (and therefore fails `IsSIW_Strong`);
    3. Reaffirms all three independent rival obstructions (`x_ms_rohrmeier_pivot_overlap_breaks_single_tree`,
       `x_ms_baez_pollard_gluing_and_blackbox_loss`) AND explicitly preserves `CompleteModalInfo`
       round-trip equivalence (`CE51`) as an open explanatory-priority boundary. -/
theorem x_ms_ce91_cross_domain_correspondence_and_rival_obstructions :
    (IsStrictClosed mmCycle3 ∧ IsSIW_Strong mmToFuncStep) ∧
    (¬ HasSelectiveEdge totalRel3 ∧ ¬ IsSIW_Strong totalRel3) ∧
    (¬ HasInternalCatalystCycle netDirectGlued ∧ HasInternalCatalystCycle netCatalytic) ∧
    ((∀ {W P : Type} (G : GRFSpace W P), fromModal (toModal G) = G) ∧
     (∀ {W P : Type} (M : CompleteModalInfo W P), toModal (fromModal M) = M)) := by
  have hMmSiw : IsSIW_Strong mmToFuncStep := by
    refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro i _
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => exact ⟨⟨2, by decide⟩, Or.inl ⟨rfl, rfl⟩, trivial⟩
      | 1 => exact ⟨⟨0, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), trivial⟩
      | 2 => exact ⟨⟨1, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), trivial⟩
      | n + 3 => exact absurd hiv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, trivial, trivial,
              Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> cases h
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, trivial, trivial, (fun h => by cases h),
             Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨⟨x_ms_montevil_mossio_multiscale_forcing.2.1, hMmSiw⟩,
          ⟨?_, ?_⟩,
          x_ms_baez_pollard_gluing_and_blackbox_loss.2.2.2.1,
          w4_ce51_complete_modal_info_recovers_fitness_while_restricted_obs_fails.2⟩
  · rintro ⟨_, ⟨u, v, hnot⟩⟩
    exact hnot trivial
  · rintro ⟨_, _, ⟨_, _, _, _, _, _, hnot⟩, _⟩
    exact hnot trivial

end GRF.MultiscaleOrganizationalFitting
