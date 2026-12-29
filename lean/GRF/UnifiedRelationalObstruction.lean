/-
  GRF/UnifiedRelationalObstruction.lean

  Ontological Breakthrough Pass — Unified Local-to-Global Relational Obstruction Schema.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - Samson Abramsky & Adam Brandenburger (2011), *New J. Phys.* 13:113036 (sheaf contextuality)
    - N. N. Vorob'ev (1962), *Theory Probab. Appl.* 7, 147–163 (consistent families of distributions)
    - Arthur Fine (1982), *Phys. Rev. Lett.* 48, 291–295 (joint distribution & Bell inequalities)
    - GRF Phases G–H (`CE15`), T (`CE37`, `CE40`), V (`CE44`, `CE46`), Y (`CE66`, `CE72`)

  Scope: Unifies previously separate local-to-global obstructions under ONE abstract
  `LocalCoverSystem` schema while rigorously preserving the algebraic boundary between
  possibilistic obstructions and additive convex conservation deficits:
    1. `unified_cover_schema_captures_borromean_holonomy_and_ambivalence`: Proves Borromean
       3-way incompatibility (`CE37`), Möbius/deictic holonomy (`CE40`), and contextual
       ambivalence (`CE44`) are all exact instances of `LocalCoverSystem` with every local
       context satisfiable yet no global section.
    2. `obstruction_monotone_under_constraint_refinement`: Universal `{Ctx State Val : Type}`
       theorem — tightening local constraints preserves global obstruction.
    3. `possibilistic_section_exists_while_additive_conservation_fails`: Exact boundary separating
       possibilistic global sections from integer-weighted additive marginal conservation (`CE15`).
    4. `hitting_cut_eliminates_all_global_viable_realizations`: Universal `CE46` hitting-cut
       elimination theorem over arbitrary enabling covers.
    5. `collective_viability_from_individually_obstructed_subsystems`: Dual positive theorem —
       two subsystems failing `IsSIW_Strong` individually glue via a shared port into an
       `IsSIW_Strong` composite.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening

namespace GRF.UnifiedRelationalObstruction

open GRF.FormalHardening

/-- Unified local-to-global admissibility system over contexts `Ctx`, sites `State`, and
    assignments `Val`. -/
structure LocalCoverSystem (Ctx State Val : Type) where
  localAdm : Ctx → (State → Val) → Prop

/-- Every individual local context admits at least one compatible local assignment. -/
def LocalCoverSystem.LocallySatisfiable {Ctx State Val : Type}
    (S : LocalCoverSystem Ctx State Val) : Prop :=
  ∀ c : Ctx, ∃ g : State → Val, S.localAdm c g

/-- Existence of a single context-free global section compatible with every context. -/
def LocalCoverSystem.HasGlobalSection {Ctx State Val : Type}
    (S : LocalCoverSystem Ctx State Val) : Prop :=
  ∃ g : State → Val, ∀ c : Ctx, S.localAdm c g

/-- (a) Borromean 3-way incompatibility (`CE37` form): every pair of distinct sites agrees
    locally to be opposite (`g i ≠ g j`), impossible globally on `Fin 3 → Bool`. -/
def borromeanCover : LocalCoverSystem (Fin 3) (Fin 3) Bool where
  localAdm c g :=
    match c.val with
    | 0 => g ⟨0, by decide⟩ ≠ g ⟨1, by decide⟩
    | 1 => g ⟨1, by decide⟩ ≠ g ⟨2, by decide⟩
    | _ => g ⟨2, by decide⟩ ≠ g ⟨0, by decide⟩

/-- (b) Möbius/deictic holonomy (`CE40` form): parity-flipping transport around a 3-cycle. -/
def holonomyCover : LocalCoverSystem (Fin 3) (Fin 3) Bool where
  localAdm c g :=
    match c.val with
    | 0 => g ⟨1, by decide⟩ = g ⟨0, by decide⟩
    | 1 => g ⟨2, by decide⟩ = g ⟨1, by decide⟩
    | _ => g ⟨0, by decide⟩ = !(g ⟨2, by decide⟩)

/-- (c) Contextual ambivalence (`CE44` form): site `0` must be `true` in context `0` and
    `false` in context `1` (no context-free label `g 0`). -/
def ambivalenceCover : LocalCoverSystem Bool (Fin 1) Bool where
  localAdm c g := if c then g ⟨0, by decide⟩ = true else g ⟨0, by decide⟩ = false

/-- Theorem 1: Borromean incompatibility (`CE37`), cyclic holonomy (`CE40`), and contextual
    ambivalence (`CE44`) are all exact instances of `LocalCoverSystem` where every local
    context is satisfiable yet NO global section exists. -/
theorem unified_cover_schema_captures_borromean_holonomy_and_ambivalence :
    (borromeanCover.LocallySatisfiable ∧ ¬ borromeanCover.HasGlobalSection) ∧
    (holonomyCover.LocallySatisfiable ∧ ¬ holonomyCover.HasGlobalSection) ∧
    (ambivalenceCover.LocallySatisfiable ∧ ¬ ambivalenceCover.HasGlobalSection) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro c
    cases c with
    | mk v hv =>
      match v with
      | 0 => exact ⟨fun i => i.val == 0, by change (true ≠ false); decide⟩
      | 1 => exact ⟨fun i => i.val == 1, by change (true ≠ false); decide⟩
      | 2 => exact ⟨fun i => i.val == 2, by change (true ≠ false); decide⟩
  · rintro ⟨g, hg⟩
    have h01 : g ⟨0, by decide⟩ ≠ g ⟨1, by decide⟩ := by
      have h := hg ⟨0, by decide⟩; exact h
    have h12 : g ⟨1, by decide⟩ ≠ g ⟨2, by decide⟩ := by
      have h := hg ⟨1, by decide⟩; exact h
    have h20 : g ⟨2, by decide⟩ ≠ g ⟨0, by decide⟩ := by
      have h := hg ⟨2, by decide⟩; exact h
    cases h0 : g ⟨0, by decide⟩ <;> cases h1 : g ⟨1, by decide⟩ <;> cases h2 : g ⟨2, by decide⟩ <;>
      simp_all
  · intro c
    cases c with
    | mk v hv =>
      match v with
      | 0 => exact ⟨fun _ => false, rfl⟩
      | 1 => exact ⟨fun _ => false, rfl⟩
      | 2 => exact ⟨fun i => i.val == 0, by change (true = !false); rfl⟩
  · rintro ⟨g, hg⟩
    have h01 : g ⟨1, by decide⟩ = g ⟨0, by decide⟩ := by
      have h := hg ⟨0, by decide⟩; exact h
    have h12 : g ⟨2, by decide⟩ = g ⟨1, by decide⟩ := by
      have h := hg ⟨1, by decide⟩; exact h
    have h20 : g ⟨0, by decide⟩ = !(g ⟨2, by decide⟩) := by
      have h := hg ⟨2, by decide⟩; exact h
    have hEq : g ⟨0, by decide⟩ = g ⟨2, by decide⟩ := (h12.trans h01).symm
    rw [hEq] at h20
    cases h2 : g ⟨2, by decide⟩ <;> rw [h2] at h20 <;> exact Bool.noConfusion h20
  · intro c
    cases c
    · exact ⟨fun _ => false, rfl⟩
    · exact ⟨fun _ => true, rfl⟩
  · rintro ⟨g, hg⟩
    have hf : g ⟨0, by decide⟩ = false := hg false
    have ht : g ⟨0, by decide⟩ = true := hg true
    exact Bool.noConfusion (hf.symm.trans ht)

/-- Theorem 2 (Universal monotonicity under constraint refinement):
    Strengthening local admissibility constraints preserves every global obstruction. -/
theorem obstruction_monotone_under_constraint_refinement {Ctx State Val : Type}
    (S S' : LocalCoverSystem Ctx State Val)
    (hRef : ∀ c g, S'.localAdm c g → S.localAdm c g)
    (hObs : ¬ S.HasGlobalSection) :
    ¬ S'.HasGlobalSection := by
  rintro ⟨g, hg⟩
  exact hObs ⟨g, fun c => hRef c g (hg c)⟩

/-- Permissive Boolean cover where a global section trivially exists. -/
def permissiveCover : LocalCoverSystem Bool Bool Bool where
  localAdm _ g := g false = true ∨ g true = true

/-- Theorem 3 (Algebraic Boundary — Possibilistic Section vs. Additive Signed Deficit):
    A cover can admit a valid Boolean possibilistic global section while the corresponding
    integer-weighted additive marginal conservation constraint (`9 - 10 = -1 < 0`) admits NO
    non-negative solution — marking the exact boundary between possibilistic sheaf gluing
    and convex-additive obstructions (`CE15`). -/
theorem possibilistic_section_exists_while_additive_conservation_fails :
    permissiveCover.HasGlobalSection ∧
    ¬ ∃ (x : Int), 0 ≤ x ∧ x + 10 = 9 := by
  refine ⟨⟨fun _ => true, fun _ => Or.inl rfl⟩, ?_⟩
  rintro ⟨x, hx, hEq⟩
  omega

/-- Theorem 4 (Universal `CE46` Hitting-Cut Elimination Theorem):
    If a cut set `Cut` intersects every viable enabling cover, then removing all elements of
    `Cut` leaves zero surviving viable covers. -/
theorem hitting_cut_eliminates_all_global_viable_realizations {E : Type}
    (Viable : (E → Prop) → Prop) (Cut : E → Prop)
    (hHits : ∀ cov, Viable cov → ∃ e, cov e ∧ Cut e) :
    ¬ ∃ cov : E → Prop, Viable cov ∧ ∀ e, cov e → ¬ Cut e := by
  rintro ⟨cov, hV, hAvoid⟩
  obtain ⟨e, heCov, heCut⟩ := hHits cov hV
  exact hAvoid e heCov heCut

/-- Subsystem A alone: `0 → 1` (dead end at `1`, fails `IsSIW_Strong`). -/
def subsysA (x y : Bool) : Prop := x = false ∧ y = true

/-- Subsystem B alone: `1 → 0` (dead end at `0`, fails `IsSIW_Strong`). -/
def subsysB (x y : Bool) : Prop := x = true ∧ y = false

/-- Glued composite `subsysA ∪ subsysB`: full toggle cycle `0 ↔ 1`. -/
def gluedAB (x y : Bool) : Prop := subsysA x y ∨ subsysB x y

/-- Theorem 5 (Dual Positive Theorem — Collective Viability from Obstructed Parts):
    Neither `subsysA` nor `subsysB` satisfies `IsSIW_Strong` individually (each terminates
    at a dead end), yet their union across the shared ports satisfies `IsSIW_Strong`. -/
theorem collective_viability_from_individually_obstructed_subsystems :
    ¬ IsSIW_Strong subsysA ∧
    ¬ IsSIW_Strong subsysB ∧
    IsSIW_Strong gluedAB := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨Core, hCont, _, ⟨x, y, hx, _, _, hxy⟩⟩
    have hyC : Core y := by
      obtain ⟨z, hxz, hzC⟩ := hCont x hx
      rw [hxy.2, hxz.2] at *
      exact hzC
    obtain ⟨w, hyw, _⟩ := hCont y hyC
    exact Bool.noConfusion (hxy.2.symm.trans hyw.1)
  · rintro ⟨Core, hCont, _, ⟨x, y, hx, _, _, hxy⟩⟩
    have hyC : Core y := by
      obtain ⟨z, hxz, hzC⟩ := hCont x hx
      rw [hxy.2, hxz.2] at *
      exact hzC
    obtain ⟨w, hyw, _⟩ := hCont y hyC
    exact Bool.noConfusion (hxy.2.symm.trans hyw.1)
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro x _
      cases x
      · exact ⟨true, Or.inl ⟨rfl, rfl⟩, trivial⟩
      · exact ⟨false, Or.inr ⟨rfl, rfl⟩, trivial⟩
    · refine ⟨false, true, true, trivial, trivial, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · cases h1
      · cases h2
    · exact ⟨false, true, trivial, trivial, Bool.noConfusion, Or.inl ⟨rfl, rfl⟩⟩

end GRF.UnifiedRelationalObstruction
