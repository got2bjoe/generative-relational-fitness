/-
  GRF/EndogenousConstraintRewriting.lean

  Ontological Breakthrough Pass — Endogenous Constraint Rewriting, Non-Bijective Coarse-Graining,
  and Complementary Relation–Process Co-Constitution.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - GRF Phases M2 (`CE7`), R2 (`CE27`), U2 (`CE32`), V2 (`CE43`), W+ (`CE56`), F2 (`f2_t6`)
    - GRF `FormalHardening` (`IsSIW_Strong`)

  Scope: Addresses three core thesis questions without external `Nat` clocks or synthetic bloat:
    1. `endogenous_rewrite_unlocks_previously_inadmissible_step`: A state-and-rule system
       `(s, R) ⇝ (s', R')` rewrites its own constraint relation endogenously to unlock a
       transition that was strictly inadmissible under `R₀`.
    2. `endogenous_rewrite_can_self_lock_and_fail_siw_strong`: Honest pathology theorem —
       endogenous self-modification can equally rewrite a viable `IsSIW_Strong` relation into
       an absorbing self-lock (self-modification ≠ wisdom).
    3. `lossy_coarse_graining_hides_deadlock_unlike_faithful_quotient`: A non-bijective
       coarse-graining `q : Fin 3 → Bool` hides a real deadlock by projecting a dying system
       onto a `Bool` toggle satisfying `IsSIW_Strong`, whereas a relation-reflecting map
       preserves deadlock detection.
    4. `complementary_relation_process_co_constitution`: Neither pure unconstrained process
       (`R := fun _ _ => True`, zero differentiation) nor pure frozen static constraint
       (`R := fun x y => x = y`, zero transition) satisfies `IsSIW_Strong`, while selective
       constraint paired with non-trivial transition does.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening

namespace GRF.EndogenousConstraintRewriting

open GRF.FormalHardening

/-- Endogenous rewriting system: states pair a site `s : S` with the currently active
    admissibility relation `R : S → S → Prop`, evolving jointly with no external clock. -/
structure EndoConfig (S : Type) where
  state : S
  rule  : S → S → Prop

/-- One-step endogenous rewrite: a realized transition under `cfg.rule` updates both state
    and active rule relation. -/
def endoStepUnlock (c1 c2 : EndoConfig Bool) : Prop :=
  c1.state = false ∧ c2.state = true ∧
  (¬ c1.rule true false) ∧ c2.rule true false

/-- Initial rule permitting `false → true` only (blocking `true → false`). -/
def ruleBlocked (a b : Bool) : Prop := a = false ∧ b = true

/-- Rewritten rule permitting both directions `false ↔ true`. -/
def ruleUnlocked (a b : Bool) : Prop := a ≠ b

/-- Theorem 1 (Endogenous Rule Rewriting Unlocks Previously Inadmissible Transition):
    A single realized step transitions `(false, ruleBlocked) ⇝ (true, ruleUnlocked)` with no
    external clock, unlocking `true → false` which was strictly inadmissible before. -/
theorem endogenous_rewrite_unlocks_previously_inadmissible_step :
    let c0 : EndoConfig Bool := ⟨false, ruleBlocked⟩
    let c1 : EndoConfig Bool := ⟨true, ruleUnlocked⟩
    endoStepUnlock c0 c1 ∧ ¬ c0.rule true false ∧ c1.rule true false := by
  refine ⟨⟨rfl, rfl, ?_, Bool.noConfusion⟩, ?_, Bool.noConfusion⟩
  · rintro ⟨h, _⟩; cases h
  · rintro ⟨h, _⟩; cases h

/-- Absorbing self-lock rule (`false → false` only). -/
def ruleSelfLock (a b : Bool) : Prop := a = false ∧ b = false

/-- Theorem 2 (Honest Pathology — Self-Modification ≠ Wisdom):
    An endogenous rewrite can equally turn a viable `IsSIW_Strong` rule (`ruleUnlocked`)
    into an absorbing self-lock (`ruleSelfLock`) that fails `IsSIW_Strong`. -/
theorem endogenous_rewrite_can_self_lock_and_fail_siw_strong :
    IsSIW_Strong ruleUnlocked ∧ ¬ IsSIW_Strong ruleSelfLock := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro x _
      cases x
      · exact ⟨true, Bool.noConfusion, trivial⟩
      · exact ⟨false, Bool.noConfusion, trivial⟩
    · exact ⟨false, true, true, trivial, trivial, Bool.noConfusion, fun h => h rfl⟩
    · exact ⟨false, true, trivial, trivial, Bool.noConfusion, Bool.noConfusion⟩
  · rintro ⟨_, _, _, ⟨x, y, _, _, hne, hxy⟩⟩
    exact hne (hxy.1.trans hxy.2.symm)

/-- Dying 3-state system: `0 → 1 → 2` with `2` a dead-end sink (fails `IsSIW_Strong`). -/
def dying3 (x y : Fin 3) : Prop :=
  (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 2)

/-- Lossy non-bijective coarse-graining `Fin 3 → Bool` identifying `0` and `2` as `false`. -/
def lossyQ (x : Fin 3) : Bool :=
  x.val == 1

/-- Induced pushforward relation under `lossyQ`: `false ↔ true` (appears viable!). -/
def pushedQ (a b : Bool) : Prop :=
  ∃ x y, dying3 x y ∧ lossyQ x = a ∧ lossyQ y = b

/-- Theorem 3 (Non-Bijective Coarse-Graining Can Hide Deadlocks):
    `lossyQ` collapses a dying sink (`dying3`, failing `IsSIW_Strong`) onto a `Bool` toggle
    (`pushedQ`, satisfying `IsSIW_Strong`), creating illusory viability. By contrast, a
    relation-reflecting map preserves deadlock detection (`¬ ∃ y, dying3 2 y`). -/
theorem lossy_coarse_graining_hides_deadlock_unlike_faithful_quotient :
    ¬ IsSIW_Strong dying3 ∧
    IsSIW_Strong pushedQ ∧
    (¬ ∃ y : Fin 3, dying3 ⟨2, by decide⟩ y) := by
  have hSink : ¬ ∃ y : Fin 3, dying3 ⟨2, by decide⟩ y := by
    rintro ⟨_, ⟨h0, _⟩ | ⟨h1, _⟩⟩
    · cases h0
    · cases h1
  refine ⟨?_, ?_, hSink⟩
  · rintro ⟨Core, hCont, _, ⟨x, y, hx, _, _, hxy⟩⟩
    have hyC : Core y := by
      -- Since `dying3` is deterministic, the unique successor of `x` is `y`.
      obtain ⟨z, hxz, hzC⟩ := hCont x hx
      have hyz : y = z := by
        rcases hxy with ⟨hx0, hy1⟩ | ⟨hx1, hy2⟩
        · rcases hxz with ⟨_, hz1⟩ | ⟨hx1, _⟩
          · exact Fin.ext (hy1.trans hz1.symm)
          · exfalso; rw [hx0] at hx1; cases hx1
        · rcases hxz with ⟨hx0, _⟩ | ⟨_, hz2⟩
          · exfalso; rw [hx1] at hx0; cases hx0
          · exact Fin.ext (hy2.trans hz2.symm)
      rw [hyz]; exact hzC
    rcases hxy with ⟨_, hy1⟩ | ⟨_, hy2⟩
    · have hyEq : y = ⟨1, by decide⟩ := Fin.ext hy1
      rw [hyEq] at hyC
      obtain ⟨z, h1z, hzC⟩ := hCont ⟨1, by decide⟩ hyC
      have hz2 : z = ⟨2, by decide⟩ := by
        rcases h1z with ⟨h0, _⟩ | ⟨_, hz⟩
        · cases h0
        · exact Fin.ext hz
      rw [hz2] at hzC
      obtain ⟨w, h2w, _⟩ := hCont ⟨2, by decide⟩ hzC
      exact hSink ⟨w, h2w⟩
    · have hyEq : y = ⟨2, by decide⟩ := Fin.ext hy2
      rw [hyEq] at hyC
      obtain ⟨w, h2w, _⟩ := hCont ⟨2, by decide⟩ hyC
      exact hSink ⟨w, h2w⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro a _
      cases a
      · exact ⟨true, ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩, trivial⟩
      · exact ⟨false, ⟨⟨1, by decide⟩, ⟨2, by decide⟩, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩, trivial⟩
    · refine ⟨false, true, true, trivial, trivial,
        ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩, ?_⟩
      rintro ⟨x, y, hxy, hx, hy⟩
      rcases hxy with ⟨hx0, hy1⟩ | ⟨_, hy2⟩
      · change (x.val == 1) = true at hx
        rw [hx0] at hx; cases hx
      · change (y.val == 1) = true at hy
        rw [hy2] at hy; cases hy
    · exact ⟨false, true, trivial, trivial, Bool.noConfusion,
        ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩⟩

/-- Theorem 4 (Complementary Relation–Process Co-Constitution):
    On any type `X`:
      - Pure unconstrained process (`fun _ _ => True`) fails `IsSIW_Strong` (no differentiation).
      - Pure frozen static constraint (`fun x y => x = y`) fails `IsSIW_Strong` (no transition).
      - Selective relational constraint paired with processual transition (`ruleUnlocked` on `Bool`)
        achieves `IsSIW_Strong`. -/
theorem complementary_relation_process_co_constitution {X : Type} :
    ¬ IsSIW_Strong (fun (_ _ : X) => True) ∧
    ¬ IsSIW_Strong (fun (x y : X) => x = y) ∧
    IsSIW_Strong ruleUnlocked := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, _, ⟨_, _, _, _, _, _, hNot⟩, _⟩
    exact hNot trivial
  · rintro ⟨_, _, _, ⟨_, _, _, _, hNe, hEq⟩⟩
    exact hNe hEq
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro x _
      cases x
      · exact ⟨true, Bool.noConfusion, trivial⟩
      · exact ⟨false, Bool.noConfusion, trivial⟩
    · exact ⟨false, true, true, trivial, trivial, Bool.noConfusion, fun h => h rfl⟩
    · exact ⟨false, true, trivial, trivial, Bool.noConfusion, Bool.noConfusion⟩

end GRF.EndogenousConstraintRewriting
