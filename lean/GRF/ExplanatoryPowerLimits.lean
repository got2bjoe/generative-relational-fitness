/-
  GRF/ExplanatoryPowerLimits.lean

  Phase N4 — Foundational Explanatory Power & Honest Limits Against Rivals.

  Establishes exact boundaries separating what relational compatibility and
  continuation explain from what Object-First, Information-First, and Law-First
  descriptions presuppose (and what remains underdetermined):
    1. `n4_info_probe_presupposes_selective_compatibility` (`0` axioms):
       Every non-trivial `ConsequentialDiff` induces a selective binary
       compatibility relation (`probe x = probe y`) that must be neither
       everywhere-false (`Compat a a`) nor everywhere-true (`¬ Compat a b`) —
       showing bare informational probes presuppose selective compatibility.
    2. `n4_law_alone_underdetermines_continuation` (`0` axioms):
       Over `(Fin 3, Fin 2)`, two systems `G_loop` and `G_dead` agree identically
       on all 1-step admissibility (`Adm`) AND share the exact same non-empty
       sequential organizing law `op01` (`OrgCompatible`), yet diverge completely
       on further continuation (`FitProj G_loop 0 1` vs `¬ FitProj G_dead 0 1`).
       Thus a compositional law plus 1-step admissibility underdetermines whether
       possibilities stay open to further becoming without an explicit relational-
       fitness / continuation condition.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.Foundations
import GRF.WisdomLogosPolarity

namespace GRF.ExplanatoryPowerLimits

open GRF.Foundations
open GRF.WisdomLogosPolarity

/-- N4.1 (Information-First Presupposes Selective Compatibility, 0 axioms):
    Any consequential difference `cd : ConsequentialDiff X O` induces an equivalence/
    compatibility relation `Compat x y := (cd.probe x = cd.probe y)` that is
    necessarily non-trivial: both compatible pairs and incompatible pairs exist. -/
theorem n4_info_probe_presupposes_selective_compatibility {X O : Type u}
    (cd : ConsequentialDiff X O) :
    let Compat : X → X → Prop := fun x y => cd.probe x = cd.probe y
    (∃ x y : X, Compat x y) ∧ (∃ x y : X, ¬ Compat x y) := by
  refine ⟨⟨cd.witnessA, cd.witnessA, rfl⟩, ⟨cd.witnessA, cd.witnessB, cd.differs⟩⟩

/-- Non-empty sequential organizing operation `op01` over `Fin 2`:
    `op01 0 e₂ = some e₂`, `op01 1 _ = none`. -/
def op01 : Fin 2 → Fin 2 → Option (Fin 2)
  | ⟨0, _⟩, e₂ => some e₂
  | ⟨1, _⟩, _ => none

/-- Continuing ternary relation: from `c = 0`, both `e = 0` and `e = 1` lead back to `0`. -/
def G_loop : GenRel (Fin 3) (Fin 2) :=
  fun c e c' => (c.val = 0 ∧ e.val = 0 ∧ c'.val = 0) ∨ (c.val = 0 ∧ e.val = 1 ∧ c'.val = 0)

/-- Terminal-sink ternary relation: from `c = 0`, `e = 0` loops to `0` while `e = 1`
    terminates into sink `c' = 2` (with zero outgoing transitions from `2`). -/
def G_dead : GenRel (Fin 3) (Fin 2) :=
  fun c e c' => (c.val = 0 ∧ e.val = 0 ∧ c'.val = 0) ∨ (c.val = 0 ∧ e.val = 1 ∧ c'.val = 2)

private theorem g_loop_adm_iff_g_dead_adm (c : Fin 3) (e : Fin 2) :
    Adm G_loop c e ↔ Adm G_dead c e := by
  constructor
  · rintro ⟨_, ⟨hc, he, _⟩ | ⟨hc, he, _⟩⟩
    · exact ⟨⟨0, by decide⟩, Or.inl ⟨hc, he, rfl⟩⟩
    · exact ⟨⟨2, by decide⟩, Or.inr ⟨hc, he, rfl⟩⟩
  · rintro ⟨_, ⟨hc, he, _⟩ | ⟨hc, he, _⟩⟩
    · exact ⟨⟨0, by decide⟩, Or.inl ⟨hc, he, rfl⟩⟩
    · exact ⟨⟨0, by decide⟩, Or.inr ⟨hc, he, rfl⟩⟩

private theorem g_loop_org_op01 : OrgCompatible G_loop op01 := by
  intro e₁ e₂ e₃ hop c
  rcases e₁ with ⟨n1, hn1⟩
  match n1 with
  | 0 =>
    have he3 : e₃ = e₂ := (Option.some.inj hop).symm
    rw [he3]
    constructor
    · rintro ⟨c', ⟨hc, h0, _⟩ | ⟨hc, h1, _⟩⟩
      · exact ⟨⟨0, by decide⟩, Or.inl ⟨hc, rfl, rfl⟩, ⟨⟨0, by decide⟩, Or.inl ⟨rfl, h0, rfl⟩⟩⟩
      · exact ⟨⟨0, by decide⟩, Or.inl ⟨hc, rfl, rfl⟩, ⟨⟨0, by decide⟩, Or.inr ⟨rfl, h1, rfl⟩⟩⟩
    · rintro ⟨c₁, hG, hadm⟩
      rcases hG with ⟨hc, _, hc1⟩ | ⟨_, hne, _⟩
      · rcases hadm with ⟨c₂, ⟨hc1', he0, _⟩ | ⟨hc1', he1, _⟩⟩
        · exact ⟨⟨0, by decide⟩, Or.inl ⟨hc, he0, rfl⟩⟩
        · exact ⟨⟨0, by decide⟩, Or.inr ⟨hc, he1, rfl⟩⟩
      · cases hne
  | 1 => cases hop
  | k + 2 => exact False.elim (Nat.not_le_of_gt hn1 (Nat.le_add_left 2 k))

private theorem g_dead_org_op01 : OrgCompatible G_dead op01 := by
  intro e₁ e₂ e₃ hop c
  rcases e₁ with ⟨n1, hn1⟩
  match n1 with
  | 0 =>
    have he3 : e₃ = e₂ := (Option.some.inj hop).symm
    rw [he3]
    constructor
    · rintro ⟨c', ⟨hc, h0, _⟩ | ⟨hc, h1, _⟩⟩
      · exact ⟨⟨0, by decide⟩, Or.inl ⟨hc, rfl, rfl⟩, ⟨⟨0, by decide⟩, Or.inl ⟨rfl, h0, rfl⟩⟩⟩
      · exact ⟨⟨0, by decide⟩, Or.inl ⟨hc, rfl, rfl⟩, ⟨⟨2, by decide⟩, Or.inr ⟨rfl, h1, rfl⟩⟩⟩
    · rintro ⟨c₁, hG, hadm⟩
      rcases hG with ⟨hc, _, hc1⟩ | ⟨_, hne, _⟩
      · rcases hadm with ⟨c₂, ⟨hc1', he0, _⟩ | ⟨hc1', he1, _⟩⟩
        · exact ⟨⟨0, by decide⟩, Or.inl ⟨hc, he0, rfl⟩⟩
        · exact ⟨⟨2, by decide⟩, Or.inr ⟨hc, he1, rfl⟩⟩
      · cases hne
  | 1 => cases hop
  | k + 2 => exact False.elim (Nat.not_le_of_gt hn1 (Nat.le_add_left 2 k))

/-- N4.2 (Organizing Law + 1-Step Admissibility Underdetermines Continuation, 0 axioms):
    `G_loop` and `G_dead` have IDENTICAL 1-step admissibility (`Adm`) AND both
    realize the exact same non-empty organizing composition `op01` (`op01 0 e = some e`),
    yet `G_loop` stays open to further transitions (`FitProj G_loop 0 1`) while
    `G_dead` hits a terminal dead end (`¬ FitProj G_dead 0 1`).
    Thus law-like sequential composition plus static admissibility cannot determine
    whether possibilities remain open for further becoming without an explicit
    continuation / relational-fitness condition. -/
theorem n4_law_alone_underdetermines_continuation :
    (op01 ⟨0, by decide⟩ ⟨0, by decide⟩ = some ⟨0, by decide⟩) ∧
    (op01 ⟨0, by decide⟩ ⟨1, by decide⟩ = some ⟨1, by decide⟩) ∧
    (∀ c e, Adm G_loop c e ↔ Adm G_dead c e) ∧
    OrgCompatible G_loop op01 ∧
    OrgCompatible G_dead op01 ∧
    FitProj G_loop ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    ¬ FitProj G_dead ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  refine ⟨rfl, rfl, g_loop_adm_iff_g_dead_adm, g_loop_org_op01, g_dead_org_op01, ?_, ?_⟩
  · refine ⟨⟨⟨0, by decide⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    rintro c' (⟨_, _, hc'⟩ | ⟨_, _, hc'⟩)
    · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, Or.inl ⟨hc', rfl, rfl⟩⟩
    · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, Or.inl ⟨hc', rfl, rfl⟩⟩
  · rintro ⟨_, hcont⟩
    rcases hcont ⟨2, by decide⟩ (Or.inr ⟨rfl, rfl, rfl⟩) with ⟨_, _, ⟨h2, _, _⟩ | ⟨h2, _, _⟩⟩
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)

end GRF.ExplanatoryPowerLimits
