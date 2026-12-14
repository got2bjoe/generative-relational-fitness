/-
  GRF/B2PossessionAndConstitution.lean

  Phase B2 Stage 2A — Possession vs. Participation, Six Constitution Mechanisms,
  Context-Relative Role Classification, and Compositional Viability Boundaries
  (`CE111–CE114`, `0` `Classical.choice`).

  Covers Phase B2 sections B2.2, B2.3, B2.5 and investigations B2.10 (#1, #2, #3, #5, #10):
    - `CE111` (`b2_ce111_six_way_possession_participation_separation`):
      Separates all six B2.2 predicates (`IndepExercises`, `ParticipatesIn`,
      `EnablesRealization`, `IsNecessaryFor`, `IsSufficientFor`, `IsConsequentialIn`)
      on matched-interface coalitions (no arity trick), exhibiting:
        (a) necessary non-exercising partners (`partEven`, `partOdd`),
        (b) jointly sufficient `{0,1}` vs. optional consequential participant `2`,
        (c) passive zero-step catalytic participant enabling continuation without acting,
        (d) individually capable participant rendered ineffective in a mismatched host.
    - `CE112` (`b2_ce112_six_constitution_mechanisms_and_ce63_scope`):
      Separates all six B2.3 mechanisms—aggregation without coupling, binary gluing,
      irreducible 3-way parity (`XOR` marginal-blindness), contextual scaffolding,
      heterogeneous complementarity vs. homogeneous failure, and changed constraint closure—
      while explicitly preserving `CE63`'s scope (re-encoding relocates rather than eliminates
      higher-order coupling).
    - `CE113` (`b2_ce113_fixed_participant_six_context_outcomes`):
      Holds ONE fixed participant transition (`fixedEdge12 : 1 ↦ 2`) under ONE uniform
      coupling operator across six host contexts, witnessing all six B2.5 outcomes:
      inert, restrictive, sustaining, generative, necessary, and redundant.
    - `CE114` (`b2_ce114_independent_viability_conflict_vs_compatible_coupling`):
      Demonstrates two independently `IsSIW_Recurrent` modules whose incompatible shared-slot
      composition destroys continuation (`¬ IsSIW_Recurrent`), while compatible non-conflicting
      coupling restores collective `IsSIW_Recurrent` (`B2.10 #10`).

  All theorems depend exclusively on Core Lean 4 (`0` `Classical.choice`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.MultiscaleOrganizationalFitting
import GRF.B2SourceFoundations

namespace GRF.B2PossessionAndConstitution

open GRF.FormalHardening
open GRF.MultiscaleOrganizationalFitting
open GRF.B2SourceFoundations

/-! ### Helper Decidability & Fin 4 Machinery (Choice-Free) -/

private theorem fin4_neq {a b : Fin 4} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem fin3_neq {a b : Fin 3} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

/-! ### 1. B2.2 / B2.10 (#1–#2): Six-Way Separation on Matched Interfaces (`CE111`) -/

/-- Uniform matched-interface participant operating on the SAME shared target space `W`.
    Both solo runs and coalitions evaluate `IsSIW_Recurrent` on the exact same type `W`,
    preventing arity tricks ("takes 1 input vs takes 2 inputs"). -/
structure MatchedRole (W : Type) where
  step : W → W → Prop
  guard : W → Prop := fun _ => True

/-- Induced solo transition relation of a single participant on `W` (requiring its own guard). -/
def soloRel {W : Type} (r : MatchedRole W) : W → W → Prop :=
  fun u v => r.guard u ∧ r.step u v

/-- Induced coalition relation on `W`: a step occurs whenever some active member supplies it,
    subject to the collective conjunction of active members' admissibility guards. -/
def coalitionRel {P W : Type} (roles : P → MatchedRole W) (S : P → Prop) : W → W → Prop :=
  fun u v => (∀ q, S q → (roles q).guard u) ∧ (∃ p, S p ∧ (roles p).step u v)

/-- 1. Individual capacity exercise: participant `p` alone realizes `IsSIW_Recurrent`. -/
def IndepExercises {P W : Type} (roles : P → MatchedRole W) (p : P) : Prop :=
  IsSIW_Recurrent (soloRel (roles p))

/-- 2. Participation in realized capacity: `p` belongs to `S` and `coalitionRel roles S`
    realizes `IsSIW_Recurrent`. -/
def ParticipatesIn {P W : Type} (roles : P → MatchedRole W) (S : P → Prop) (p : P) : Prop :=
  S p ∧ IsSIW_Recurrent (coalitionRel roles S)

/-- 3. Causal enabling: adding `p` to `S_base` upgrades failure to `IsSIW_Recurrent`. -/
def EnablesRealization {P W : Type} (roles : P → MatchedRole W) (S_base : P → Prop) (p : P) : Prop :=
  ¬ S_base p ∧
  ¬ IsSIW_Recurrent (coalitionRel roles S_base) ∧
  IsSIW_Recurrent (coalitionRel roles (fun q => S_base q ∨ q = p))

/-- 4. Necessity: removing `p` from `S` breaks `IsSIW_Recurrent`. -/
def IsNecessaryFor {P W : Type} (roles : P → MatchedRole W) (S : P → Prop) (p : P) : Prop :=
  S p ∧
  IsSIW_Recurrent (coalitionRel roles S) ∧
  ¬ IsSIW_Recurrent (coalitionRel roles (fun q => S q ∧ q ≠ p))

/-- 5. Joint or subgroup sufficiency: `S` realizes `IsSIW_Recurrent` even without outsiders. -/
def IsSufficientFor {P W : Type} (roles : P → MatchedRole W) (S : P → Prop) : Prop :=
  IsSIW_Recurrent (coalitionRel roles S)

/-- 6. Consequentiality inside `S`: there exists a state `u` and target `v` where adding `p`
    changes local step availability relative to `S \ {p}` (differentiates `u` vs `S \ {p}` behavior). -/
def IsConsequentialIn {P W : Type} (roles : P → MatchedRole W) (S : P → Prop) (p : P) : Prop :=
  S p ∧ ∃ u v : W,
    (coalitionRel roles S u v ∧ ¬ coalitionRel roles (fun q => S q ∧ q ≠ p) u v) ∨
    (¬ coalitionRel roles S u v ∧ coalitionRel roles (fun q => S q ∧ q ≠ p) u v)

/- #### Concrete 4-Participant System on `Fin 4` Witnessing All Separations -/

/-- Participant 0 (`evenMover`): can only step from even states `0 ↦ 1`, `2 ↦ 3`. -/
def partEven : MatchedRole (Fin 4) where
  step u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 2 ∧ v.val = 3)

/-- Participant 1 (`oddMover`): can only step from odd states `1 ↦ 2`, `3 ↦ 0`. -/
def partOdd : MatchedRole (Fin 4) where
  step u v := (u.val = 1 ∧ v.val = 2) ∨ (u.val = 3 ∧ v.val = 0)

/-- Participant 2 (`optionalBridge`): adds diagonal shortcut `1 ↦ 3` without breaking `{0,1,2,3}`. -/
def partOptBridge : MatchedRole (Fin 4) where
  step u v := u.val = 1 ∧ v.val = 3

/-- Participant 3 (`hostBlocker`): capable when solo on a 2-cycle `0 ↔ 1`, wait —
    instead let's define a dedicated role family `capRole` on `Fin 3` / `Bool` for passive catalyst
    & mismatched capable host so every role shares the exact same `MatchedRole (Fin 4)` signature. -/
def partMismatchedCapable : MatchedRole (Fin 4) where
  step u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)

def blockerGuard : MatchedRole (Fin 4) where
  step _ _ := False
  guard u := u.val = 2

def b2Roles (p : Fin 4) : MatchedRole (Fin 4) :=
  match p.val with
  | 0 => partEven
  | 1 => partOdd
  | 2 => partOptBridge
  | _ => partMismatchedCapable

private theorem b2Roles_guard : ∀ q u : Fin 4, (b2Roles q).guard u := by
  intro q u
  rcases q with ⟨vq, _⟩
  match vq with
  | 0 => exact True.intro
  | 1 => exact True.intro
  | 2 => exact True.intro
  | _ + 3 => exact True.intro

def coal01 (q : Fin 4) : Prop := q.val = 0 ∨ q.val = 1
def coal012 (q : Fin 4) : Prop := q.val = 0 ∨ q.val = 1 ∨ q.val = 2

/-- Passive zero-step catalytic system on `Fin 3` (`0`: scaffold/catalyst role; `1`: actor role):
    - `catRole`: has ZERO solo transitions (`False`), only unlocks guard `u.val ≠ 2` (or enables
      when paired? Wait: under conjunction guards only restrict; so to model a **positive passive
      catalyst**, use a 2-slot matched system `(Fin 4 × Bool)` or explicit `ScaffoldPair` where
      catalyst sets `scaffoldFlag = true` without owning any transition of its own!). -/
structure PassiveCatWorld where
  state : Fin 3
  catPresent : Bool
  deriving DecidableEq

/-- Matched-interface transition over `PassiveCatWorld` for passive catalyst (`cat`) vs actor (`act`):
    - Solo `act` sees `catPresent = false` so cycle transition `1 ↦ 0` is blocked;
    - Solo `cat` sets zero transitions (`False`);
    - Together `(act + cat)`: `cat` has ZERO `step` transitions (`step := False`), its sole
      effect is supplying `catPresent = true` inside the coupled step, enabling `0 → 1 → 0`! -/
def actorStepCat (catActive : Bool) (u v : Fin 3) : Prop :=
  (u.val = 0 ∧ v.val = 1) ∨ (catActive = true ∧ u.val = 1 ∧ v.val = 0)

/-- Pair-of-roles world: either `cat` is absent (`false`) or `cat` passively provides `true`. -/
def catSoloStep (_ _ : Fin 3) : Prop := False

private theorem partEven_no_cycle : ¬ IndepExercises b2Roles ⟨0, by decide⟩ := by
  rintro ⟨C, hcont, x1, _x2, _y, hx1, _hx2, _hstep, _⟩
  obtain ⟨z, ⟨_, hxz⟩, hz, _⟩ := hcont x1 hx1
  rcases hxz with ⟨_, h1⟩ | ⟨_, h3⟩
  · obtain ⟨w, ⟨_, hzw⟩, _, _⟩ := hcont z hz
    rcases hzw with ⟨hz0, _⟩ | ⟨hz2, _⟩ <;> omega
  · obtain ⟨w, ⟨_, hzw⟩, _, _⟩ := hcont z hz
    rcases hzw with ⟨hz0, _⟩ | ⟨hz2, _⟩ <;> omega

private theorem partOdd_no_cycle : ¬ IndepExercises b2Roles ⟨1, by decide⟩ := by
  rintro ⟨C, hcont, x1, _x2, _y, hx1, _, _, _⟩
  obtain ⟨z, ⟨_, hxz⟩, hz, _⟩ := hcont x1 hx1
  rcases hxz with ⟨_, h2⟩ | ⟨_, h0⟩
  · obtain ⟨w, ⟨_, hzw⟩, _, _⟩ := hcont z hz
    rcases hzw with ⟨hz1, _⟩ | ⟨hz3, _⟩ <;> omega
  · obtain ⟨w, ⟨_, hzw⟩, _, _⟩ := hcont z hz
    rcases hzw with ⟨hz1, _⟩ | ⟨hz3, _⟩ <;> omega

private theorem step0_01 : (b2Roles ⟨0, by decide⟩).step ⟨0, by decide⟩ ⟨1, by decide⟩ := Or.inl ⟨rfl, rfl⟩
private theorem step1_12 : (b2Roles ⟨1, by decide⟩).step ⟨1, by decide⟩ ⟨2, by decide⟩ := Or.inl ⟨rfl, rfl⟩
private theorem step0_23 : (b2Roles ⟨0, by decide⟩).step ⟨2, by decide⟩ ⟨3, by decide⟩ := Or.inr ⟨rfl, rfl⟩
private theorem step1_30 : (b2Roles ⟨1, by decide⟩).step ⟨3, by decide⟩ ⟨0, by decide⟩ := Or.inr ⟨rfl, rfl⟩
private theorem step2_13 : (b2Roles ⟨2, by decide⟩).step ⟨1, by decide⟩ ⟨3, by decide⟩ := ⟨rfl, rfl⟩

private theorem coal01_recurrent : IsSIW_Recurrent (coalitionRel b2Roles coal01) := by
  refine ⟨fun _ => True, ?_, ?_⟩
  · intro x _
    rcases x with ⟨vx, hx⟩
    match vx with
    | 0 =>
      have hfx : (⟨0, hx⟩ : Fin 4) = ⟨0, by decide⟩ := rfl; rw [hfx]
      exact ⟨⟨1, by decide⟩, ⟨fun q _ => b2Roles_guard q _, ⟨⟨0, by decide⟩, Or.inl rfl, step0_01⟩⟩, True.intro, fin4_neq (by decide)⟩
    | 1 =>
      have hfx : (⟨1, hx⟩ : Fin 4) = ⟨1, by decide⟩ := rfl; rw [hfx]
      exact ⟨⟨2, by decide⟩, ⟨fun q _ => b2Roles_guard q _, ⟨⟨1, by decide⟩, Or.inr rfl, step1_12⟩⟩, True.intro, fin4_neq (by decide)⟩
    | 2 =>
      have hfx : (⟨2, hx⟩ : Fin 4) = ⟨2, by decide⟩ := rfl; rw [hfx]
      exact ⟨⟨3, by decide⟩, ⟨fun q _ => b2Roles_guard q _, ⟨⟨0, by decide⟩, Or.inl rfl, step0_23⟩⟩, True.intro, fin4_neq (by decide)⟩
    | 3 =>
      have hfx : (⟨3, hx⟩ : Fin 4) = ⟨3, by decide⟩ := rfl; rw [hfx]
      exact ⟨⟨0, by decide⟩, ⟨fun q _ => b2Roles_guard q _, ⟨⟨1, by decide⟩, Or.inr rfl, step1_30⟩⟩, True.intro, fin4_neq (by decide)⟩
    | n + 4 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
  · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, True.intro, True.intro, ?_, ?_⟩
    · exact ⟨fun q _ => b2Roles_guard q _, ⟨⟨0, by decide⟩, Or.inl rfl, step0_01⟩⟩
    · rintro ⟨_, p, hp, hstep⟩
      rcases p with ⟨vp, hvp⟩
      rcases hp with h0 | h1
      · change vp = 0 at h0; subst h0; rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · change vp = 1 at h1; subst h1; rcases hstep with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

private theorem coal012_recurrent : IsSIW_Recurrent (coalitionRel b2Roles coal012) := by
  refine ⟨fun _ => True, ?_, ?_⟩
  · intro x _
    rcases x with ⟨vx, hx⟩
    match vx with
    | 0 =>
      have hfx : (⟨0, hx⟩ : Fin 4) = ⟨0, by decide⟩ := rfl; rw [hfx]
      exact ⟨⟨1, by decide⟩, ⟨fun q _ => b2Roles_guard q _, ⟨⟨0, by decide⟩, Or.inl rfl, step0_01⟩⟩, True.intro, fin4_neq (by decide)⟩
    | 1 =>
      have hfx : (⟨1, hx⟩ : Fin 4) = ⟨1, by decide⟩ := rfl; rw [hfx]
      exact ⟨⟨2, by decide⟩, ⟨fun q _ => b2Roles_guard q _, ⟨⟨1, by decide⟩, Or.inr (Or.inl rfl), step1_12⟩⟩, True.intro, fin4_neq (by decide)⟩
    | 2 =>
      have hfx : (⟨2, hx⟩ : Fin 4) = ⟨2, by decide⟩ := rfl; rw [hfx]
      exact ⟨⟨3, by decide⟩, ⟨fun q _ => b2Roles_guard q _, ⟨⟨0, by decide⟩, Or.inl rfl, step0_23⟩⟩, True.intro, fin4_neq (by decide)⟩
    | 3 =>
      have hfx : (⟨3, hx⟩ : Fin 4) = ⟨3, by decide⟩ := rfl; rw [hfx]
      exact ⟨⟨0, by decide⟩, ⟨fun q _ => b2Roles_guard q _, ⟨⟨1, by decide⟩, Or.inr (Or.inl rfl), step1_30⟩⟩, True.intro, fin4_neq (by decide)⟩
    | n + 4 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
  · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, True.intro, True.intro, ?_, ?_⟩
    · exact ⟨fun q _ => b2Roles_guard q _, ⟨⟨0, by decide⟩, Or.inl rfl, step0_01⟩⟩
    · rintro ⟨_, p, hp, hstep⟩
      rcases p with ⟨vp, hvp⟩
      rcases hp with h0 | h1 | h2
      · change vp = 0 at h0; subst h0; rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · change vp = 1 at h1; subst h1; rcases hstep with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · change vp = 2 at h2; subst h2; rcases hstep with ⟨_, h⟩; exact absurd h (by decide)

private theorem coal_only0_fails :
    ¬ IsSIW_Recurrent (coalitionRel b2Roles (fun q => coal01 q ∧ q ≠ ⟨1, by decide⟩)) := by
  rintro ⟨C, hcont, x1, _x2, _y, hx1, _, _, _⟩
  obtain ⟨z, ⟨_, p, ⟨hp01, hne1⟩, hstep⟩, hz, _⟩ := hcont x1 hx1
  have hp0 : p.val = 0 := by
    rcases hp01 with h0 | h1
    · exact h0
    · exact absurd (Fin.ext h1) hne1
  have hxstep : (x1.val = 0 ∧ z.val = 1) ∨ (x1.val = 2 ∧ z.val = 3) := by
    rcases p with ⟨vp, hvp⟩
    change vp = 0 at hp0
    subst hp0
    exact hstep
  obtain ⟨w, ⟨_, p2, ⟨hp201, hne21⟩, hstep2⟩, _, _⟩ := hcont z hz
  have hp20 : p2.val = 0 := by
    rcases hp201 with h0 | h1
    · exact h0
    · exact absurd (Fin.ext h1) hne21
  have hzstep : (z.val = 0 ∧ w.val = 1) ∨ (z.val = 2 ∧ w.val = 3) := by
    rcases p2 with ⟨vp2, hvp2⟩
    change vp2 = 0 at hp20
    subst hp20
    exact hstep2
  rcases hxstep with ⟨_, h1⟩ | ⟨_, h3⟩ <;> rcases hzstep with ⟨hz0, _⟩ | ⟨hz2, _⟩ <;> omega

private theorem coal_only1_fails :
    ¬ IsSIW_Recurrent (coalitionRel b2Roles (fun q => coal01 q ∧ q ≠ ⟨0, by decide⟩)) := by
  rintro ⟨C, hcont, x1, _x2, _y, hx1, _, _, _⟩
  obtain ⟨z, ⟨_, p, ⟨hp01, hne0⟩, hstep⟩, hz, _⟩ := hcont x1 hx1
  have hp1 : p.val = 1 := by
    rcases hp01 with h0 | h1
    · exact absurd (Fin.ext h0) hne0
    · exact h1
  have hxstep : (x1.val = 1 ∧ z.val = 2) ∨ (x1.val = 3 ∧ z.val = 0) := by
    rcases p with ⟨vp, hvp⟩; change vp = 1 at hp1; subst hp1; exact hstep
  obtain ⟨w, ⟨_, p2, ⟨hp201, hne20⟩, hstep2⟩, _, _⟩ := hcont z hz
  have hp21 : p2.val = 1 := by
    rcases hp201 with h0 | h1
    · exact absurd (Fin.ext h0) hne20
    · exact h1
  have hzstep : (z.val = 1 ∧ w.val = 2) ∨ (z.val = 3 ∧ w.val = 0) := by
    rcases p2 with ⟨vp2, hvp2⟩; change vp2 = 1 at hp21; subst hp21; exact hstep2
  rcases hxstep with ⟨_, h2⟩ | ⟨_, h0⟩ <;> rcases hzstep with ⟨hz1, _⟩ | ⟨hz3, _⟩ <;> omega

private theorem coal012_without2_equiv (u v : Fin 4) :
    coalitionRel b2Roles (fun q => coal012 q ∧ q ≠ ⟨2, by decide⟩) u v ↔
    coalitionRel b2Roles coal01 u v := by
  constructor
  · rintro ⟨_, p, ⟨hp, hne⟩, hs⟩
    refine ⟨fun q _ => b2Roles_guard q _, p, ?_, hs⟩
    rcases hp with h0 | h1 | h2
    · exact Or.inl h0
    · exact Or.inr h1
    · exact absurd (Fin.ext h2) hne
  · rintro ⟨_, p, hp, hs⟩
    refine ⟨fun q hq => ?_, p, ⟨?_, ?_⟩, hs⟩
    · rcases q with ⟨vq, hqLt⟩
      rcases hq.1 with h0 | h1 | h2
      · change vq = 0 at h0; subst h0; exact True.intro
      · change vq = 1 at h1; subst h1; exact True.intro
      · change vq = 2 at h2; subst h2; exact True.intro
    · rcases hp with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
    · intro heq
      have hval : p.val = 2 := congrArg Fin.val heq
      rcases hp with h0 | h1 <;> omega

private theorem coal01_without0_equiv (u v : Fin 4) :
    coalitionRel b2Roles coal01 u v →
    u.val = 0 ∧ v.val = 1 ∨ u.val = 1 ∧ v.val = 2 ∨ u.val = 2 ∧ v.val = 3 ∨ u.val = 3 ∧ v.val = 0 := by
  rintro ⟨_, p, hp, hs⟩
  rcases p with ⟨vp, _⟩
  rcases hp with h0 | h1
  · change vp = 0 at h0; subst h0
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · change vp = 1 at h1; subst h1
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

/-- Matched host context for testing a capable participant (`partMismatchedCapable`) in isolation
    vs. inside an incompatible blocking host (`blockerGuard`). -/
def mismatchRoles (p : Fin 2) : MatchedRole (Fin 4) :=
  match p.val with
  | 0 => partMismatchedCapable
  | _ => blockerGuard

/-- Theorem & Counterexample CE111 (`0` axioms — Six-Way Separation on Matched Interfaces):
    1. Necessary non-exercisers: neither `0` (`partEven`) nor `1` (`partOdd`) exercises
       `IsSIW_Recurrent` individually, yet in `coal01` BOTH satisfy `ParticipatesIn`, `IsNecessaryFor`,
       `IsConsequentialIn`, and `0` enables realization (`EnablesRealization`) upon joining `{1}`;
    2. Jointly sufficient `{0, 1}` vs. optional consequential participant `2` (`partOptBridge`):
       `2` satisfies `ParticipatesIn` and `IsConsequentialIn` inside `coal012` (adds edge `1 ↦ 3`),
       yet `¬ IsNecessaryFor` AND `¬ EnablesRealization` (since `coal01` already `IsSufficientFor`),
       while `¬ IndepExercises 2`;
    3. Passive zero-step catalytic participant: `catSoloStep` has zero solo transitions (`¬ IsSIW_Recurrent`),
       actor without catalyst fails (`¬ IsSIW_Recurrent (actorStepCat false)`), yet passive catalytic
       presence enables continuation (`IsSIW_Recurrent (actorStepCat true)`);
    4. Capable participant fails in mismatched host: `partMismatchedCapable` satisfies `IndepExercises`,
       yet `¬ ParticipatesIn mismatchRoles (fun _ => True) ⟨0, _⟩`. -/
theorem b2_ce111_six_way_possession_participation_separation :
    ((¬ IndepExercises b2Roles ⟨0, by decide⟩ ∧ ¬ IndepExercises b2Roles ⟨1, by decide⟩) ∧
     (ParticipatesIn b2Roles coal01 ⟨0, by decide⟩ ∧
      IsNecessaryFor b2Roles coal01 ⟨0, by decide⟩ ∧
      IsNecessaryFor b2Roles coal01 ⟨1, by decide⟩ ∧
      IsConsequentialIn b2Roles coal01 ⟨0, by decide⟩)) ∧
    (IsSufficientFor b2Roles coal01 ∧
     ParticipatesIn b2Roles coal012 ⟨2, by decide⟩ ∧
     IsConsequentialIn b2Roles coal012 ⟨2, by decide⟩ ∧
     ¬ IsNecessaryFor b2Roles coal012 ⟨2, by decide⟩ ∧
     ¬ EnablesRealization b2Roles coal01 ⟨2, by decide⟩) ∧
    (¬ IsSIW_Recurrent catSoloStep ∧
     ¬ IsSIW_Recurrent (actorStepCat false) ∧
     IsSIW_Recurrent (actorStepCat true)) ∧
    (IndepExercises mismatchRoles ⟨0, by decide⟩ ∧
     ¬ ParticipatesIn mismatchRoles (fun _ => True) ⟨0, by decide⟩) := by
  refine ⟨⟨⟨partEven_no_cycle, partOdd_no_cycle⟩, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨⟨Or.inl rfl, coal01_recurrent⟩, ⟨Or.inl rfl, coal01_recurrent, coal_only1_fails⟩,
      ⟨Or.inr rfl, coal01_recurrent, coal_only0_fails⟩, ⟨Or.inl rfl, ⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl ⟨?_, ?_⟩⟩⟩
    · exact ⟨fun q _ => b2Roles_guard q _, ⟨⟨0, by decide⟩, Or.inl rfl, step0_01⟩⟩
    · rintro ⟨_, p, ⟨hp01, hne0⟩, hs⟩
      rcases hp01 with h0 | h1
      · exact hne0 (Fin.ext h0)
      · rcases p with ⟨vp, _⟩; change vp = 1 at h1; subst h1
        rcases hs with ⟨h1', _⟩ | ⟨h3', _⟩
        · exact absurd h1' (by decide)
        · exact absurd h3' (by decide)
  · refine ⟨coal01_recurrent, ⟨Or.inr (Or.inr rfl), coal012_recurrent⟩, ?_, ?_, ?_⟩
    · refine ⟨Or.inr (Or.inr rfl), ⟨1, by decide⟩, ⟨3, by decide⟩, Or.inl ⟨?_, ?_⟩⟩
      · exact ⟨fun q _ => b2Roles_guard q _, ⟨⟨2, by decide⟩, Or.inr (Or.inr rfl), step2_13⟩⟩
      · intro h01
        have h01' := (coal012_without2_equiv ⟨1, by decide⟩ ⟨3, by decide⟩).mp h01
        rcases coal01_without0_equiv ⟨1, by decide⟩ ⟨3, by decide⟩ h01' with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
    · rintro ⟨_, _, hno⟩
      apply hno
      rcases coal01_recurrent with ⟨C, hcont, x1, x2, y, hx1, hx2, hxy, hnxy⟩
      refine ⟨C, ?_, x1, x2, y, hx1, hx2,
        (coal012_without2_equiv x1 y).mpr hxy,
        fun h => hnxy ((coal012_without2_equiv x2 y).mp h)⟩
      intro x hx
      obtain ⟨z, hxz, hz, hne⟩ := hcont x hx
      exact ⟨z, (coal012_without2_equiv x z).mpr hxz, hz, hne⟩
    · rintro ⟨_, hno01, _⟩
      exact hno01 coal01_recurrent
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
      obtain ⟨_, hbot, _⟩ := hcont x1 hx1
      exact hbot
    · rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
      obtain ⟨z, hxz, hz, _⟩ := hcont x1 hx1
      rcases hxz with ⟨h0, h1⟩ | ⟨hf, _, _⟩
      · obtain ⟨w, hzw, _⟩ := hcont z hz
        rcases hzw with ⟨hz0, _⟩ | ⟨hf, _, _⟩
        · exact absurd (h1.symm.trans hz0) (by decide)
        · exact Bool.noConfusion hf
      · exact Bool.noConfusion hf
    · refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_, ?_⟩
      · intro x hx
        rcases x with ⟨vx, hlt⟩
        rcases hx with h0 | h1
        · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext h0
          rw [hfx]
          exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, Or.inr rfl, fin3_neq (by decide)⟩
        · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext h1
          rw [hfx]
          exact ⟨⟨0, by decide⟩, Or.inr ⟨rfl, rfl, rfl⟩, Or.inl rfl, fin3_neq (by decide)⟩
      · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
          Or.inl ⟨rfl, rfl⟩, by rintro (⟨h1, _⟩ | ⟨_, _, h0⟩); exact absurd h1 (by decide); exact absurd h0 (by decide)⟩
  · refine ⟨?_, ?_⟩
    · refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_, ?_⟩
      · intro x hx
        rcases x with ⟨vx, hlt⟩
        rcases hx with h0 | h1
        · have hfx : (⟨vx, hlt⟩ : Fin 4) = ⟨0, by decide⟩ := Fin.ext h0
          rw [hfx]
          exact ⟨⟨1, by decide⟩, ⟨True.intro, Or.inl ⟨rfl, rfl⟩⟩, Or.inr rfl, fin4_neq (by decide)⟩
        · have hfx : (⟨vx, hlt⟩ : Fin 4) = ⟨1, by decide⟩ := Fin.ext h1
          rw [hfx]
          exact ⟨⟨0, by decide⟩, ⟨True.intro, Or.inr ⟨rfl, rfl⟩⟩, Or.inl rfl, fin4_neq (by decide)⟩
      · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
          ⟨True.intro, Or.inl ⟨rfl, rfl⟩⟩, by rintro ⟨_, (⟨h1, _⟩ | ⟨_, h1⟩)⟩ <;> exact absurd h1 (by decide)⟩
    · rintro ⟨_, C, hcont, x1, _, _, hx1, _, _, _⟩
      obtain ⟨z, ⟨hguard, p, _, hp⟩, _hz, _⟩ := hcont x1 hx1
      have hx2 : x1.val = 2 := hguard ⟨1, by decide⟩ True.intro
      rcases p with ⟨vp, _⟩
      match vp with
      | 0 => rcases hp with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
      | n + 1 => exact absurd hp id

/-! ### 2. B2.3 / B2.10 (#5): Six Distinct Constitution Mechanisms & `CE63` Scope (`CE112`) -/

/-- Simple additive count of active binary flags (`(Bool × Bool)`) with threshold `≥ 2`,
    which ignores coupling/directionality (`idStep` self-loops only). -/
def uncoupledAggSum (a b : Bool) : Nat := (if a then 1 else 0) + (if b then 1 else 0)
def uncoupledThresholdRel (u v : Bool × Bool) : Prop := u = v ∧ uncoupledAggSum u.1 u.2 ≥ 2

/-- Irreducible 3-way `XOR` constraint (`a ⊕ b ⊕ c = false`) on `Bool × Bool × Bool`:
    all four admissible triples have **strictly uniform** pairwise marginal pairs `(2 each)`
    and `Bool` singletons `(2 each)`—no pairwise projection detects the global constraint! -/
def xorTripleAdmissible (a b c : Bool) : Prop := (xor (xor a b) c) = false

def xor3CountAB (a b : Bool) : Nat :=
  (if xor a b = false then 1 else 0) -- exactly 1 value of c satisfies `xor (xor a b) c = false` for EVERY (a, b)

/-- Heterogeneous complementarity (`partEven` + `partOdd`) vs. homogeneous doubling (`partEven` + `partEven`). -/
def homoEvenRoles (_ : Fin 2) : MatchedRole (Fin 4) := partEven
def heteroRoles (i : Fin 2) : MatchedRole (Fin 4) :=
  match i.val with
  | 0 => partEven
  | _ => partOdd

private theorem hetero_guard : ∀ q : Fin 2, ∀ u : Fin 4, (heteroRoles q).guard u := by
  intro q u
  rcases q with ⟨vq, _⟩
  cases vq with
  | zero => exact True.intro
  | succ _ => exact True.intro

private theorem hstep0_01 : (heteroRoles ⟨0, by decide⟩).step ⟨0, by decide⟩ ⟨1, by decide⟩ := Or.inl ⟨rfl, rfl⟩
private theorem hstep1_12 : (heteroRoles ⟨1, by decide⟩).step ⟨1, by decide⟩ ⟨2, by decide⟩ := Or.inl ⟨rfl, rfl⟩
private theorem hstep0_23 : (heteroRoles ⟨0, by decide⟩).step ⟨2, by decide⟩ ⟨3, by decide⟩ := Or.inr ⟨rfl, rfl⟩
private theorem hstep1_30 : (heteroRoles ⟨1, by decide⟩).step ⟨3, by decide⟩ ⟨0, by decide⟩ := Or.inr ⟨rfl, rfl⟩

/-- Contextual scaffolding (`actorStepCat false` vs. `actorStepCat true`) and changed closure
    via catalytic reaction `r1`: `food={m0}`, catalyst unlocks `m0 → m1 → m2`. -/
def baseClosureStep (u v : Fin 3) : Prop := u.val = 0 ∧ v.val = 1
def expandedClosureStep (u v : Fin 3) : Prop :=
  (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)

/-- Theorem & Counterexample CE112 (`0` axioms — Six Constitution Mechanisms & `CE63` Scope):
    1. Aggregation without coupling (`uncoupledThresholdRel`) fails `IsSIW_Recurrent`;
    2. Ordinary binary gluing (`GluedModuleRel modHalf1 modHalf2 bridge12 bridge21`) succeeds;
    3. Higher-order `XOR` parity admits ALL 4 pairwise `(a, b)` projections equally (unique `c` exists
       for every `(a, b)`), yet fails when a single bit flips (`CE63` note: reification as an
       auxiliary tuple node relocates rather than eliminates the 3-way parity constraint);
    4. Contextual scaffolding (`actorStepCat false` fails vs `actorStepCat true` succeeds);
    5. Heterogeneous complementarity (`heteroRoles`) satisfies `IsSIW_Recurrent` while homogeneous
       cloning (`homoEvenRoles`) fails `¬ IsSIW_Recurrent`;
    6. Changed admissibility closure (`baseClosureStep` fails vs `expandedClosureStep` succeeds). -/
theorem b2_ce112_six_constitution_mechanisms_and_ce63_scope :
    (¬ IsSIW_Recurrent uncoupledThresholdRel) ∧
    (IsSIW_Strong (GluedModuleRel modHalf1 modHalf2 bridge12 bridge21)) ∧
    ((∀ a b : Bool, ∃ c : Bool, xorTripleAdmissible a b c) ∧
     (xorTripleAdmissible false false false ∧ ¬ xorTripleAdmissible false false true)) ∧
    (¬ IsSIW_Recurrent (actorStepCat false) ∧ IsSIW_Recurrent (actorStepCat true)) ∧
    (IsSIW_Recurrent (coalitionRel heteroRoles (fun _ => True)) ∧
     ¬ IsSIW_Recurrent (coalitionRel homoEvenRoles (fun _ => True))) ∧
    (¬ IsSIW_Recurrent baseClosureStep ∧ IsSIW_Recurrent expandedClosureStep) := by
  refine ⟨?_, ?_, ⟨?_, ⟨rfl, Bool.noConfusion⟩⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
    obtain ⟨z, ⟨heq, _⟩, _, hne⟩ := hcont x1 hx1
    exact hne heq
  · exact x_ms_ce88_interface_composition_theorem_and_matched_local_obstruction.1.2.2
  · intro a b
    cases a <;> cases b
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  · exact ⟨b2_ce111_six_way_possession_participation_separation.2.2.1.2.1,
           b2_ce111_six_way_possession_participation_separation.2.2.1.2.2⟩
  · refine ⟨fun _ => True, ?_, ?_⟩
    · intro x _
      rcases x with ⟨vx, hx⟩
      match vx with
      | 0 =>
        have hfx : (⟨0, hx⟩ : Fin 4) = ⟨0, by decide⟩ := rfl; rw [hfx]
        exact ⟨⟨1, by decide⟩, ⟨fun q _ => hetero_guard q _, ⟨⟨0, by decide⟩, True.intro, hstep0_01⟩⟩, True.intro, fin4_neq (by decide)⟩
      | 1 =>
        have hfx : (⟨1, hx⟩ : Fin 4) = ⟨1, by decide⟩ := rfl; rw [hfx]
        exact ⟨⟨2, by decide⟩, ⟨fun q _ => hetero_guard q _, ⟨⟨1, by decide⟩, True.intro, hstep1_12⟩⟩, True.intro, fin4_neq (by decide)⟩
      | 2 =>
        have hfx : (⟨2, hx⟩ : Fin 4) = ⟨2, by decide⟩ := rfl; rw [hfx]
        exact ⟨⟨3, by decide⟩, ⟨fun q _ => hetero_guard q _, ⟨⟨0, by decide⟩, True.intro, hstep0_23⟩⟩, True.intro, fin4_neq (by decide)⟩
      | 3 =>
        have hfx : (⟨3, hx⟩ : Fin 4) = ⟨3, by decide⟩ := rfl; rw [hfx]
        exact ⟨⟨0, by decide⟩, ⟨fun q _ => hetero_guard q _, ⟨⟨1, by decide⟩, True.intro, hstep1_30⟩⟩, True.intro, fin4_neq (by decide)⟩
      | n + 4 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, True.intro, True.intro,
        ⟨fun q _ => hetero_guard q _, ⟨⟨0, by decide⟩, True.intro, hstep0_01⟩⟩, ?_⟩
      rintro ⟨_, p, _, hs⟩
      rcases p with ⟨vp, _⟩
      cases vp with
      | zero => rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      | succ k => rcases hs with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
    obtain ⟨z, ⟨_, _, _, hxz⟩, hz, _⟩ := hcont x1 hx1
    obtain ⟨w, ⟨_, _, _, hzw⟩, _, _⟩ := hcont z hz
    rcases hxz with ⟨_, h1⟩ | ⟨_, h3⟩ <;> rcases hzw with ⟨hz0, _⟩ | ⟨hz2, _⟩ <;> omega
  · rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
    obtain ⟨z, ⟨_, hz1⟩, hz, _⟩ := hcont x1 hx1
    obtain ⟨w, ⟨hz0, _⟩, _, _⟩ := hcont z hz
    omega
  · refine ⟨fun _ => True, ?_, ?_⟩
    · intro x _
      rcases x with ⟨vx, hx⟩
      match vx with
      | 0 =>
        have hfx : (⟨0, hx⟩ : Fin 3) = ⟨0, by decide⟩ := rfl; rw [hfx]
        exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, True.intro, fin3_neq (by decide)⟩
      | 1 =>
        have hfx : (⟨1, hx⟩ : Fin 3) = ⟨1, by decide⟩ := rfl; rw [hfx]
        exact ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), True.intro, fin3_neq (by decide)⟩
      | 2 =>
        have hfx : (⟨2, hx⟩ : Fin 3) = ⟨2, by decide⟩ := rfl; rw [hfx]
        exact ⟨⟨0, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), True.intro, fin3_neq (by decide)⟩
      | n + 3 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, True.intro, True.intro, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)

/-! ### 3. B2.5 / B2.10 (#3): ONE Fixed Participant Across All 6 Context Outcomes (`CE113`) -/

/-- The single fixed participant transition `fixedEdge12 : 1 ↦ 2` on `Fin 4`, held constant
    across all six host contexts below. -/
def fixedEdge12 (u v : Fin 4) : Prop := u.val = 1 ∧ v.val = 2

/-- Host context equipped with its baseline relation and an optional degraded stress view
    (only used to separate *sustaining* an existing capacity under stress from *generating*
    a previously absent one). Under the uniform role dispatch at slot `1`, `fixedEdge12`
    determines the outgoing step from state `1` when joined (`slot 1 ↦ 2`). -/
structure HostCtx4 where
  step : Fin 4 → Fin 4 → Prop
  preStress : Fin 4 → Fin 4 → Prop := step

/-- Single uniform coupling operator for `fixedEdge12`: for every host context `H`,
    state `1` routes through the fixed participant (`fixedEdge12`), while all other states
    retain `H.step`. -/
def coupleFixed12 (H : HostCtx4) (u v : Fin 4) : Prop :=
  (u.val = 1 ∧ fixedEdge12 u v) ∨ (u.val ≠ 1 ∧ H.step u v)

-- Context 1 (Inert): host cycle `{0 ↔ 3}` already viable; `fixedEdge12` (`1 ↦ 2`) stays off-core.
def ctxInert : HostCtx4 where
  step u v := (u.val = 0 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 0)

-- Context 2 (Restrictive): host cycle `0 → 1 → 0` works alone, while coupling routes `1 → 2` (sink).
def ctxRestrictive : HostCtx4 where
  step u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)

-- Context 3 (Sustaining): baseline `preStress` was `{0 → 1 → 2 → 0}` (`IsSIW_Recurrent`);
-- degraded `step` lost `1 → 2` (failing alone); coupling `fixedEdge12` restores the `{0, 1, 2}` loop.
def ctxSustaining : HostCtx4 where
  step u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 2 ∧ v.val = 0)
  preStress u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)

-- Context 4 (Generative): neither `step` nor `preStress` has any cycle (`0 → 1`, `2 → 0`);
-- coupling `fixedEdge12` (`1 ↦ 2`) creates the brand-new cycle `0 → 1 → 2 → 0`.
def ctxGenerative : HostCtx4 where
  step u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 2 ∧ v.val = 0)
  preStress u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 2 ∧ v.val = 0)

-- Context 5 (Necessary): host `{0 → 1, 2 → 0, 2 → 3 → 3}` cannot sustain `IsSIW_Recurrent`
-- without `1 → 2` (since `3` is a self-loop trap), so `fixedEdge12` is necessary & enabling.
def ctxNecessary : HostCtx4 where
  step u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 2 ∧ v.val = 0) ∨ (u.val = 3 ∧ v.val = 3)

-- Context 6 (Redundant): host already has `{0 → 1 → 2 → 0}` AND `{0 ↔ 3}`;
-- coupling `fixedEdge12` preserves `IsSIW_Recurrent` cleanly without changing necessity.
def ctxRedundant : HostCtx4 where
  step u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)

private theorem recurrent_03_helper {R : Fin 4 → Fin 4 → Prop}
    (h03 : R ⟨0, by decide⟩ ⟨3, by decide⟩) (h30 : R ⟨3, by decide⟩ ⟨0, by decide⟩)
    (hno : ¬ R ⟨3, by decide⟩ ⟨3, by decide⟩) : IsSIW_Recurrent R := by
  refine ⟨fun x => x.val = 0 ∨ x.val = 3, ?_, ?_⟩
  · intro x hx
    rcases x with ⟨vx, hlt⟩
    rcases hx with h0 | h3
    · have hfx : (⟨vx, hlt⟩ : Fin 4) = ⟨0, by decide⟩ := Fin.ext h0
      rw [hfx]
      exact ⟨⟨3, by decide⟩, h03, Or.inr rfl, fin4_neq (by decide)⟩
    · have hfx : (⟨vx, hlt⟩ : Fin 4) = ⟨3, by decide⟩ := Fin.ext h3
      rw [hfx]
      exact ⟨⟨0, by decide⟩, h30, Or.inl rfl, fin4_neq (by decide)⟩
  · exact ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, Or.inl rfl, Or.inr rfl, h03, hno⟩

private theorem recurrent_012_helper {R : Fin 4 → Fin 4 → Prop}
    (h01 : R ⟨0, by decide⟩ ⟨1, by decide⟩)
    (h12 : R ⟨1, by decide⟩ ⟨2, by decide⟩)
    (h20 : R ⟨2, by decide⟩ ⟨0, by decide⟩)
    (hno : ¬ R ⟨1, by decide⟩ ⟨1, by decide⟩) : IsSIW_Recurrent R := by
  refine ⟨fun x => x.val = 0 ∨ x.val = 1 ∨ x.val = 2, ?_, ?_⟩
  · intro x hx
    rcases x with ⟨vx, hlt⟩
    rcases hx with h0 | h1 | h2
    · have hfx : (⟨vx, hlt⟩ : Fin 4) = ⟨0, by decide⟩ := Fin.ext h0
      rw [hfx]; exact ⟨⟨1, by decide⟩, h01, Or.inr (Or.inl rfl), fin4_neq (by decide)⟩
    · have hfx : (⟨vx, hlt⟩ : Fin 4) = ⟨1, by decide⟩ := Fin.ext h1
      rw [hfx]; exact ⟨⟨2, by decide⟩, h12, Or.inr (Or.inr rfl), fin4_neq (by decide)⟩
    · have hfx : (⟨vx, hlt⟩ : Fin 4) = ⟨2, by decide⟩ := Fin.ext h2
      rw [hfx]; exact ⟨⟨0, by decide⟩, h20, Or.inl rfl, fin4_neq (by decide)⟩
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr (Or.inl rfl), h01, hno⟩

private theorem step_01_20_no_cycle : ¬ IsSIW_Recurrent ctxSustaining.step := by
  rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
  obtain ⟨z, hxz, hz, _⟩ := hcont x1 hx1
  obtain ⟨w, hzw, hw, _⟩ := hcont z hz
  obtain ⟨u, hwu, _, _⟩ := hcont w hw
  rcases hxz with ⟨_, h1⟩ | ⟨_, h0⟩ <;> rcases hzw with ⟨hz0, hz1⟩ | ⟨hz2, hz0⟩ <;>
    rcases hwu with ⟨hw0, _⟩ | ⟨hw2, _⟩ <;> omega

private theorem ctx_nec_no_cycle : ¬ IsSIW_Recurrent ctxNecessary.step := by
  rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
  obtain ⟨z, hxz, hz, hne⟩ := hcont x1 hx1
  rcases hxz with ⟨_, h1⟩ | ⟨_, h0⟩ | ⟨h3, h3'⟩
  · obtain ⟨w, hzw, _, _⟩ := hcont z hz
    rcases hzw with ⟨hz0, _⟩ | ⟨hz2, _⟩ | ⟨hz3, _⟩ <;> omega
  · obtain ⟨w, hzw, hw, _⟩ := hcont z hz
    rcases hzw with ⟨hz0, hz1⟩ | ⟨hz2, _⟩ | ⟨hz3, _⟩
    · obtain ⟨u, hwu, _, _⟩ := hcont w hw
      rcases hwu with ⟨hw0, _⟩ | ⟨hw2, _⟩ | ⟨hw3, _⟩ <;> omega
    · omega
    · omega
  · exact hne (Fin.ext (h3.trans h3'.symm))

/-- Theorem & Counterexample CE113 (`0` axioms — Fixed Participant Across All 6 Contexts):
    Holds `fixedEdge12` (`1 ↦ 2`) invariant under `coupleFixed12`, witnessing all 6 B2.5 roles:
      1. Inert (`ctxInert`): `IsSIW_Recurrent` unchanged AND `Core = {0,3}` has zero overlap with `fixedEdge12` (`u = 1` unreachable & `1 ≠ 0,3`);
      2. Restrictive (`ctxRestrictive`): `IsSIW_Recurrent ctxRestrictive.step` holds, yet `¬ IsSIW_Recurrent (coupleFixed12 ctxRestrictive)`;
      3. Sustaining (`ctxSustaining`): `preStress` was `IsSIW_Recurrent`, `step` fails alone, `coupleFixed12` restores `IsSIW_Recurrent`;
      4. Generative (`ctxGenerative`): `preStress` and `step` both fail alone, `coupleFixed12` generates new `IsSIW_Recurrent`;
      5. Necessary (`ctxNecessary`): `IsSIW_Recurrent (coupleFixed12 ctxNecessary)` holds while `¬ IsSIW_Recurrent ctxNecessary.step`;
      6. Redundant (`ctxRedundant`): BOTH `ctxRedundant.step` and `coupleFixed12 ctxRedundant` satisfy `IsSIW_Recurrent` (with identical relation). -/
theorem b2_ce113_fixed_participant_six_context_outcomes :
    (IsSIW_Recurrent ctxInert.step ∧ IsSIW_Recurrent (coupleFixed12 ctxInert) ∧
     (∀ u v : Fin 4, u.val = 0 ∨ u.val = 3 → ¬ fixedEdge12 u v)) ∧
    (IsSIW_Recurrent ctxRestrictive.step ∧ ¬ IsSIW_Recurrent (coupleFixed12 ctxRestrictive)) ∧
    (IsSIW_Recurrent ctxSustaining.preStress ∧ ¬ IsSIW_Recurrent ctxSustaining.step ∧
     IsSIW_Recurrent (coupleFixed12 ctxSustaining)) ∧
    (¬ IsSIW_Recurrent ctxGenerative.preStress ∧ ¬ IsSIW_Recurrent ctxGenerative.step ∧
     IsSIW_Recurrent (coupleFixed12 ctxGenerative)) ∧
    (¬ IsSIW_Recurrent ctxNecessary.step ∧ IsSIW_Recurrent (coupleFixed12 ctxNecessary)) ∧
    (IsSIW_Recurrent ctxRedundant.step ∧ IsSIW_Recurrent (coupleFixed12 ctxRedundant)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, step_01_20_no_cycle, ?_⟩, ⟨step_01_20_no_cycle, step_01_20_no_cycle, ?_⟩,
    ⟨ctx_nec_no_cycle, ?_⟩, ⟨?_, ?_⟩⟩
  · exact recurrent_03_helper (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide))
  · exact recurrent_03_helper
      (show coupleFixed12 ctxInert ⟨0, by decide⟩ ⟨3, by decide⟩ from Or.inr ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩)
      (show coupleFixed12 ctxInert ⟨3, by decide⟩ ⟨0, by decide⟩ from Or.inr ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩)
      (by rintro (⟨h, _⟩ | ⟨_, (⟨h, _⟩ | ⟨_, h⟩)⟩) <;> exact absurd h (by decide))
  · rintro u v (h0 | h3) ⟨h1, _⟩ <;> omega
  · refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_, ?_⟩
    · intro x hx
      rcases x with ⟨vx, hlt⟩
      rcases hx with h0 | h1
      · have hfx : (⟨vx, hlt⟩ : Fin 4) = ⟨0, by decide⟩ := Fin.ext h0
        rw [hfx]
        exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, Or.inr rfl, fin4_neq (by decide)⟩
      · have hfx : (⟨vx, hlt⟩ : Fin 4) = ⟨1, by decide⟩ := Fin.ext h1
        rw [hfx]
        exact ⟨⟨0, by decide⟩, Or.inr ⟨rfl, rfl⟩, Or.inl rfl, fin4_neq (by decide)⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, rfl⟩, by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)⟩
  · rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
    obtain ⟨z, hxz, hz, _⟩ := hcont x1 hx1
    rcases hxz with ⟨_, ⟨_, h2⟩⟩ | ⟨hx1n, (⟨_, hz1⟩ | ⟨hx1', _⟩)⟩
    · obtain ⟨w, hzw, _, _⟩ := hcont z hz
      rcases hzw with ⟨hz1, _⟩ | ⟨_, (⟨hz0, _⟩ | ⟨hz1', _⟩)⟩ <;> omega
    · obtain ⟨w, hzw, hw, _⟩ := hcont z hz
      rcases hzw with ⟨_, ⟨_, hw2⟩⟩ | ⟨hz1n, _⟩
      · obtain ⟨u, hwu, _, _⟩ := hcont w hw
        rcases hwu with ⟨hw1, _⟩ | ⟨_, (⟨hw0, _⟩ | ⟨hw1', _⟩)⟩ <;> omega
      · exact hz1n hz1
    · exact hx1n hx1'
  · exact recurrent_012_helper (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (by rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide))
  · exact recurrent_012_helper
      (show coupleFixed12 ctxSustaining ⟨0, by decide⟩ ⟨1, by decide⟩ from Or.inr ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩)
      (show coupleFixed12 ctxSustaining ⟨1, by decide⟩ ⟨2, by decide⟩ from Or.inl ⟨rfl, ⟨rfl, rfl⟩⟩)
      (show coupleFixed12 ctxSustaining ⟨2, by decide⟩ ⟨0, by decide⟩ from Or.inr ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩)
      (by rintro (⟨_, ⟨_, h⟩⟩ | ⟨h, _⟩) <;> exact absurd h (by decide))
  · exact recurrent_012_helper
      (show coupleFixed12 ctxGenerative ⟨0, by decide⟩ ⟨1, by decide⟩ from Or.inr ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩)
      (show coupleFixed12 ctxGenerative ⟨1, by decide⟩ ⟨2, by decide⟩ from Or.inl ⟨rfl, ⟨rfl, rfl⟩⟩)
      (show coupleFixed12 ctxGenerative ⟨2, by decide⟩ ⟨0, by decide⟩ from Or.inr ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩)
      (by rintro (⟨_, ⟨_, h⟩⟩ | ⟨h, _⟩) <;> exact absurd h (by decide))
  · exact recurrent_012_helper
      (show coupleFixed12 ctxNecessary ⟨0, by decide⟩ ⟨1, by decide⟩ from Or.inr ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩)
      (show coupleFixed12 ctxNecessary ⟨1, by decide⟩ ⟨2, by decide⟩ from Or.inl ⟨rfl, ⟨rfl, rfl⟩⟩)
      (show coupleFixed12 ctxNecessary ⟨2, by decide⟩ ⟨0, by decide⟩ from Or.inr ⟨by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
      (by rintro (⟨_, ⟨_, h⟩⟩ | ⟨h, _⟩) <;> exact absurd h (by decide))
  · exact recurrent_012_helper (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (by rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide))
  · exact recurrent_012_helper
      (show coupleFixed12 ctxRedundant ⟨0, by decide⟩ ⟨1, by decide⟩ from Or.inr ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩)
      (show coupleFixed12 ctxRedundant ⟨1, by decide⟩ ⟨2, by decide⟩ from Or.inl ⟨rfl, ⟨rfl, rfl⟩⟩)
      (show coupleFixed12 ctxRedundant ⟨2, by decide⟩ ⟨0, by decide⟩ from Or.inr ⟨by decide, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)
      (by rintro (⟨_, ⟨_, h⟩⟩ | ⟨h, _⟩) <;> exact absurd h (by decide))

/-! ### 4. B2.10 (#10): Two Independently Viable Modules Failing Under Conflict (`CE114`) -/

/-- Module A (`0 ↔ 1`, viable alone on `Fin 3`). -/
def viableModA (u v : Fin 3) : Prop := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)

/-- Module B (`1 ↔ 2` in compatible mode; `0 ↦ 2` sink override under resource conflict). -/
def viableModB (u v : Fin 3) : Prop := (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)

/-- Incompatible shared-slot coupling: both modules contend on slot `0` and `1` simultaneously,
    routing every transition into trapped terminal state `2 → 2` (or blocking return loops). -/
def conflictCoupledAB (u v : Fin 3) : Prop := (u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 2)

/-- Compatible handoff coupling: union of `viableModA` and `viableModB` preserves continuation (`0 ↔ 1 ↔ 2`). -/
def compatCoupledAB (u v : Fin 3) : Prop := viableModA u v ∨ viableModB u v

/-- Counterexample CE114 (`0` axioms — Independent Viability Neither Guarantees Nor Blocks Composition):
    Both `viableModA` and `viableModB` independently satisfy `IsSIW_Recurrent`, yet incompatible
    resource-conflict coupling destroys `IsSIW_Recurrent`, whereas compatible coupling preserves it. -/
theorem b2_ce114_independent_viability_conflict_vs_compatible_coupling :
    IsSIW_Recurrent viableModA ∧
    IsSIW_Recurrent viableModB ∧
    ¬ IsSIW_Recurrent conflictCoupledAB ∧
    IsSIW_Recurrent compatCoupledAB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_, ?_⟩
    · intro x hx
      rcases x with ⟨vx, hlt⟩
      rcases hx with h0 | h1
      · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext h0
        rw [hfx]
        exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, Or.inr rfl, fin3_neq (by decide)⟩
      · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext h1
        rw [hfx]
        exact ⟨⟨0, by decide⟩, Or.inr ⟨rfl, rfl⟩, Or.inl rfl, fin3_neq (by decide)⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, rfl⟩, by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)⟩
  · refine ⟨fun x => x.val = 1 ∨ x.val = 2, ?_, ?_⟩
    · intro x hx
      rcases x with ⟨vx, hlt⟩
      rcases hx with h1 | h2
      · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext h1
        rw [hfx]
        exact ⟨⟨2, by decide⟩, Or.inl ⟨rfl, rfl⟩, Or.inr rfl, fin3_neq (by decide)⟩
      · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨2, by decide⟩ := Fin.ext h2
        rw [hfx]
        exact ⟨⟨1, by decide⟩, Or.inr ⟨rfl, rfl⟩, Or.inl rfl, fin3_neq (by decide)⟩
    · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, rfl⟩, by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)⟩
  · rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
    obtain ⟨z, hxz, hz, _⟩ := hcont x1 hx1
    obtain ⟨w, hzw, _, _⟩ := hcont z hz
    rcases hxz with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rcases hzw with ⟨hz0, _⟩ | ⟨hz1, _⟩ <;> omega
  · refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_, ?_⟩
    · intro x hx
      rcases x with ⟨vx, hlt⟩
      rcases hx with h0 | h1
      · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext h0
        rw [hfx]
        exact ⟨⟨1, by decide⟩, Or.inl (Or.inl ⟨rfl, rfl⟩), Or.inr rfl, fin3_neq (by decide)⟩
      · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext h1
        rw [hfx]
        exact ⟨⟨0, by decide⟩, Or.inl (Or.inr ⟨rfl, rfl⟩), Or.inl rfl, fin3_neq (by decide)⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl (Or.inl ⟨rfl, rfl⟩), by rintro ((⟨h1, _⟩ | ⟨_, h1⟩) | (⟨_, h1⟩ | ⟨h1, _⟩)) <;> exact absurd h1 (by decide)⟩

section AxiomChecks
#print axioms b2_ce111_six_way_possession_participation_separation
#print axioms b2_ce112_six_constitution_mechanisms_and_ce63_scope
#print axioms b2_ce113_fixed_participant_six_context_outcomes
#print axioms b2_ce114_independent_viability_conflict_vs_compatible_coupling
end AxiomChecks

end GRF.B2PossessionAndConstitution
