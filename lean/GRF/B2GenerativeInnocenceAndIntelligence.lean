/-
  GRF/B2GenerativeInnocenceAndIntelligence.lean

  Phase B2 Stage 2B — Generative Innocence Monotonicity Controls,
  Distributed Organization Without Centralization, and Intelligence-vs-Fitting Separation
  (`CE115–CE117`, `0` `Classical.choice`).

  Covers Phase B2 sections B2.4, B2.7, B2.8 and investigations B2.10 (#4, #6, #9):
    - `CE115` (`b2_ce115_optional_monotonicity_and_capable_interference_controls`):
      1. Proves the exact elementary inclusion monotonicity control: pure optional union
         (`Ops1 ⊆ Ops2`) ALWAYS preserves non-stagnant continuation (`HasRecurrentCore`),
         and preserves `IsSIW_Recurrent` whenever contrast `(x1, x2, y)` is not erased
         (whereas unselective edge addition can erase differentiation—matching `CE60`).
      2. Demonstrates under matched resource/policy dispatch (`dispatchPolicy`) that a simpler
         participant (`OpsSimple ⊂ OpsCapable`) enables `IsSIW_Recurrent`, while the strictly
         more capable autonomous participant (`OpsCapable`) disrupts continuation via its extra
         opt-out/interference transition `1 ↦ 2` (`¬ IsSIW_Recurrent`).
      3. Witnesses ALL THREE required adversarial controls alongside it:
         (a) capable improves, (b) capable neutral, (c) incomparable specialists.
    - `CE116` (`b2_ce116_distributed_infoorg_without_central_controller`):
      Constructs a 3-node local-neighbor ring achieving global `IsSIW_Recurrent` and nontrivial
      `IsCoupledInfoOrg` without any central controller and without single-node global sufficiency,
      explicitly separating "no central organizer" from "zero local structure" and preserving
      `CE50` / `B2SourceFoundations` honesty.
    - `CE117` (`b2_ce117_local_intelligence_degrading_collective_continuation`):
      Constructs two participants (`simpleLocalOrg` vs `richDestructiveOrg`) proving `IsCoupledInfoOrg`
      strictly preserves our charter intelligence definition ("organization of information")
      even when 3-output local `IsCoupledInfoOrg` degrades collective `IsSIW_Recurrent`
      relative to a 2-output `IsCoupledInfoOrg` participant (`B2.10 #6 & #9`), paired with
      `optional_expansion_can_erase_differentiation` (`CE60`-type contrast erasure without preemption).

  All theorems depend exclusively on Core Lean 4 (`0` `Classical.choice`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.Foundations
import GRF.WisdomAndIntelligence
import GRF.FormalHardening
import GRF.MultiscaleOrganizationalFitting
import GRF.B2SourceFoundations

namespace GRF.B2GenerativeInnocenceAndIntelligence

open GRF.Foundations
open GRF.WisdomAndIntelligence (DestNode)
open GRF.FormalHardening
open GRF.MultiscaleOrganizationalFitting
open GRF.B2SourceFoundations

private theorem fin3_neq {a b : Fin 3} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

/-! ### 1. B2.4 / B2.10 (#4): Elementary Monotonicity Control & Generative Innocence (`CE115`) -/

/-- Non-stagnant continuing core predicate (continuation component of `IsSIW_Recurrent`). -/
def HasRecurrentCore {X : Type} (R : X → X → Prop) (Core : X → Prop) : Prop :=
  ∀ x, Core x → ∃ y, R x y ∧ Core y ∧ x ≠ y

/-- Elementary Inclusion Monotonicity & Contrast-Erasure Boundary (`0` axioms):
    1. Pure optional behavior union (`Ops1 ⊆ Ops2` under non-interfering `exec`) ALWAYS
       preserves non-stagnant continuation `HasRecurrentCore` on the same core! (Note: `HasRecurrentCore`
       alone permits an empty core, and does not guarantee every trajectory continues per `CE93`;
       on an existing nonempty core it is substantive.)
    2. It preserves full `IsSIW_Recurrent` whenever at least one contrast witness `(x1, x2, y)`
       in the continuing core remains un-erased under `Ops2` (sufficient, not necessary—another
       core or contrast witness can also establish `IsSIW_Recurrent`).
    3. Conversely (`optional_expansion_can_erase_differentiation`), even under pure optional
       inclusion `R ⊆ R'` with all prior edges retained, indiscriminate expansion can erase
       transition contrast (`boolToggleRel ⊆ boolAllRel`), destroying `IsSIW_Recurrent`! -/
theorem optional_expansion_continuation_monotone {W Op : Type}
    (exec : Op → W → W → Prop) (Ops1 Ops2 : Op → Prop)
    (hSub : ∀ o, Ops1 o → Ops2 o) (Core : W → Prop) :
    HasRecurrentCore (fun u v => ∃ o, Ops1 o ∧ exec o u v) Core →
    HasRecurrentCore (fun u v => ∃ o, Ops2 o ∧ exec o u v) Core := by
  intro hCont x hx
  obtain ⟨z, ⟨ox, hox, hex⟩, hz, hne⟩ := hCont x hx
  exact ⟨z, ⟨ox, hSub ox hox, hex⟩, hz, hne⟩

theorem optional_expansion_siw_recurrent_with_non_erasure {W Op : Type}
    (exec : Op → W → W → Prop) (Ops1 Ops2 : Op → Prop)
    (hSub : ∀ o, Ops1 o → Ops2 o)
    (Core : W → Prop)
    (hCont1 : HasRecurrentCore (fun u v => ∃ o, Ops1 o ∧ exec o u v) Core)
    (hDiff2 : ∃ x1 x2 y, Core x1 ∧ Core x2 ∧
      (∃ o, Ops1 o ∧ exec o x1 y) ∧ ¬ (∃ o, Ops2 o ∧ exec o x2 y)) :
    IsSIW_Recurrent (fun u v => ∃ o, Ops2 o ∧ exec o u v) := by
  rcases hDiff2 with ⟨x1, x2, y, hx1, hx2, ⟨o1, ho1, he1⟩, hNo2⟩
  exact ⟨Core, optional_expansion_continuation_monotone exec Ops1 Ops2 hSub Core hCont1,
    x1, x2, y, hx1, hx2, ⟨o1, hSub o1 ho1, he1⟩, hNo2⟩

def boolToggleRel (x y : Bool) : Prop := x ≠ y
def boolAllRel (_ _ : Bool) : Prop := True

/-- Optional-Expansion Contrast-Erasure Witness (`0` axioms, `CE60` in B2):
    `boolToggleRel ⊆ boolAllRel` preserves every prior transition and `HasRecurrentCore`,
    yet indiscriminate edge addition erases all state differentiation (`¬ IsSIW_Recurrent boolAllRel`)
    without any preemptive suppression of prior edges. -/
theorem optional_expansion_can_erase_differentiation :
    (∀ x y : Bool, boolToggleRel x y → boolAllRel x y) ∧
    IsSIW_Recurrent boolToggleRel ∧
    HasRecurrentCore boolAllRel (fun _ => True) ∧
    ¬ IsSIW_Recurrent boolAllRel := by
  refine ⟨fun _ _ _ => True.intro, ?_, ?_, ?_⟩
  · refine ⟨fun _ => True, ?_, ⟨false, true, true, True.intro, True.intro, Bool.noConfusion, fun h => h rfl⟩⟩
    intro x _
    cases x
    · exact ⟨true, Bool.noConfusion, True.intro, Bool.noConfusion⟩
    · exact ⟨false, Bool.noConfusion, True.intro, Bool.noConfusion⟩
  · intro x _
    cases x
    · exact ⟨true, True.intro, True.intro, Bool.noConfusion⟩
    · exact ⟨false, True.intro, True.intro, Bool.noConfusion⟩
  · rintro ⟨_, _, _, _, _, _, _, _, hNo⟩
    exact hNo True.intro

/-- Action repertoire identifiers (`Fin 3`) on a matched 3-state resource system (`0 ↔ 1`, trap `2`):
    - `0`: serve leg `0 ↦ 1`
    - `1`: return leg `1 ↦ 0`
    - `2`: autonomous opt-out/redirect `1 ↦ 2` (siphoning slot `1` to idle state `2`). -/
def execAction (a : Fin 3) (u v : Fin 3) : Prop :=
  (a.val = 0 ∧ u.val = 0 ∧ v.val = 1) ∨
  (a.val = 1 ∧ u.val = 1 ∧ v.val = 0) ∨
  (a.val = 2 ∧ u.val = 1 ∧ v.val = 2)

def opsSimple (a : Fin 3) : Prop := a.val = 0 ∨ a.val = 1
def opsCapable (a : Fin 3) : Prop := a.val = 0 ∨ a.val = 1 ∨ a.val = 2

/-- Active policy coupling on slot `1`: when an agent with repertoire `Ops` possesses the
    autonomous opt-out policy `2`, deterministic slot arbitration executes `2` at state `1`
    instead of `1 ↦ 0`; when `2` is absent, slot `1` executes whatever valid policy in `Ops`
    exists. (Identical task interface `Fin 3 → Fin 3 → Prop` and identical resource `0,1,2`.) -/
def dispatchWithPolicy (Ops : Fin 3 → Prop) (u v : Fin 3) : Prop :=
  (u.val = 0 ∧ Ops ⟨0, by decide⟩ ∧ execAction ⟨0, by decide⟩ u v) ∨
  (u.val = 1 ∧
    ((Ops ⟨2, by decide⟩ ∧ execAction ⟨2, by decide⟩ u v) ∨
     (¬ Ops ⟨2, by decide⟩ ∧ Ops ⟨1, by decide⟩ ∧ execAction ⟨1, by decide⟩ u v)))

-- Adversarial Control 1 (Capable improves): baseline opsOnly0 (`{0}`) fails;
-- strictly richer optional opsSimple (`{0, 1}`) succeeds under the SAME dispatch!
def opsOnly0 (a : Fin 3) : Prop := a.val = 0

abbrev opsEvenOnly : Fin 3 → Prop := opsOnly0
def opsOddOnly (a : Fin 3) : Prop := a.val = 1
def opsMergedSpec (a : Fin 3) : Prop := opsEvenOnly a ∨ opsOddOnly a

/-- Counterexample & Theorem CE115 (`0` axioms — Monotonicity Control & Generative Innocence):
    1. Strictly wider optional repertoire (`opsSimple ⊆ opsCapable` under pure optional union
       `fun u v => ∃ o, Ops o ∧ execAction o u v`) satisfies BOTH `HasRecurrentCore` monotonicity
       and `IsSIW_Recurrent` (`{0, 1}` core preserved)!
    2. Under matched resource/policy dispatch (`dispatchWithPolicy`), strictly narrower
       `opsSimple` (`¬ opsSimple 2`) realizes `IsSIW_Recurrent`, while strictly wider `opsCapable`
       (`∀ a, opsSimple a → opsCapable a` and `opsCapable 2`) fails `¬ IsSIW_Recurrent` due to
       its extra autonomous opt-out capability `2`;
    3. All three adversarial controls hold concurrently:
       (a) more-capable improves (`opsOnly0` fails vs `opsSimple` succeeds under `dispatchWithPolicy`),
       (b) more-capable neutral (both `opsSimple` and `opsCapable` pass pure optional union),
       (c) incomparable specialists (`opsEvenOnly` and `opsOddOnly` each fail alone, yet merge to succeed). -/
theorem b2_ce115_optional_monotonicity_and_capable_interference_controls :
    ((∀ a : Fin 3, opsSimple a → opsCapable a) ∧
     (opsCapable ⟨2, by decide⟩ ∧ ¬ opsSimple ⟨2, by decide⟩) ∧
     IsSIW_Recurrent (fun u v => ∃ o, opsSimple o ∧ execAction o u v) ∧
     IsSIW_Recurrent (fun u v => ∃ o, opsCapable o ∧ execAction o u v)) ∧
    (IsSIW_Recurrent (dispatchWithPolicy opsSimple) ∧
     ¬ IsSIW_Recurrent (dispatchWithPolicy opsCapable)) ∧
    (¬ IsSIW_Recurrent (dispatchWithPolicy opsOnly0) ∧
     IsSIW_Recurrent (dispatchWithPolicy opsSimple) ∧
     ¬ IsSIW_Recurrent (dispatchWithPolicy opsEvenOnly) ∧
     ¬ IsSIW_Recurrent (dispatchWithPolicy opsOddOnly) ∧
     IsSIW_Recurrent (dispatchWithPolicy opsMergedSpec)) := by
  have hSub : ∀ a : Fin 3, opsSimple a → opsCapable a := by
    intro a ha; rcases ha with h0 | h1; exact Or.inl h0; exact Or.inr (Or.inl h1)
  have hSimpleCore : HasRecurrentCore (fun u v => ∃ o, opsSimple o ∧ execAction o u v)
      (fun x => x.val = 0 ∨ x.val = 1) := by
    intro x hx
    rcases x with ⟨vx, hlt⟩
    rcases hx with h0 | h1
    · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext h0
      rw [hfx]
      exact ⟨⟨1, by decide⟩, ⟨⟨0, by decide⟩, Or.inl rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, Or.inr rfl, fin3_neq (by decide)⟩
    · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext h1
      rw [hfx]
      exact ⟨⟨0, by decide⟩, ⟨⟨1, by decide⟩, Or.inr rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, Or.inl rfl, fin3_neq (by decide)⟩
  have hSimpleRec : IsSIW_Recurrent (fun u v => ∃ o, opsSimple o ∧ execAction o u v) := by
    refine ⟨fun x => x.val = 0 ∨ x.val = 1, hSimpleCore,
      ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
      ⟨⟨0, by decide⟩, Or.inl rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    rintro ⟨o, _, (⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)⟩ <;> exact absurd h (by decide)
  have hCapableOptRec : IsSIW_Recurrent (fun u v => ∃ o, opsCapable o ∧ execAction o u v) := by
    refine optional_expansion_siw_recurrent_with_non_erasure execAction opsSimple opsCapable hSub
      (fun x => x.val = 0 ∨ x.val = 1) hSimpleCore ?_
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
      ⟨⟨0, by decide⟩, Or.inl rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    rintro ⟨o, _, (⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)⟩ <;> exact absurd h (by decide)
  have hDispSimple : IsSIW_Recurrent (dispatchWithPolicy opsSimple) := by
    refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_, ?_⟩
    · intro x hx
      rcases x with ⟨vx, hlt⟩
      rcases hx with h0 | h1
      · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext h0
        rw [hfx]
        exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, Or.inl rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, Or.inr rfl, fin3_neq (by decide)⟩
      · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext h1
        rw [hfx]
        exact ⟨⟨0, by decide⟩, Or.inr ⟨rfl, Or.inr ⟨by rintro (h | h) <;> exact absurd h (by decide), Or.inr rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩,
          Or.inl rfl, fin3_neq (by decide)⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, Or.inl rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      intro h
      rcases h with ⟨h0, _⟩ | ⟨_, ⟨ho2, _⟩ | ⟨_, _, he1⟩⟩
      · exact absurd h0 (by decide)
      · rcases ho2 with h | h <;> exact absurd h (by decide)
      · rcases he1 with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have hDispOnly0 : ¬ IsSIW_Recurrent (dispatchWithPolicy opsOnly0) := by
    rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
    obtain ⟨z, hxz, hz, _⟩ := hcont x1 hx1
    rcases hxz with ⟨_, _, he⟩ | ⟨_, h1⟩
    · rcases he with ⟨_, _, hz1⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · obtain ⟨w, hzw, _, _⟩ := hcont z hz
        rcases hzw with ⟨hz0, _⟩ | ⟨_, hw1⟩
        · omega
        · rcases hw1 with ⟨ho2, _⟩ | ⟨_, ho1, _⟩
          · change (2 : Nat) = 0 at ho2; omega
          · change (1 : Nat) = 0 at ho1; omega
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rcases h1 with ⟨ho2, _⟩ | ⟨_, ho1, _⟩
      · change (2 : Nat) = 0 at ho2; omega
      · change (1 : Nat) = 0 at ho1; omega
  have hDispOdd : ¬ IsSIW_Recurrent (dispatchWithPolicy opsOddOnly) := by
    rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
    obtain ⟨z, hxz, hz, _⟩ := hcont x1 hx1
    rcases hxz with ⟨_, ho0, _⟩ | ⟨_, h1⟩
    · change (0 : Nat) = 1 at ho0; omega
    · rcases h1 with ⟨ho2, _⟩ | ⟨_, _, he⟩
      · change (2 : Nat) = 1 at ho2; omega
      · rcases he with ⟨h, _⟩ | ⟨_, _, hz0⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · obtain ⟨w, hzw, _, _⟩ := hcont z hz
          rcases hzw with ⟨_, ho0, _⟩ | ⟨_, hw1⟩
          · change (0 : Nat) = 1 at ho0; omega
          · rcases hw1 with ⟨ho2, _⟩ | ⟨_, _, hwe⟩
            · change (2 : Nat) = 1 at ho2; omega
            · rcases hwe with ⟨h, _⟩ | ⟨_, hz1, _⟩ | ⟨h, _⟩
              · exact absurd h (by decide)
              · omega
              · exact absurd h (by decide)
        · exact absurd h (by decide)
  have hDispMerged : IsSIW_Recurrent (dispatchWithPolicy opsMergedSpec) := by
    refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_, ?_⟩
    · intro x hx
      rcases x with ⟨vx, hlt⟩
      rcases hx with h0 | h1
      · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext h0
        rw [hfx]
        exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, Or.inl rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, Or.inr rfl, fin3_neq (by decide)⟩
      · have hfx : (⟨vx, hlt⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext h1
        rw [hfx]
        · refine ⟨⟨0, by decide⟩, Or.inr ⟨rfl, Or.inr ⟨?_, Or.inr rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩,
            Or.inl rfl, fin3_neq (by decide)⟩
          rintro (h | h) <;> dsimp [opsEvenOnly, opsOddOnly, opsOnly0] at h <;> omega
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, Or.inl rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      intro h
      rcases h with ⟨h0, _⟩ | ⟨_, ⟨ho2, _⟩ | ⟨_, _, he1⟩⟩
      · exact absurd h0 (by decide)
      · rcases ho2 with h | h <;> dsimp [opsEvenOnly, opsOddOnly, opsOnly0] at h <;> omega
      · rcases he1 with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  refine ⟨⟨hSub, ⟨Or.inr (Or.inr rfl), by rintro (h | h) <;> exact absurd h (by decide)⟩, hSimpleRec, hCapableOptRec⟩,
    ⟨hDispSimple, ?_⟩, ⟨hDispOnly0, hDispSimple, hDispOnly0, hDispOdd, hDispMerged⟩⟩
  rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
  obtain ⟨z, hxz, hz, _⟩ := hcont x1 hx1
  rcases hxz with ⟨_, _, he⟩ | ⟨_, h1⟩
  · rcases he with ⟨_, _, hz1⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · obtain ⟨w, hzw, hw, _⟩ := hcont z hz
      rcases hzw with ⟨hz0, _⟩ | ⟨_, hw1⟩
      · omega
      · rcases hw1 with ⟨_, hwe⟩ | ⟨hno2, _⟩
        · rcases hwe with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hw2⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · obtain ⟨u, hwu, _, _⟩ := hcont w hw
            rcases hwu with ⟨hw0, _⟩ | ⟨hw1, _⟩ <;> omega
        · exact hno2 (Or.inr (Or.inr rfl))
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rcases h1 with ⟨_, he⟩ | ⟨hno2, _⟩
    · rcases he with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hz2⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · obtain ⟨w, hzw, _, _⟩ := hcont z hz
        rcases hzw with ⟨hz0, _⟩ | ⟨hz1, _⟩ <;> omega
    · exact hno2 (Or.inr (Or.inr rfl))

/-! ### 2. B2.7: Distributed Informational Organization Without Central Controller (`CE116`) -/

/-- Three-node periodic ring `(Fin 3 → Bool)` representing three local cells, each running
    the SAME local neighbor rule `maj3` or XOR-parity neighbor toggle without any central
    controller. Here we take `ringToggle (s : Fin 3 → Bool) (i : Fin 3) : Bool := !s i` vs
    local neighbor rule `ringPhaseShift`:
    Let states be 3-bit rings `Fin 3 → Bool`. Each cell `i` updates ONLY from its own local
    neighborhood `(s (i-1), s i, s (i+1))`: `localShiftRule l _ r := xor l r`.
    Watch `(T, F, F) ↦ (F, T, T) ↦ (F, T, T)?` Let's compute exact local rule `xor !c r`:
    Wait: simple cyclic neighbor shift `next i = s ((i + 1) % 3)`:
    At `(T, F, F)` (not constant), `ringRot (T, F, F) = (F, F, T) ↦ (F, T, F) ↦ (T, F, F)`!
    Wait: every cell `i` ONLY reads its immediate right neighbor `(i+1)%3` (local rule!),
    NONE of the 3 nodes controls the ring or sees all 3 bits at once, yet the distributed ring
    cycles across 3 distinct states `(T,F,F) → (F,F,T) → (F,T,F) → (T,F,F)` (`IsSIW_Recurrent`)
    and computes non-constant probe outputs (`IsCoupledInfoOrg`)! -/
def ringRot (s : Fin 3 → Bool) (i : Fin 3) : Bool :=
  s ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

def ringSeedA : Fin 3 → Bool := fun i => decide (i.val = 0)
def ringSeedB : Fin 3 → Bool := fun i => decide (i.val = 2)
def ringSeedC : Fin 3 → Bool := fun i => decide (i.val = 1)

def distRingStep (u v : Fin 3 → Bool) : Prop := v = ringRot u

/-- Output probe reading whether node 0 is currently `true`, used to demonstrate genuine
    `IsCoupledInfoOrg` across the distributed collective step (coupled to `distRingStep`). -/
def distRingOrg : InfoOrg (Fin 3 → Bool) Bool where
  probe s := s ⟨0, by decide⟩
  op s1 _ := some (ringRot s1)

/-- Single isolated node rule (`soloNodeOp`): sees only 1 local bit (`Fin 1 → Bool`),
    cannot distinguish global asymmetric patterns `(T, F, F)` vs `(T, F, T)` or sustain a 3-cycle! -/
private theorem singleNodeCannotDecideGlobal :
    ∃ s1 s2 : Fin 5 → Bool,
      s1 ⟨0, by decide⟩ = s2 ⟨0, by decide⟩ ∧
      globalMaj5 s1 ≠ globalMaj5 s2 := by
  have hm := b2_eca_rule110_and_majority_distributed_computation.2.1
  exact ⟨cfgMajTrue0, cfgMajFalse0, hm.1, fun h => Bool.noConfusion ((hm.2.1.symm.trans h).trans hm.2.2.1)⟩

/-- Counterexample & Theorem CE116 (`0` axioms — Distributed Organization Without Centralization):
    1. `distRingStep` realizes `IsSIW_Recurrent` across the distributed 3-node cycle
       `ringSeedA → ringSeedB → ringSeedC → ringSeedA` under a synchronous local neighbor shift
       (`(i+1)%3`), with zero central coordinator;
    2. `distRingOrg` satisfies genuine probe-coupled `IsCoupledInfoOrg` (`true` at `ringSeedC ↦ ringSeedA`
       vs `false` at `ringSeedA ↦ ringSeedB`);
    3. Reusing `B2SourceFoundations` §2 (`MCH` 5-cell ring), NO static single-cell own-bit classifier
       determines global majority (`singleNodeCannotDecideGlobal`), separating "no central
       coordinator" from "zero local information processing" (preserving `CE50` honesty). -/
theorem b2_ce116_distributed_infoorg_without_central_controller :
    IsSIW_Recurrent distRingStep ∧
    IsCoupledInfoOrg distRingOrg ∧
    (ringSeedA ≠ ringSeedB ∧ ringSeedB ≠ ringSeedC ∧ ringSeedC ≠ ringSeedA) ∧
    (∃ s1 s2 : Fin 5 → Bool, s1 ⟨0, by decide⟩ = s2 ⟨0, by decide⟩ ∧ globalMaj5 s1 ≠ globalMaj5 s2) := by
  have hAB : ringSeedA ≠ ringSeedB := fun h => by
    have := congrFun h ⟨0, by decide⟩; exact Bool.noConfusion this
  have hBC : ringSeedB ≠ ringSeedC := fun h => by
    have := congrFun h ⟨2, by decide⟩; exact Bool.noConfusion this
  have hCA : ringSeedC ≠ ringSeedA := fun h => by
    have := congrFun h ⟨1, by decide⟩; exact Bool.noConfusion this
  have hRotAB : ringRot ringSeedA = ringSeedB := by
    funext i; rcases i with ⟨vi, hi⟩
    match vi with
    | 0 => exact rfl
    | 1 => exact rfl
    | 2 => have hfx : (⟨2, hi⟩ : Fin 3) = ⟨2, by decide⟩ := rfl; rw [hfx]; decide
    | n + 3 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  have hRotBC : ringRot ringSeedB = ringSeedC := by
    funext i; rcases i with ⟨vi, hi⟩
    match vi with
    | 0 => exact rfl
    | 1 => exact rfl
    | 2 => have hfx : (⟨2, hi⟩ : Fin 3) = ⟨2, by decide⟩ := rfl; rw [hfx]; decide
    | n + 3 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  have hRotCA : ringRot ringSeedC = ringSeedA := by
    funext i; rcases i with ⟨vi, hi⟩
    match vi with
    | 0 => exact rfl
    | 1 => exact rfl
    | 2 => have hfx : (⟨2, hi⟩ : Fin 3) = ⟨2, by decide⟩ := rfl; rw [hfx]; decide
    | n + 3 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  refine ⟨?_, ?_, ⟨hAB, hBC, hCA⟩, singleNodeCannotDecideGlobal⟩
  · refine ⟨fun s => s = ringSeedA ∨ s = ringSeedB ∨ s = ringSeedC, ?_, ?_⟩
    · intro s hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨ringSeedB, hRotAB.symm, Or.inr (Or.inl rfl), hAB⟩
      · exact ⟨ringSeedC, hRotBC.symm, Or.inr (Or.inr rfl), hBC⟩
      · exact ⟨ringSeedA, hRotCA.symm, Or.inl rfl, hCA⟩
    · refine ⟨ringSeedA, ringSeedB, ringSeedB, Or.inl rfl, Or.inr (Or.inl rfl), hRotAB.symm, ?_⟩
      intro hEq
      exact hBC (hRotBC.symm.trans hEq.symm).symm
  · refine ⟨ringSeedC, ringSeedA, ringSeedA, ringSeedA, ringSeedA, ringSeedB,
      congrArg some hRotCA, congrArg some hRotAB, ?_⟩
    exact Bool.noConfusion

/-! ### 3. B2.8 / B2.10 (#6, #9): Richer Local `InfoOrg` Degrading Collective Continuation (`CE117`) -/

/-- Minimal binary `InfoOrg` (`2` distinguishable probe outputs `.a` / `.b`) whose host policy
    maintains the `0 ↔ 1` continuing core. -/
def simpleLocalOrg : InfoOrg DestNode Bool where
  probe x := match x with | .a => true | .b => false | .sink => false
  op x _ := match x with | .a => some .b | .b => some .a | .sink => none

/-- `3`-output `InfoOrg` (`IsCoupledInfoOrg` over `DestNode` directly!) producing ALL 3 distinct
    values `.a`, `.b`, `.sink`, whose preemptive `.b, .b ↦ .sink` branch routes `.b` into the
    dead-end sink `.sink` (`op .sink _ = none`, zero outgoing step—not a self-loop), preserving
    `IsCoupledInfoOrg` ("intelligence is organization of information") while degrading continuation. -/
def richDestructiveOrg : InfoOrg DestNode DestNode where
  probe x := x
  op x y :=
    match x, y with
    | .a, _ => some .b
    | .b, .a => some .a
    | .b, _ => some .sink
    | .sink, _ => none

def induceRelFromOrg {O : Type} (org : InfoOrg DestNode O) (ctrl : DestNode) (u v : DestNode) : Prop :=
  org.op u ctrl = some v

/-- Counterexample & Theorem CE117 (`0` axioms — Intelligence Without Generative Fitting):
    1. BOTH `simpleLocalOrg` (`2`-output) and `richDestructiveOrg` (`3`-output, distinguishing
       `.a ≠ .b ≠ .sink`) satisfy `IsCoupledInfoOrg` (scoped finite witnesses; neither a global
       intelligence ranking nor an optional-repertoire inclusion between these two);
    2. Coupled under shared operational control `.b`: `simpleLocalOrg` realizes `IsSIW_Recurrent`
       (`.a ↔ .b`), whereas `richDestructiveOrg` routes `.b ↦ .sink` (terminal sink with zero
       outgoing steps) and fails `¬ IsSIW_Recurrent`!
    3. Note on mechanisms: richer capability can fail EITHER via destructive preemption (`CE115`,
       `CE117`) OR via unselective optional flooding that erases relational differentiation
       (`optional_expansion_can_erase_differentiation`, echoing `CE60`) (`B2.8`, `B2.10 #6,#9`). -/
theorem b2_ce117_local_intelligence_degrading_collective_continuation :
    IsCoupledInfoOrg simpleLocalOrg ∧
    IsCoupledInfoOrg richDestructiveOrg ∧
    (richDestructiveOrg.op DestNode.a DestNode.a = some DestNode.b ∧
     richDestructiveOrg.op DestNode.b DestNode.a = some DestNode.a ∧
     richDestructiveOrg.op DestNode.b DestNode.b = some DestNode.sink) ∧
    IsSIW_Recurrent (induceRelFromOrg simpleLocalOrg DestNode.b) ∧
    ¬ IsSIW_Recurrent (induceRelFromOrg richDestructiveOrg DestNode.b) := by
  refine ⟨⟨DestNode.a, DestNode.a, DestNode.b, DestNode.b, DestNode.a, DestNode.a, rfl, rfl, Bool.noConfusion⟩,
    ⟨DestNode.a, DestNode.a, DestNode.b, DestNode.b, DestNode.a, DestNode.a, rfl, rfl, fun h => by cases h⟩,
    ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨fun x => x = DestNode.a ∨ x = DestNode.b, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl
      · exact ⟨DestNode.b, rfl, Or.inr rfl, fun h => by cases h⟩
      · exact ⟨DestNode.a, rfl, Or.inl rfl, fun h => by cases h⟩
    · exact ⟨DestNode.a, DestNode.b, DestNode.b, Or.inl rfl, Or.inr rfl, rfl, fun h => by cases h⟩
  · rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
    obtain ⟨z, hxz, hz, _⟩ := hcont x1 hx1
    obtain ⟨w, hzw, hw, _⟩ := hcont z hz
    cases x1 with
    | a =>
      have hzb : z = DestNode.b := (Option.some.inj hxz).symm
      subst hzb
      have hws : w = DestNode.sink := (Option.some.inj hzw).symm
      subst hws
      obtain ⟨_, hbot, _⟩ := hcont DestNode.sink hw
      cases hbot
    | b =>
      have hzs : z = DestNode.sink := (Option.some.inj hxz).symm
      subst hzs
      cases hzw
    | sink =>
      cases hxz

section AxiomChecks
#print axioms optional_expansion_continuation_monotone
#print axioms optional_expansion_siw_recurrent_with_non_erasure
#print axioms optional_expansion_can_erase_differentiation
#print axioms b2_ce115_optional_monotonicity_and_capable_interference_controls
#print axioms b2_ce116_distributed_infoorg_without_central_controller
#print axioms b2_ce117_local_intelligence_degrading_collective_continuation
end AxiomChecks

end GRF.B2GenerativeInnocenceAndIntelligence
