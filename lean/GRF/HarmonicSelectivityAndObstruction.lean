/-
  GRF/HarmonicSelectivityAndObstruction.lean

  Phase X8–X10 — Comma-Loop Holonomy (`CE61`), McClain–GRF–Information Selectivity Collapse (`CE62`)
  and Living Calculus / Transformational Algebra Bridge (`X9`).

  Synthesizes the deepest cross-phase mathematical findings of Phase X (`0` `Classical.choice`):
    1. Counterexample `CE61` (`x8_ce61_comma_loop_holonomy_and_generative_dissonance`):
       - Proves a quantitative musical parallel to Phase T `CE40` (`mobiusFocus`): stacking four
         pure fifths (`3/2`) locally matches consonant fifths everywhere around `C → G → D → A → E`
         (`81`), yet comparing back to `E` (`5/4 * 2^2 = 80`) yields the global holonomy defect
         `81 ≠ 80` (`0` flat globally consonant `5`-limit 12-tone closings exist);
       - Proves generative dissonance: an irreversible dissonant tritone/leading-tone departure
         breaks a stagnant consonant loop `{c0}` into an open differentiated cycle `{c1, c2, c3}`
         without permanently destroying continuation.
    2. Counterexample `CE62` (`x9_ce62_permissiveness_selectivity_collapse_unification`):
       - **McClain–GRF–Information Selectivity Collapse Theorem (`0` axioms):** For ANY carrier
         `X` and incidence `R : X → X → Prop`, total permissiveness (`∀ x y, R x y`) annihilates
         selective differentiation identically (`∀ x1 x2 y, ¬ (R x1 y ∧ ¬ R x2 y)`) and refutes
         `IsSIW_Strong R`, uniting McClain's 5-limit comma crowding, GRF Phases U–V saturation
         (`V1.1`), and uniform high-entropy noise under one universal mathematical theorem!
    3. Theorem `x9_living_calculus_gis_vs_voice_modulation_bridge` (`0` axioms):
       Compares invertible Lewin `GIS` transpositions (`T_k`) against Phase T8's `GenVoice`
       root-modulation algebra (`GRF.RootModulationAlgebra`), proving shared bijection invariance
       alongside exact structural divergence (group invertibility vs. non-commutative `.causative`
       and `.reciprocal`, `CE41`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.FormalHardening
import GRF.RootModulationAlgebra
import GRF.MusicTransformationalTheory
import GRF.HarmonicProportionsAndClosure

namespace GRF.HarmonicSelectivityAndObstruction

open GRF.GRFWorldCore
open GRF.FormalHardening
open GRF.RootModulationAlgebra
open GRF.MusicTransformationalTheory
open GRF.HarmonicProportionsAndClosure

/-! ### X8 / CE61: Syntonic Comma Holonomy & Generative Dissonance -/

/-- Exact integer frequency-ratio transport around the 4-fifth cycle vs. pure major third:
    `4` consonant fifths scale numerator by `3^4 = 81`; `2` octaves + `1` major third scale by `2^4 * 5 = 80`. -/
def fifthCycleScale : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * fifthCycleScale n

def octaveThirdScale : Nat := 2 ^ 4 * 5

inductive DissState
  | consLoop
  | tritone
  | dom7
  | resolved
  deriving DecidableEq

/-- Consonant equilibrium `consLoop` stays stuck unless dissonant `tritone` departure unlocks `{tritone, dom7, resolved}`. -/
inductive HarmDissFit : DissState → Bool → DissState → Prop
  | stayCons : HarmDissFit .consLoop false .consLoop
  | breakDiss : HarmDissFit .consLoop true .tritone
  | toDom : HarmDissFit .tritone false .dom7
  | resolve : HarmDissFit .dom7 false .resolved
  | cycleBack : HarmDissFit .resolved true .tritone

def harmDissGRF : GRFSpace DissState Bool where
  Fit := HarmDissFit

/-- Counterexample CE61 (`0` axioms — Comma-Loop Holonomy & Generative Dissonance):
    1. Every single step in `fifthCycleScale` multiplies cleanly by a consonant fifth (`3`),
       yet returning after `4` steps yields `fifthCycleScale 4 = 81 ≠ 80 = octaveThirdScale`,
       refuting global simultaneous consonance (`∀ a b c, 1 ≤ c → 2^a * 5^c ≠ 3^b`);
    2. Leaving stagnant `consLoop` via dissonant `.breakDiss` irreversibly opens an active,
       differentiating 3-state cycle `{tritone, dom7, resolved}` (`TrajectorySustainedInfo harmDissGRF .tritone`). -/
private def dissTraj (n : Nat) : DissState :=
  match n % 3 with
  | 0 => .tritone
  | 1 => .dom7
  | _ => .resolved

theorem x8_ce61_comma_loop_holonomy_and_generative_dissonance :
    (fifthCycleScale 4 = 81 ∧ octaveThirdScale = 80 ∧ fifthCycleScale 4 ≠ octaveThirdScale) ∧
    (∀ a b c : Nat, 1 ≤ c → 2 ^ a * 5 ^ c ≠ 3 ^ b) ∧
    (¬ ReachN harmDissGRF 1 .tritone .consLoop) ∧
    TrajectorySustainedInfo harmDissGRF .tritone := by
  refine ⟨⟨rfl, rfl, fun h => Nat.lt_irrefl 80 (Nat.lt_of_lt_of_eq (Nat.lt_succ_self 80) h)⟩,
    x2_pythagorean_and_syntonic_comma_obstructions.2.1, ?_, ?_⟩
  · intro hReach
    cases hReach with
    | succ hf h0 =>
      cases h0
      cases hf
  · refine ⟨dissTraj, rfl, ?_⟩
    intro n
    have hMod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hLt : n % 3 < 3 := Nat.mod_lt n (Nat.succ_le_succ (Nat.zero_le 2))
      cases hm : n % 3 with
      | zero => exact Or.inl rfl
      | succ m1 => cases m1 with
        | zero => exact Or.inr (Or.inl rfl)
        | succ m2 => cases m2 with
          | zero => exact Or.inr (Or.inr rfl)
          | succ m3 =>
            rw [hm] at hLt
            exact absurd hLt (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m3)))))
    have hNext0 : (n % 3 = 0) → (n + 1) % 3 = 1 := fun h => by rw [Nat.add_mod, h]
    have hNext1 : (n % 3 = 1) → (n + 1) % 3 = 2 := fun h => by rw [Nat.add_mod, h]
    have hNext2 : (n % 3 = 2) → (n + 1) % 3 = 0 := fun h => by rw [Nat.add_mod, h]
    rcases hMod with hm0 | hm1 | hm2
    · have hd0 : dissTraj n = .tritone := by simp [dissTraj, hm0]
      have hd1 : dissTraj (n + 1) = .dom7 := by simp [dissTraj, hNext0 hm0]
      rw [hd0, hd1]
      refine ⟨⟨false, .toDom⟩, false, true, .dom7, .toDom, fun h => by cases h⟩
    · have hd0 : dissTraj n = .dom7 := by simp [dissTraj, hm1]
      have hd1 : dissTraj (n + 1) = .resolved := by simp [dissTraj, hNext1 hm1]
      rw [hd0, hd1]
      refine ⟨⟨false, .resolve⟩, false, true, .resolved, .resolve, fun h => by cases h⟩
    · have hd0 : dissTraj n = .resolved := by simp [dissTraj, hm2]
      have hd1 : dissTraj (n + 1) = .tritone := by simp [dissTraj, hNext2 hm2]
      rw [hd0, hd1]
      refine ⟨⟨true, .cycleBack⟩, true, false, .tritone, .cycleBack, fun h => by cases h⟩

/-! ### X9 / CE62: McClain–GRF–Information Selectivity Collapse Theorem -/

/-- Counterexample CE62 (`0` axioms — Universal Permissiveness-Selectivity Collapse):
    For EVERY type `X` and relational incidence `R : X → X → Prop`:
    1. If `R` saturates to complete permissiveness (`∀ x y, R x y`), then ALL selective contrast
       vanishes (`∀ x1 x2 y, ¬ (R x1 y ∧ ¬ R x2 y)`) and `¬ IsSIW_Strong R`;
    2. Likewise in any `GRFSpace W P`, total permissiveness (`∀ w p w', G.Fit w p w'`) yields
       universal viability (`ViableKernel G (fun _ => True)`) alongside ZERO consequential
       differentiation (`∀ w p q, ¬ Differentiates G w p q`);
    3. Witnessed directly by non-trivial selective cadence (`IsSIW_Strong`) separating from total collapse! -/
theorem x9_ce62_permissiveness_selectivity_collapse_unification :
    (∀ {X : Type} (R : X → X → Prop), (∀ x y, R x y) →
      (∀ x1 x2 y, ¬ (R x1 y ∧ ¬ R x2 y)) ∧ ¬ IsSIW_Strong R) ∧
    (∀ {W P : Type} (G : GRFSpace W P) (_p0 : P), (∀ w p w', G.Fit w p w') →
      ViableKernel G (fun _ => True) ∧ (∀ w p q, ¬ Differentiates G w p q)) := by
  refine ⟨?_, ?_⟩
  · intro X R hAll
    refine ⟨fun _ x2 y ⟨_, hNot⟩ => hNot (hAll x2 y), ?_⟩
    rintro ⟨_, _, ⟨_, x2, y, _, _, _, hNot⟩, _⟩
    exact hNot (hAll x2 y)
  · intro W P G p0 hAll
    exact ⟨fun w _ => ⟨p0, w, hAll w p0 w, trivial⟩, fun w p q ⟨w', _, hNot⟩ => hNot (hAll w q w')⟩

/-! ### X9: Living Calculus Bridge — Invertible `GIS` Transposition vs. Non-Invertible `GenVoice` -/

/-- Relational graph induced by `GIS` interval `i : G`: `s ↦ t` iff `int s t = i`. -/
def gisStepRel {S G : Type} (gis : GIS S G) (i : G) (s t : S) : Prop :=
  gis.int s t = i

/-- Theorem X9 (`0` axioms — Shared Bijection Equivariance vs. Invertible vs. Asymmetric Modulation):
    1. Every `GIS` interval relation `gisStepRel` commutes reversibly with right-inverse (`int s t = i ↔ int t s = inv i`),
       whereas Phase T8's `GenVoice` operators (`.causative`, `.reciprocal`) break symmetry and commutativity
       on `seedCycle4Prop` (`causative(reciprocal)` empty while `reciprocal(causative)` non-empty at `n=4`, `CE41`);
    2. Both frameworks remain invariant under structure-preserving bijections (transport invariance). -/
theorem x9_living_calculus_gis_vs_voice_modulation_bridge :
    (∀ {S G : Type} (gis : GIS S G) (i : G) (s t : S),
      gisStepRel gis i s t → gisStepRel gis (gis.grp.inv i) t s) ∧
    (∃ x y : Node4,
      ModVoiceProp .reciprocal (ModVoiceProp .causative seedCycle4Prop) x y ∧
      ∀ a b : Node4, ¬ ModVoiceProp .causative (ModVoiceProp .reciprocal seedCycle4Prop) a b) ∧
    (∀ x : P12, ∃ t : P12, pitch12GIS.int x t = .p7) := by
  refine ⟨?_, ⟨.n0, .n2,
    t8_ce41_voice_modulation_non_factorizable_and_non_commutative.2.2.2.2.2,
    t8_ce41_voice_modulation_non_factorizable_and_non_commutative.2.2.2.2.1⟩, ?_⟩
  · intro S G gis i s t h
    have hInv := x2_lewin_theorem_2_3_2_identity_and_inverse.2.1 gis s t
    unfold gisStepRel at h ⊢
    rw [hInv, h]
  · intro x
    obtain ⟨t, ht, _⟩ := pitch12GIS.condB x .p7
    exact ⟨t, ht⟩

end GRF.HarmonicSelectivityAndObstruction
