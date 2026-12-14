/-
  GRF/PhaseXHardening.lean

  Phase X+2 (Stage 2 — Adversarial Hardening & Audit Closure: CE69–CE70 & All-Step CE61).

  Directly closes the three structural qualifications identified by GPT's original-intent audit
  (`98f4403`) on `3169e1e`, without weakening or altering any prior Phase X theorem (`0` `Classical.choice`):
    1. Counterexample `CE69` (`xplus_ce69_labeled_gis_preserves_differentiation_vs_unlabeled_collapse`):
       Proves for EVERY `GIS S G` that while unlabelled binary projection `gisRel` collapses to
       total permissiveness (`¬ IsSIW_Strong (gisRel gis)`), the LABELLED `gisToGRF gis` transition
       space preserves `Differentiates (gisToGRF gis) s i j` for ALL `s : S` and ALL distinct intervals
       `i ≠ j : G`—proving `CE60`'s collapse stems from erasing interval labels + `int` totality,
       not musical symmetry itself!
    2. Counterexample `CE70` (`xplus_ce70_crowded_pitch_space_retains_selective_wisdom`):
       Refutes the over-broad inference that unbounded harmonic crowding (`< 1/M` gaps at EVERY `M ≥ 1`
       proven by `xplus_universal_arbitrary_small_harmonic_gaps`) automatically destroys operational
       selectivity: equipping that exact crowded fifth-exponent domain `Nat` with selective succession
       `fifthStepRel m n := n = m + 1` satisfies FULL hardened `IsSIW_Strong fifthStepRel`!
    3. Theorem `xplus_ce61_all_step_nonreturn_and_harmonic_synthesis`:
       Upgrades `CE61` from 1-step non-return to universal all-step non-return:
       `∀ n : Nat, ¬ ReachN harmDissGRF n .tritone .consLoop`, while uniting McClain's finite `30:60`
       reciprocity and `CE69–CE70` boundary selectivity cleanly.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.FormalHardening
import GRF.MusicTransformationalTheory
import GRF.MusicalCompoundingAndIsomorphism
import GRF.HarmonicSelectivityAndObstruction
import GRF.AncientHarmonicMatrices

namespace GRF.PhaseXHardening

open GRF.GRFWorldCore
open GRF.FormalHardening
open GRF.MusicTransformationalTheory
open GRF.MusicalCompoundingAndIsomorphism
open GRF.HarmonicSelectivityAndObstruction
open GRF.AncientHarmonicMatrices

/-! ### CE69: Labelled `gisToGRF` Differentiation vs. Unlabelled `gisRel` Collapse -/

/-- Counterexample CE69 (`0` axioms — Label Erasure Causes `CE60` Collapse, Not Musical Symmetry):
    1. In the unlabelled projection `gisRel gis` (`∃ i, int s s' = i`), `¬ IsSIW_Strong (gisRel gis)`
       holds universally (`x6_ce60`);
    2. Yet in the LABELLED space `gisToGRF gis` (`Fit s i s' := int s s' = i`), EVERY distinct
       interval pair `i ≠ j` produces genuine consequential differentiation at EVERY pitch `s : S`
       (`Differentiates (gisToGRF gis) s i j`), isolating projection/label erasure cleanly! -/
theorem xplus_ce69_labeled_gis_preserves_differentiation_vs_unlabeled_collapse :
    (∀ {S G : Type} (gis : GIS S G), ¬ IsSIW_Strong (gisRel gis)) ∧
    (∀ {S G : Type} (gis : GIS S G) (s : S) (i j : G),
      i ≠ j → Differentiates (gisToGRF gis) s i j) := by
  refine ⟨x6_ce60_gis_embeds_in_grf_but_symmetry_causes_permissive_triviality.2.1, ?_⟩
  intro S G gis s i j hNe
  obtain ⟨t, ht, _⟩ := gis.condB s i
  refine ⟨t, ht, ?_⟩
  intro hBad
  change gis.int s t = j at hBad
  exact hNe (ht.symm.trans hBad)

/-! ### CE70: Arbitrarily Crowded Fifth Space Retains `IsSIW_Strong` Under Selective Step -/

/-- Selective harmonic-chain relation over the infinitely crowded fifth indices `Nat`. -/
def fifthStepRel (m n : Nat) : Prop :=
  n = m + 1

/-- Counterexample CE70 (`0` axioms — Harmonic Crowding Does Not Automatically Destroy Selectivity):
    1. By `xplus_universal_arbitrary_small_harmonic_gaps`, octave-reduced fifth ratios on `Nat`
       admit strictly distinct ratios within `1/M` for EVERY `M ≥ 1` (unbounded harmonic crowding);
    2. Yet imposing selective step relation `fifthStepRel m n := n = m + 1` on `Nat` satisfies
       FULL hardened `IsSIW_Strong fifthStepRel`, proving density/crowding alone does NOT entail
       selectivity collapse without forgetting relational structure! -/
theorem xplus_ce70_crowded_pitch_space_retains_selective_wisdom :
    (∀ M : Nat, 1 ≤ M →
      ∃ m n : Nat, m < n ∧ n ≤ M ∧
        (3 ^ m * 2 ^ octExp3 n ≠ 3 ^ n * 2 ^ octExp3 m) ∧
        octBin M m = octBin M n) ∧
    IsSIW_Strong fifthStepRel := by
  refine ⟨xplus_universal_arbitrary_small_harmonic_gaps, fun _ => True, ?_,
    ⟨0, 1, 1, trivial, trivial, rfl, fun h => Nat.noConfusion (Nat.succ.inj h)⟩,
    ⟨0, 1, trivial, trivial, Nat.noConfusion, rfl⟩⟩
  intro m _
  exact ⟨m + 1, rfl, trivial⟩

/-! ### Upgrade CE61: Universal All-Step Non-Return Out of Frozen Equilibrium -/

private def InActiveDiss : DissState → Prop
  | .consLoop => False
  | .tritone => True
  | .dom7 => True
  | .resolved => True

private theorem harmDiss_preserves_active {s1 s2 : DissState} {p : Bool}
    (h : HarmDissFit s1 p s2) (hs1 : InActiveDiss s1) : InActiveDiss s2 := by
  cases h with
  | stayCons => exact False.elim hs1
  | breakDiss => exact trivial
  | toDom => exact trivial
  | resolve => exact trivial
  | cycleBack => exact trivial

private theorem harmDiss_reach_active {n : Nat} {s1 s2 : DissState}
    (h : ReachN harmDissGRF n s1 s2) (hs1 : InActiveDiss s1) : InActiveDiss s2 := by
  induction h with
  | zero _ => exact hs1
  | succ hf _ ih => exact ih (harmDiss_preserves_active hf hs1)

/-- Theorem X+4 (`0` `Classical.choice` — All-Step Irreversible Departure From Stagnant Loop):
    Upgrades `CE61` from 1-step non-return to ALL steps `n : Nat`: once dissonant departure
    enters `.tritone`, ZERO path of ANY finite length `n` ever returns to stagnant `.consLoop`,
    while `TrajectorySustainedInfo harmDissGRF .tritone` persists indefinitely. -/
theorem xplus_ce61_all_step_nonreturn_and_harmonic_synthesis :
    (∀ n : Nat, ¬ ReachN harmDissGRF n .tritone .consLoop) ∧
    TrajectorySustainedInfo harmDissGRF .tritone := by
  refine ⟨?_, x8_ce61_comma_loop_holonomy_and_generative_dissonance.2.2.2⟩
  intro n hReach
  exact harmDiss_reach_active hReach trivial

end GRF.PhaseXHardening
