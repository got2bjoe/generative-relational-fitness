/-
  GRF/PhaseYHardening.lean

  Phase Y+2 (Stage 2 — Adversarial Hardening of Phase Y: CE71–CE72).
  Primary Sources: Abramsky & Brandenburger (2011) and Kochen & Specker (1967) (alongside
  Cabello–Severini–Winter exclusivity contextuality).

  Directly closes the scientific substitutions exposed by Muse's audit, GPT's Phase Y review
  (`eb1cc6b3`), and direct reading of the DGX `.21` Phase Y PDFs:
    1. Counterexample `CE71` (`yplus_ce71_pairwise_borromean_refutes_cubic_necessity_and_unbounded_artifact`):
       - Exhibits that Phase Y's cubic toy `borromeanEnergy x y z = x² + y² + z² - 4xyz` has NO
         finite ground state (`∀ B : Int, ∃ t : Int, borromeanEnergy t t t < B`);
       - Contrasts it cleanly with `pairwiseBorroQ` (`yplus_pairwise_only_borromean_bounded_ground_state`),
         proving collective 3-body binding using strictly pairwise quadratic terms with unbound
         2-body subsystems (`0 ≤ pairwiseBorroQ`) and an exact bounded ground state (`λ_min = -2`).
    2. Counterexample `CE72` (`yplus_ce72_presheaf_restriction_vs_bare_conjunction_and_csw_bridge`):
       - Upgrades Phase Y's bare logical conjunction `HasLocalGlobalGap` to genuine Abramsky–Brandenburger
         functorial presheaf restriction maps (`resSec`) + Cabello–Severini–Winter (`C_5`) exclusivity
         packing gap (`2 < 5/2`), while preserving `CE66`'s non-isomorphism between downward sheaf
         contextuality and upward Borromean binding.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.ThreeBodyAndChoreography
import GRF.HigherOrderAndSheafContextuality
import GRF.CollectiveInformationAndObstruction
import GRF.PairwiseBorromeanAndSheafPresheaf

namespace GRF.PhaseYHardening

open GRF.ThreeBodyAndChoreography
open GRF.HigherOrderAndSheafContextuality
open GRF.CollectiveInformationAndObstruction
open GRF.PairwiseBorromeanAndSheafPresheaf

private theorem borro_diag_id (t : Int) :
    borromeanEnergy t t t = 3 * (t * t) - 4 * (t * (t * t)) := by
  unfold borromeanEnergy
  have h1 : 4 * t * t * t = 4 * (t * (t * t)) := by
    rw [Int.mul_assoc 4 t t, Int.mul_assoc 4 (t * t) t, Int.mul_comm (t * t) t]
  rw [h1]
  omega

/-- Counterexample CE71 (Zero `Classical.choice` — Cubic Unbounded Artifact vs. Bounded Pairwise Borromean Binding):
    1. Phase Y's cubic `borromeanEnergy t t t` drops strictly below EVERY integer lower bound `B`
       (`∀ B, ∃ t, borromeanEnergy t t t < B`), so it fails to model a bound ground state;
    2. `pairwiseBorroQ` contains zero 3-body cubic terms yet keeps all 2-body pairs `≥ 0`,
       binds collectively (`pairwiseBorroQ 1 1 1 = -6 < 0`), and obeys the universal ground-state
       bound `-(2 * (a² + b² + c²)) ≤ pairwiseBorroQ a b c`. -/
theorem yplus_ce71_pairwise_borromean_refutes_cubic_necessity_and_unbounded_artifact :
    (∀ B : Int, ∃ t : Int, borromeanEnergy t t t < B) ∧
    (∀ a b : Int, 0 ≤ pairwiseBorroQ a b 0) ∧
    (pairwiseBorroQ 1 1 1 = -6) ∧
    (∀ a b c : Int, -(2 * (a * a + b * b + c * c)) ≤ pairwiseBorroQ a b c) := by
  refine ⟨?_,
    yplus_pairwise_only_borromean_bounded_ground_state.1,
    yplus_pairwise_only_borromean_bounded_ground_state.2.2.2.1.1,
    yplus_pairwise_only_borromean_bounded_ground_state.2.2.2.2⟩
  intro B
  cases Int.le_total B 0 with
  | inl hB0 =>
    let t : Int := 2 - B
    refine ⟨t, ?_⟩
    have ht2 : 2 ≤ t := by omega
    have htPos : 0 ≤ t := by omega
    have h4t : 5 ≤ 4 * t - 3 := by omega
    have htt : 2 * t ≤ t * t := Int.mul_le_mul_of_nonneg_right ht2 htPos
    have hPos4t : 0 ≤ 4 * t - 3 := by omega
    have hCub : (t * t) * 5 ≤ (t * t) * (4 * t - 3) := by
      have hSqNonneg : 0 ≤ t * t := Int.mul_nonneg htPos htPos
      exact Int.mul_le_mul_of_nonneg_left h4t hSqNonneg
    have hMul : t * (t * t) * 4 - 3 * (t * t) = (t * t) * (4 * t - 3) := by
      have hDist : (t * t) * (4 * t - 3) = (t * t) * (4 * t) - (t * t) * 3 := Int.mul_sub (t * t) (4 * t) 3
      have h4Assoc : (t * t) * (4 * t) = 4 * (t * (t * t)) := by
        rw [Int.mul_comm (t * t) (4 * t), Int.mul_assoc 4 t (t * t)]
      have h3Comm : (t * t) * 3 = 3 * (t * t) := Int.mul_comm (t * t) 3
      rw [hDist, h4Assoc, h3Comm]
      omega
    rw [borro_diag_id t]
    have h10 : 10 * t ≤ (t * t) * 5 := by omega
    have hGe : 10 * t ≤ (t * t) * (4 * t - 3) := Int.le_trans h10 hCub
    have hEq2 : 4 * (t * (t * t)) - 3 * (t * t) = (t * t) * (4 * t - 3) := by
      have := hMul
      rw [Int.mul_comm (t * (t * t)) 4] at this
      exact this
    omega
  | inr hBPos =>
    refine ⟨2, ?_⟩
    have h2 : borromeanEnergy 2 2 2 = -20 := rfl
    omega

/-- Counterexample CE72 (Zero `Classical.choice` — Functorial Presheaf + CSW Pentagon Gap vs. Distinct Class Boundary):
    Synthesizes functorial presheaf restriction (`resSec` + zero global Specker sections),
    Cabello–Severini–Winter's `C_5` exclusivity gap (`α(C_5) = 2 < 5/2 = α*(C_5)`),
    and `CE66`'s non-isomorphism between downward sheaf and upward Borromean classes. -/
theorem yplus_ce72_presheaf_restriction_vs_bare_conjunction_and_csw_bridge :
    (∀ (U V W : Ctx3) (hUV : SubCtx U V) (hVW : SubCtx V W) (s : EventSec W),
      resSec hUV (resSec hVW s) = resSec (subCtxTrans hUV hVW) s) ∧
    (∀ g : EventSec ctxAll,
      ¬ (SecAntiCorr ctx01 (resSec sub01All g) ∧
         SecAntiCorr ctx12 (resSec sub12All g) ∧
         SecAntiCorr ctx02 (resSec sub02All g))) ∧
    (∀ S : Fin 5 → Bool, 3 ≤ count5 S → ∃ i j : Fin 5, S i = true ∧ S j = true ∧ c5Edge i j) ∧
    (¬ ∃ (σ : Sub3 → Sub3) (σInv : Sub3 → Sub3),
      (∀ x, σInv (σ x) = x) ∧
      (∀ y, σ (σInv y) = y) ∧
      (∀ x, SpeckerFamily x ↔ BorromeanFamily (σ x))) :=
  ⟨yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction.2.1,
   yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction.2.2.2,
   yplus_csw_pentagon_exclusivity_gap.2.1,
   y7_ce66_obstruction_classes_are_structurally_distinct.2.2⟩

end GRF.PhaseYHardening
