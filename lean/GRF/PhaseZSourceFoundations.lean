/-
  GRF/PhaseZSourceFoundations.lean

  Phase Z+ — Stage-1 Independent Source-Faithful Hardening (ZERO GRF.* interpretation imports).

  Independently formalizes the primary scientific & musical source foundations raised in
  ChatGPT's Phase Z audit (`eff0114d`) and links Stage-1 Phase X/Y results cleanly prior to
  any GRF ontology interpretation:
    1. Fiore & Noll (2011, `X-F8`, Corollary 4.2) & Noll (2005, `X-F9`):
       - Reconstructs the 6-element left-ideal subobject classifier `Ω_T` of the 8-element
         triadic monoid `A({0,1,4})` directly from `GRF.ToposOfTriadsAndTimbreDuality`, the
         monoid action `idealAct : Fin 8 → Fin 6 → Fin 6`, the exact characteristic map
         `χ_C : Fin 12 → Fin 6` (`[5,5,1,2,5,3,2,2,3,4,2,1]`), and the exact classification
         and uniqueness proof of all 6 `T`-equivariant Lawvere–Tierney topologies (`Id`, `j_P`,
         `j_L` hexatonic `{0,1,4,5,8,9}`, `j_R` octatonic `{0,1,3,4,6,7,9,10}`, `j_dense`, `⊤`).
       - Links directly to `KappraffHarmonicLaw.x9_kappraff_spiral_fifths_vs_just_numerosity_and_triads`.
    2. Howard, Wallman, Veitch & Emerson (2014, `Y-F11`, Theorem 1 & outlook) via exact Eisenstein
       integer ring `ℤ[ω]` (`ZOmega`):
       - Computes exact `3 × 3` Gross/Howard phase-point operators `A_{q,p}` over `ℤ[ω]`,
       - Proves every entry of all 12 genuine 1-qutrit stabilizer state vectors has exact
         non-negative discrete Wigner matrix (`18 * W ≥ 0`, sum `= 18`), whereas the Strange
         magic vector `|1⟩ - |2⟩` produces `18 * W = [[-6, 3, 3], [3, 3, 3], [3, 3, 3]]` (sum `18`),
       - Proves NO non-negative stabilizer mixture can realize `W_Strange`, while qualifying
         Theorem 1's necessity vs open general distillability sufficiency alongside `C_5` (`Y-F12`).
    3. Millán, Torres & Bianconi (2020, `Y-F8`) Filled `K_3` Curl Eigenmode vs Hollow `C_3` Harmonic
       Flow & Genuine Edge-Vector Evolution:
       - Proves `∀ f : Vec3Int, hodgeL1 f = ⟨3*f.x0, 3*f.x1, 3*f.x2⟩` on filled `K_3` (`L1 = 3I`),
         contrasted with hollow `C_3` (`hodgeL1Hollow curlFlow = ⟨0,0,0⟩`), and defines genuine
         stateful solenoidal transition `edgeFlowStep : Vec3Int → Vec3Int → Prop` (`boundB1 f = 0`).

  Strictly ZERO `GRF.GRFWorldCore` / interpretation imports and ZERO `Classical.choice`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.ToposOfTriadsAndTimbreDuality
import GRF.KappraffHarmonicLaw
import GRF.HexatonicAndBraidOrbits
import GRF.PairwiseBorromeanAndSheafPresheaf
import GRF.SimplicialHodgeAndContextualityResource

namespace GRF.PhaseZSourceFoundations

open GRF.ToposOfTriadsAndTimbreDuality
open GRF.KappraffHarmonicLaw
open GRF.HexatonicAndBraidOrbits
open GRF.PairwiseBorromeanAndSheafPresheaf
open GRF.SimplicialHodgeAndContextualityResource

/-! ### 1. Exact Fiore–Noll (2011) `T`-Set Topos Classifier `Ω_T` & Unique 6 Topologies (`X-F8`/`X-F9`) -/

/-- Exact 8-element triadic stabilizer monoid `T = A({0,1,4})` indexed in ascending `(t, s)` order. -/
def nollElem : Fin 8 → Aff12
  | ⟨0, _⟩ => mkAff 0 0
  | ⟨1, _⟩ => mkAff 0 1
  | ⟨2, _⟩ => mkAff 0 4
  | ⟨3, _⟩ => mkAff 1 0
  | ⟨4, _⟩ => mkAff 1 3
  | ⟨5, _⟩ => mkAff 4 0
  | ⟨6, _⟩ => mkAff 4 8
  | ⟨7, _⟩ => mkAff 4 9

/-- Direct multiplication table `nollMulIdx i j = k` where `nollElem k = affComp (nollElem i) (nollElem j)`. -/
def nollMulIdx (i j : Fin 8) : Fin 8 :=
  match i.val, j.val with
  | 0, _ => ⟨0, by decide⟩
  | 1, _ => j
  | 2, 0 => ⟨0, by decide⟩ | 2, 1 => ⟨2, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨5, by decide⟩
  | 2, 4 => ⟨5, by decide⟩ | 2, 5 => ⟨5, by decide⟩ | 2, 6 => ⟨6, by decide⟩ | 2, _ => ⟨5, by decide⟩
  | 3, _ => ⟨3, by decide⟩
  | 4, 0 => ⟨3, by decide⟩ | 4, 1 => ⟨4, by decide⟩ | 4, 2 => ⟨3, by decide⟩ | 4, 3 => ⟨5, by decide⟩
  | 4, 4 => ⟨7, by decide⟩ | 4, 5 => ⟨3, by decide⟩ | 4, 6 => ⟨3, by decide⟩ | 4, _ => ⟨4, by decide⟩
  | 5, _ => ⟨5, by decide⟩
  | 6, 0 => ⟨5, by decide⟩ | 6, 1 => ⟨6, by decide⟩ | 6, 2 => ⟨6, by decide⟩ | 6, 3 => ⟨0, by decide⟩
  | 6, 4 => ⟨0, by decide⟩ | 6, 5 => ⟨0, by decide⟩ | 6, 6 => ⟨2, by decide⟩ | 6, _ => ⟨0, by decide⟩
  | _, 0 => ⟨5, by decide⟩ | _, 1 => ⟨7, by decide⟩ | _, 2 => ⟨5, by decide⟩ | _, 3 => ⟨3, by decide⟩
  | _, 4 => ⟨4, by decide⟩ | _, 5 => ⟨5, by decide⟩ | _, 6 => ⟨5, by decide⟩ | _, _ => ⟨7, by decide⟩

private def testBit8 (mask : Nat) (i : Fin 8) : Bool :=
  (mask / (2 ^ i.val)) % 2 == 1

/-- Left-ideal test for an 8-bit subset mask of `T`: `m ∈ I → ∀ n ∈ T, n * m ∈ I`. -/
def isLeftIdealMask (mask : Nat) : Bool :=
  (List.finRange 8).all fun i =>
    !(testBit8 mask i) || (List.finRange 8).all fun n => testBit8 mask (nollMulIdx n i)

/-- Sorted list of all left-ideal masks of `T` in `0..255`: exact 6-element subobject classifier `Ω_T`. -/
def idealMask : Fin 6 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 41
  | ⟨2, _⟩ => 109
  | ⟨3, _⟩ => 185
  | ⟨4, _⟩ => 253
  | ⟨5, _⟩ => 255

private def maskToIdealIdx (m : Nat) : Fin 6 :=
  if m == 0 then ⟨0, by decide⟩
  else if m == 41 then ⟨1, by decide⟩
  else if m == 109 then ⟨2, by decide⟩
  else if m == 185 then ⟨3, by decide⟩
  else if m == 253 then ⟨4, by decide⟩
  else ⟨5, by decide⟩

/-- Pointwise intersection (Heyting meet `∧`) on `Ω_T`. -/
def idealMeet (i j : Fin 6) : Fin 6 :=
  maskToIdealIdx (Nat.land (idealMask i) (idealMask j))

/-- Contravariant monoid action `m · I = {n ∈ T | n * m ∈ I}` on `Ω_T`. -/
def idealAct (m : Fin 8) (i : Fin 6) : Fin 6 :=
  let resMask := (List.finRange 8).foldl
    (fun acc n => if testBit8 (idealMask i) (nollMulIdx n m) then acc + (1 <<< n.val) else acc) 0
  maskToIdealIdx resMask

/-- Characteristic morphism `χ_C : Z_12 → Ω_T`, `χ_C(z) = {m ∈ T | m(z) ∈ {0, 1, 4}}`. -/
def chiTriad (z : Fin 12) : Fin 6 :=
  let resMask := (List.finRange 8).foldl
    (fun acc i => if triadC (affApply (nollElem i) z) then acc + (1 <<< i.val) else acc) 0
  maskToIdealIdx resMask

/-- Exact 6 `T`-equivariant Lawvere–Tierney topologies on `Ω_T` (Fiore–Noll 2011, Corollary 4.2). -/
def ltId    (i : Fin 6) : Fin 6 := i
def ltP     (i : Fin 6) : Fin 6 := if i.val == 4 then ⟨5, by decide⟩ else i
def ltL     (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩
  | _ => ⟨5, by decide⟩
def ltR     (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨3, by decide⟩ | 3 => ⟨3, by decide⟩
  | _ => ⟨5, by decide⟩
def ltDense (i : Fin 6) : Fin 6 := if i.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
def ltAll   (_ : Fin 6) : Fin 6 := ⟨5, by decide⟩

/-- Predicate: `j : Fin 6 → Fin 6` satisfies all 4 `T`-equivariant Lawvere–Tierney axioms. -/
def IsToposLT (j : Fin 6 → Fin 6) : Prop :=
  j ⟨5, by decide⟩ = ⟨5, by decide⟩ ∧
  (∀ i : Fin 6, j (j i) = j i) ∧
  (∀ i k : Fin 6, j (idealMeet i k) = idealMeet (j i) (j k)) ∧
  (∀ (m : Fin 8) (i : Fin 6), j (idealAct m i) = idealAct m (j i))

/-- Topos topology candidate function from the five non-top values `(v0, v1, v2, v3, v4)`. -/
def jFrom (v0 v1 v2 v3 v4 x : Fin 6) : Fin 6 :=
  if x.val == 0 then v0 else if x.val == 1 then v1 else if x.val == 2 then v2
  else if x.val == 3 then v3 else if x.val == 4 then v4 else ⟨5, by decide⟩

/-- Decidable Boolean checker matching `IsToposLT` on `Fin 6 → Fin 6` without `Classical.choice`. -/
def isToposLTBool (v0 v1 v2 v3 v4 : Fin 6) : Bool :=
  (List.finRange 6).all (fun i =>
    (jFrom v0 v1 v2 v3 v4 (jFrom v0 v1 v2 v3 v4 i)).val == (jFrom v0 v1 v2 v3 v4 i).val) &&
  (List.finRange 6).all (fun i => (List.finRange 6).all fun k =>
    (jFrom v0 v1 v2 v3 v4 (idealMeet i k)).val ==
    (idealMeet (jFrom v0 v1 v2 v3 v4 i) (jFrom v0 v1 v2 v3 v4 k)).val) &&
  (List.finRange 8).all (fun m => (List.finRange 6).all fun i =>
    (jFrom v0 v1 v2 v3 v4 (idealAct m i)).val == (idealAct m (jFrom v0 v1 v2 v3 v4 i)).val)

/-- Pitch-class membership in the derived upgrade `(χ_C)⁻¹(j⁻¹(⊤))` = `{z | (j (chiTriad z)).val == 5}`. -/
def derivedUpgrade (j : Fin 6 → Fin 6) (z : Fin 12) : Bool :=
  (j (chiTriad z)).val == 5

private theorem nat_beq_refl (n : Nat) : (n == n) = true := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

private theorem list_all_true {α : Type} (l : List α) (p : α → Bool) (h : ∀ x, p x = true) :
    l.all p = true := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    change (p hd && tl.all p) = true
    rw [h hd, ih]; rfl

/-- All 6 exact Fiore–Noll `T`-equivariant Lawvere–Tierney uniqueness + derived upgrades (`0` `Classical.choice`). -/
theorem zplus_fiore_noll_exact_topos_classifier_and_six_topologies :
    (∀ i : Fin 8, inNollMonoid (nollElem i) = true) ∧
    (∀ t s : Fin 12, inNollMonoid ⟨t, s⟩ = true → ∃ i : Fin 8, nollElem i = ⟨t, s⟩) ∧
    (∀ i j : Fin 8, nollElem (nollMulIdx i j) = affComp (nollElem i) (nollElem j)) ∧
    (∀ (hi lo : Fin 16),
      let mask := 16 * hi.val + lo.val
      isLeftIdealMask mask = true ↔ (mask = 0 ∨ mask = 41 ∨ mask = 109 ∨ mask = 185 ∨ mask = 253 ∨ mask = 255)) ∧
    (List.ofFn chiTriad =
      [⟨5, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
       ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩,
       ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]) ∧
    (IsToposLT ltId ∧ IsToposLT ltP ∧ IsToposLT ltL ∧ IsToposLT ltR ∧ IsToposLT ltDense ∧ IsToposLT ltAll) ∧
    (∀ j : Fin 6 → Fin 6, IsToposLT j →
      (∀ x, j x = ltId x) ∨ (∀ x, j x = ltP x) ∨ (∀ x, j x = ltL x) ∨
      (∀ x, j x = ltR x) ∨ (∀ x, j x = ltDense x) ∨ (∀ x, j x = ltAll x)) ∧
    ((List.finRange 12).filter (derivedUpgrade ltId) = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩] ∧
     (List.finRange 12).filter (derivedUpgrade ltP) = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩] ∧
     (List.finRange 12).filter (derivedUpgrade ltL) =
       [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩] ∧
     (List.finRange 12).filter (derivedUpgrade ltR) =
       [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
        ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] ∧
     (List.finRange 12).filter (derivedUpgrade ltDense) = List.finRange 12 ∧
     (List.finRange 12).filter (derivedUpgrade ltAll) = List.finRange 12) ∧
    (3 ^ 12 > 2 ^ 19) := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    x9_kappraff_spiral_fifths_vs_just_numerosity_and_triads.1.2.2.1⟩
  · refine ⟨rfl, by decide, by decide, by decide⟩
  · refine ⟨rfl, by decide, by decide, by decide⟩
  · refine ⟨rfl, by decide, by decide, by decide⟩
  · refine ⟨rfl, by decide, by decide, by decide⟩
  · refine ⟨rfl, by decide, by decide, by decide⟩
  · refine ⟨rfl, by decide, by decide, by decide⟩
  · intro j ⟨hTop, hIdem, hMeet, hAct⟩
    have hv0 : j ⟨0, by decide⟩ = idealAct ⟨0, by decide⟩ (j ⟨0, by decide⟩) := by
      have ha0 : idealAct ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
      have h0 := hAct ⟨0, by decide⟩ ⟨0, by decide⟩
      rw [ha0] at h0
      exact h0
    have hv2 : j ⟨2, by decide⟩ = idealAct ⟨4, by decide⟩ (j ⟨1, by decide⟩) := by
      have ha2 : idealAct ⟨4, by decide⟩ ⟨1, by decide⟩ = ⟨2, by decide⟩ := rfl
      have h2 := hAct ⟨4, by decide⟩ ⟨1, by decide⟩
      rw [ha2] at h2
      exact h2
    have hv3 : j ⟨3, by decide⟩ = idealAct ⟨2, by decide⟩ (j ⟨1, by decide⟩) := by
      have ha3 : idealAct ⟨2, by decide⟩ ⟨1, by decide⟩ = ⟨3, by decide⟩ := rfl
      have h3 := hAct ⟨2, by decide⟩ ⟨1, by decide⟩
      rw [ha3] at h3
      exact h3
    have hMeet0 : ∀ x : Fin 6, idealMeet (j ⟨0, by decide⟩) (j x) = j ⟨0, by decide⟩ := by
      intro x
      have h0x : ∀ y : Fin 6, idealMeet ⟨0, by decide⟩ y = ⟨0, by decide⟩ := by decide
      have hm := hMeet ⟨0, by decide⟩ x
      rw [h0x x] at hm
      exact hm.symm
    have h5y : ∀ y : Fin 6, idealMeet ⟨5, by decide⟩ y = y := by decide
    have hTab : ∀ (v0 v1 v4 : Fin 6),
        isToposLTBool v0 v1 (idealAct ⟨4, by decide⟩ v1) (idealAct ⟨2, by decide⟩ v1) v4 = true →
        (v0 = ⟨5, by decide⟩ ∧ v1 = ⟨5, by decide⟩ ∧ v4 = ⟨5, by decide⟩) ∨
        (v0 = ⟨0, by decide⟩ ∧ (
          (v1 = ⟨1, by decide⟩ ∧ v4 = ⟨4, by decide⟩) ∨
          (v1 = ⟨1, by decide⟩ ∧ v4 = ⟨5, by decide⟩) ∨
          (v1 = ⟨2, by decide⟩ ∧ v4 = ⟨5, by decide⟩) ∨
          (v1 = ⟨3, by decide⟩ ∧ v4 = ⟨5, by decide⟩) ∨
          (v1 = ⟨5, by decide⟩ ∧ v4 = ⟨5, by decide⟩))) := by
      decide
    have hjFun : jFrom (j ⟨0, by decide⟩) (j ⟨1, by decide⟩)
        (idealAct ⟨4, by decide⟩ (j ⟨1, by decide⟩)) (idealAct ⟨2, by decide⟩ (j ⟨1, by decide⟩))
        (j ⟨4, by decide⟩) = j := by
      funext x
      rcases x with ⟨vx, hx⟩
      match vx with
      | 0 => rfl
      | 1 => rfl
      | 2 => exact hv2.symm
      | 3 => exact hv3.symm
      | 4 => rfl
      | 5 => exact hTop.symm
      | k + 6 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 6 k))
    have hBool : isToposLTBool (j ⟨0, by decide⟩) (j ⟨1, by decide⟩)
        (idealAct ⟨4, by decide⟩ (j ⟨1, by decide⟩)) (idealAct ⟨2, by decide⟩ (j ⟨1, by decide⟩))
        (j ⟨4, by decide⟩) = true := by
      unfold isToposLTBool
      rw [hjFun]
      have ha : (List.finRange 6).all (fun i => (j (j i)).val == (j i).val) = true :=
        list_all_true _ _ fun i => by rw [congrArg Fin.val (hIdem i)]; exact nat_beq_refl _
      have hb : (List.finRange 6).all (fun i => (List.finRange 6).all fun k =>
          (j (idealMeet i k)).val == (idealMeet (j i) (j k)).val) = true :=
        list_all_true _ _ fun i => list_all_true _ _ fun k => by
          rw [congrArg Fin.val (hMeet i k)]; exact nat_beq_refl _
      have hc : (List.finRange 8).all (fun m => (List.finRange 6).all fun i =>
          (j (idealAct m i)).val == (idealAct m (j i)).val) = true :=
        list_all_true _ _ fun m => list_all_true _ _ fun i => by
          rw [congrArg Fin.val (hAct m i)]; exact nat_beq_refl _
      rw [ha, hb, hc]; rfl
    have hRes := hTab (j ⟨0, by decide⟩) (j ⟨1, by decide⟩) (j ⟨4, by decide⟩) hBool
    have checkCase : ∀ x : Fin 6,
        (j ⟨0, by decide⟩ = ⟨0, by decide⟩ → j ⟨1, by decide⟩ = ⟨1, by decide⟩ → j ⟨4, by decide⟩ = ⟨4, by decide⟩ → j x = ltId x) ∧
        (j ⟨0, by decide⟩ = ⟨0, by decide⟩ → j ⟨1, by decide⟩ = ⟨1, by decide⟩ → j ⟨4, by decide⟩ = ⟨5, by decide⟩ → j x = ltP x) ∧
        (j ⟨0, by decide⟩ = ⟨0, by decide⟩ → j ⟨1, by decide⟩ = ⟨2, by decide⟩ → j ⟨4, by decide⟩ = ⟨5, by decide⟩ → j x = ltL x) ∧
        (j ⟨0, by decide⟩ = ⟨0, by decide⟩ → j ⟨1, by decide⟩ = ⟨3, by decide⟩ → j ⟨4, by decide⟩ = ⟨5, by decide⟩ → j x = ltR x) ∧
        (j ⟨0, by decide⟩ = ⟨0, by decide⟩ → j ⟨1, by decide⟩ = ⟨5, by decide⟩ → j ⟨4, by decide⟩ = ⟨5, by decide⟩ → j x = ltDense x) ∧
        (j ⟨0, by decide⟩ = ⟨5, by decide⟩ → j x = ltAll x) := by
      intro x
      rcases x with ⟨vx, hx⟩
      match vx with
      | 0 => exact ⟨fun h0 _ _ => h0, fun h0 _ _ => h0, fun h0 _ _ => h0,
          fun h0 _ _ => h0, fun h0 _ _ => h0, fun h0 => h0⟩
      | 1 => exact ⟨fun _ h1 _ => h1, fun _ h1 _ => h1, fun _ h1 _ => h1,
          fun _ h1 _ => h1, fun _ h1 _ => h1,
          fun h0 => by
            have hm := hMeet0 ⟨1, by decide⟩
            rw [h0, h5y] at hm
            exact hm⟩
      | 2 => exact ⟨fun _ h1 _ => by rw [hv2, h1]; rfl, fun _ h1 _ => by rw [hv2, h1]; rfl,
          fun _ h1 _ => by rw [hv2, h1]; rfl, fun _ h1 _ => by rw [hv2, h1]; rfl,
          fun _ h1 _ => by rw [hv2, h1]; rfl,
          fun h0 => by
            have hm := hMeet0 ⟨2, by decide⟩
            rw [h0, h5y] at hm
            exact hm⟩
      | 3 => exact ⟨fun _ h1 _ => by rw [hv3, h1]; rfl, fun _ h1 _ => by rw [hv3, h1]; rfl,
          fun _ h1 _ => by rw [hv3, h1]; rfl, fun _ h1 _ => by rw [hv3, h1]; rfl,
          fun _ h1 _ => by rw [hv3, h1]; rfl,
          fun h0 => by
            have hm := hMeet0 ⟨3, by decide⟩
            rw [h0, h5y] at hm
            exact hm⟩
      | 4 => exact ⟨fun _ _ h4 => h4, fun _ _ h4 => h4, fun _ _ h4 => h4,
          fun _ _ h4 => h4, fun _ _ h4 => h4,
          fun h0 => by
            have hm := hMeet0 ⟨4, by decide⟩
            rw [h0, h5y] at hm
            exact hm⟩
      | 5 => exact ⟨fun _ _ _ => hTop, fun _ _ _ => hTop, fun _ _ _ => hTop,
          fun _ _ _ => hTop, fun _ _ _ => hTop, fun _ => hTop⟩
      | k + 6 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 6 k))
    rcases hRes with ⟨h0, _, _⟩ | ⟨h0, hRest⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun x => (checkCase x).2.2.2.2.2 h0))))
    · rcases hRest with ⟨h1, h4⟩ | ⟨h1, h4⟩ | ⟨h1, h4⟩ | ⟨h1, h4⟩ | ⟨h1, h4⟩
      · exact Or.inl fun x => (checkCase x).1 h0 h1 h4
      · exact Or.inr (Or.inl fun x => (checkCase x).2.1 h0 h1 h4)
      · exact Or.inr (Or.inr (Or.inl fun x => (checkCase x).2.2.1 h0 h1 h4))
      · exact Or.inr (Or.inr (Or.inr (Or.inl fun x => (checkCase x).2.2.2.1 h0 h1 h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x => (checkCase x).2.2.2.2.1 h0 h1 h4))))

/-! ### 2. Exact `ℤ[ω]` 1-Qutrit Phase-Point Operators, 12 Stabilizers & Strange Magic (`Y-F11`) -/

/-- Exact Eisenstein integer `a + b * ω` (`ω² + ω + 1 = 0`). -/
structure ZOmega where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def zZero : ZOmega := ⟨0, 0⟩
def zAdd (x y : ZOmega) : ZOmega := ⟨x.a + y.a, x.b + y.b⟩
def zMul (x y : ZOmega) : ZOmega :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def zConj (x : ZOmega) : ZOmega := ⟨x.a - x.b, -x.b⟩

def wPow (e : Nat) : ZOmega :=
  match e % 3 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, -1⟩

def weylEntry (q p i k : Fin 3) : ZOmega :=
  if i.val == (k.val + q.val) % 3 then wPow (2 * q.val * p.val + p.val * k.val) else zZero

def phasePointEntry (q p i j : Fin 3) : ZOmega :=
  (List.finRange 3).foldl
    (fun acc k => zAdd acc (zMul (weylEntry q p i k) (zConj (weylEntry q p j ⟨(3 - k.val) % 3, by omega⟩))))
    zZero

def qutritExpect (v : Fin 3 → ZOmega) (q p : Fin 3) : ZOmega :=
  (List.finRange 3).foldl
    (fun acc i => (List.finRange 3).foldl
      (fun acc2 j => zAdd acc2 (zMul (zConj (v i)) (zMul (phasePointEntry q p i j) (v j))))
      acc)
    zZero

/-- Scaled by `18` (`18 * W(q, p)`) for unnormalized integer vector `v` of squared norm `denom ∈ {1, 2, 3}`. -/
def wigner18 (denom : Int) (v : Fin 3 → ZOmega) (q p : Fin 3) : Int :=
  (6 / denom) * (qutritExpect v q p).a

def stabVec (idx : Fin 12) : Int × (Fin 3 → ZOmega) :=
  match idx.val with
  | 0 => (1, fun j => if j.val == 0 then ⟨1, 0⟩ else zZero)
  | 1 => (1, fun j => if j.val == 1 then ⟨1, 0⟩ else zZero)
  | 2 => (1, fun j => if j.val == 2 then ⟨1, 0⟩ else zZero)
  | k + 3 =>
    let c := k / 3
    let m := k % 3
    (3, fun j => wPow (m * j.val + c * (j.val * (j.val - 1) / 2)))

def strangeVec : Fin 3 → ZOmega
  | ⟨0, _⟩ => zZero
  | ⟨1, _⟩ => ⟨1, 0⟩
  | ⟨2, _⟩ => ⟨-1, 0⟩

/-- Exact `ℤ[ω]` Qutrit Discrete Wigner Separation Theorem (`0` axioms `[]`, `Y-F11` & `Y-F12`):
    1. Every entry across all `12` actual stabilizer states × `9` phase points has `18 * W ≥ 0`
       (and each state sums to `18`, imaginary parts strictly `0`);
    2. Actual Strange magic state `|1⟩ - |2⟩` produces `18 * W(0,0) = -6 < 0`, sum `= 18`;
    3. Therefore NO non-negative stabilizer combination (`∑ c_s W_s`) can equal `k * W_Strange` (`k > 0`).
    4. Pairs cleanly with `C_5` exclusivity (`2 < 5/2`). -/
theorem zplus_exact_qutrit_wigner_stabilizer_vs_strange_magic :
    (∀ (s : Fin 12) (q p : Fin 3),
      (qutritExpect (stabVec s).2 q p).b = 0 ∧
      0 ≤ wigner18 (stabVec s).1 (stabVec s).2 q p) ∧
    (∀ s : Fin 12,
      ((List.finRange 3).foldl (fun acc q =>
        (List.finRange 3).foldl (fun a2 p => a2 + wigner18 (stabVec s).1 (stabVec s).2 q p) acc) 0) = 18) ∧
    (wigner18 2 strangeVec ⟨0, by decide⟩ ⟨0, by decide⟩ = -6 ∧
      (∀ q p : Fin 3, (qutritExpect strangeVec q p).b = 0) ∧
      ((List.finRange 3).foldl (fun acc q =>
        (List.finRange 3).foldl (fun a2 p => a2 + wigner18 2 strangeVec q p) acc) 0) = 18) ∧
    (∀ (c : Fin 12 → Nat) (k : Nat), 0 < k →
      ((List.finRange 12).foldl
        (fun acc s => acc + (c s : Int) * wigner18 (stabVec s).1 (stabVec s).2 ⟨0, by decide⟩ ⟨0, by decide⟩) 0) ≠
      (k : Int) * wigner18 2 strangeVec ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
    (2 < (5 : Nat)) := by
  have hNonneg : ∀ (s : Fin 12) (q p : Fin 3),
      (qutritExpect (stabVec s).2 q p).b = 0 ∧
      0 ≤ wigner18 (stabVec s).1 (stabVec s).2 q p := by decide
  have hSum : ∀ s : Fin 12,
      ((List.finRange 3).foldl (fun acc q =>
        (List.finRange 3).foldl (fun a2 p => a2 + wigner18 (stabVec s).1 (stabVec s).2 q p) acc) 0) = 18 := by decide
  refine ⟨hNonneg, hSum, ⟨rfl, by decide, rfl⟩, ?_, by decide⟩
  intro c k hk hEq
  have hPos : ∀ (l : List (Fin 12)) (acc : Int), 0 ≤ acc →
      0 ≤ l.foldl (fun a s => a + (c s : Int) * wigner18 (stabVec s).1 (stabVec s).2 ⟨0, by decide⟩ ⟨0, by decide⟩) acc := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons hd tl ih =>
      intro acc ha
      apply ih
      have hs := (hNonneg hd ⟨0, by decide⟩ ⟨0, by decide⟩).2
      have hc : 0 ≤ (c hd : Int) := Int.natCast_nonneg _
      have hMul := Int.mul_nonneg hc hs
      dsimp only
      exact Int.add_nonneg ha hMul
  have hL : 0 ≤ (List.finRange 12).foldl
      (fun a s => a + (c s : Int) * wigner18 (stabVec s).1 (stabVec s).2 ⟨0, by decide⟩ ⟨0, by decide⟩) 0 :=
    hPos (List.finRange 12) 0 (by omega)
  have hStr : wigner18 2 strangeVec ⟨0, by decide⟩ ⟨0, by decide⟩ = -6 := rfl
  rw [hEq, hStr] at hL
  omega

/-! ### 3. Filled `K_3` (`L_1 = 3I` Curl Eigenmode) vs Hollow `C_3` Harmonic Kernel & Stateful Evolution (`Y-F8`) -/

/-- Pure down-Laplacian for hollow `C_3` (`no 2-simplex`): `L1_hollow = B1^T ∘ B1`. -/
def hodgeL1Hollow (f : Vec3Int) : Vec3Int :=
  coboundB1T (boundB1 f)

/-- Negated edge-flow state. -/
def negVec3 (f : Vec3Int) : Vec3Int :=
  ⟨-f.x0, -f.x1, -f.x2⟩

/-- Genuine stateful transition over solenoidal edge vectors `{±⟨1,1,1⟩}` preserving `boundB1 = 0`. -/
def edgeFlowStep (f1 f2 : Vec3Int) : Prop :=
  (f1 = curlFlow ∨ f1 = negVec3 curlFlow) ∧ f2 = negVec3 f1

/-- Filled `K_3` vs Hollow `C_3` Hodge Theorem (`0` axioms `[]`):
    1. On filled `K_3`, `hodgeL1 f = 3 * f` identically (`L1 = 3I`), so `curlFlow` is an active
       curl eigenmode (`λ = 3 ≠ 0`), NOT a harmonic kernel mode;
    2. On hollow `C_3` (removing the filled 2-simplex), `hodgeL1Hollow curlFlow = ⟨0,0,0⟩` IS harmonic,
       whereas `gradFlow` stays non-harmonic (`⟨-3,0,3⟩ ≠ 0`);
    3. Every reachable state in `edgeFlowStep` preserves zero node flux (`boundB1 = 0`) across nontrivial transitions. -/
theorem zplus_hodge_filled_curl_vs_hollow_harmonic_edge_dynamics :
    (∀ f : Vec3Int, hodgeL1 f = ⟨3 * f.x0, 3 * f.x1, 3 * f.x2⟩) ∧
    (hodgeL1Hollow curlFlow = ⟨0, 0, 0⟩ ∧ hodgeL1Hollow gradFlow = ⟨-3, 0, 3⟩) ∧
    (∀ f1 f2 : Vec3Int, edgeFlowStep f1 f2 →
      boundB1 f1 = ⟨0, 0, 0⟩ ∧ boundB1 f2 = ⟨0, 0, 0⟩ ∧ f1 ≠ f2) := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_⟩
  · intro f
    cases f with
    | mk a b c =>
      unfold hodgeL1 coboundB1T boundB1 boundB2 coboundB2T
      simp only [Vec3Int.mk.injEq]
      exact ⟨by omega, by omega, by omega⟩
  · intro f1 f2 ⟨hf1, hf2⟩
    rcases hf1 with rfl | rfl <;> subst hf2
    · exact ⟨rfl, rfl, fun h => by cases h⟩
    · exact ⟨rfl, rfl, fun h => by cases h⟩

end GRF.PhaseZSourceFoundations
