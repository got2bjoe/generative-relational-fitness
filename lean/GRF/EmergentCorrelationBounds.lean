/-
  GRF/EmergentCorrelationBounds.lean

  Phase R3 — Emergent Correlation Bounds, BS09 Wiring Collapse (CE26) &
  All-Dimension Inner-Product Separation.
  Primary Sources: Brunner & Skrzypczyk (2009) and Tsirelson (1980) (`2√2` quantum bound).

  Proves constructively (`0` `Classical.choice` throughout):
    1. `r3_commuting_local_grf_forces_classical_chsh_le_two`:
       For ANY nonnegative integer-weighted ensemble `ws` of deterministic local
       strategies over commuting GRF configurations, `|CHSH| ≤ 2 * ∑ c`.
    2. Counterexample CE26 (`r3_ce26_intermediate_correlated_cut_not_wiring_closed`):
       Brunner–Skrzypczyk (2009) 2-copy parity wiring maps correlated nonlocal
       weight `p / D` (`0 < p < D`) strictly monotonically toward `1`
       (`D * p < 2 * D * p - p * p < D * D`), amplifying `p = 414 / 1000`
       (`CHSH_0 = 2.828 < 2√2`) in ONE step to `3313208 / 1000000 > 2√2`, proving
       no intermediate cutoff on the correlated noisy PR family is closed under wirings.
    3. `r3_inner_product_forbids_positive_correlated_facet`:
       For ALL finite dimensions `d` simultaneously, normalized Euclidean
       inner-product vectors (`‖u_x‖² = ‖v_y‖² = D`) satisfying `⟨u0,v0⟩ = ⟨u0,v1⟩ = ⟨u1,v0⟩ = D`
       necessarily force `u1 = v1` and `⟨u1,v1⟩ = D` (`CHSH = 2`, forbidding `ε > 0`
       on the correlated PR facet and explaining how quantum correlations escape CE26).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.BellAndGhostworldAudit

namespace GRF.EmergentCorrelationBounds

open GRF.BellAndGhostworldAudit

/-- Total weight of a list of deterministic local strategies `(weight, (a0, a1, b0, b1))`. -/
def sumWeights : List (Int × (Bool × Bool × Bool × Bool)) → Int
  | [] => 0
  | (c, _) :: rest => c + sumWeights rest

/-- Total weighted CHSH correlator across a commuting deterministic local ensemble. -/
def sumWeightedChsh : List (Int × (Bool × Bool × Bool × Bool)) → Int
  | [] => 0
  | (c, (a0, a1, b0, b1)) :: rest => c * chshDet a0 a1 b0 b1 + sumWeightedChsh rest

/-- R3.1 (`0` `Classical.choice` — General Commuting Local GRF Ensemble Bound):
    Any nonnegative weighted mixture of deterministic local GRF assignments obeys
    `-(2 * W) ≤ S ≤ 2 * W` unconditionally for arbitrary ensemble sizes. -/
theorem r3_commuting_local_grf_forces_classical_chsh_le_two
    (ws : List (Int × (Bool × Bool × Bool × Bool)))
    (hNonneg : ∀ item ∈ ws, 0 ≤ item.1) :
    -(2 * sumWeights ws) ≤ sumWeightedChsh ws ∧ sumWeightedChsh ws ≤ 2 * sumWeights ws := by
  induction ws with
  | nil => exact ⟨by decide, by decide⟩
  | cons hd tl ih =>
    rcases hd with ⟨c, ⟨a0, a1, b0, b1⟩⟩
    have hc : 0 ≤ c := hNonneg (c, (a0, a1, b0, b1)) (List.Mem.head _)
    have htl : ∀ item ∈ tl, 0 ≤ item.1 := fun x hx => hNonneg x (List.Mem.tail _ hx)
    obtain ⟨ihLo, ihHi⟩ := ih htl
    obtain ⟨hDetLo, hDetHi⟩ := chsh_local_bound_le_two a0 a1 b0 b1
    have hUpTerm : 0 ≤ 2 * c - c * chshDet a0 a1 b0 b1 := by
      have hsub : 0 ≤ 2 - chshDet a0 a1 b0 b1 := Int.sub_nonneg.mpr hDetHi
      have hmul : 0 ≤ c * (2 - chshDet a0 a1 b0 b1) := Int.mul_nonneg hc hsub
      rw [Int.mul_sub, Int.mul_comm c 2] at hmul
      exact hmul
    have hLoTerm : 0 ≤ c * chshDet a0 a1 b0 b1 + 2 * c := by
      have hsub : 0 ≤ chshDet a0 a1 b0 b1 - (-2) := Int.sub_nonneg.mpr hDetLo
      have hmul : 0 ≤ c * (chshDet a0 a1 b0 b1 - (-2)) := Int.mul_nonneg hc hsub
      have hId : c * (chshDet a0 a1 b0 b1 - (-2)) = c * chshDet a0 a1 b0 b1 + 2 * c := by
        rw [Int.mul_sub, Int.mul_neg, Int.mul_comm c 2, Int.sub_neg (c * chshDet a0 a1 b0 b1) (2 * c)]
      rw [hId] at hmul
      exact hmul
    have hIhUp : 0 ≤ 2 * sumWeights tl - sumWeightedChsh tl := Int.sub_nonneg.mpr ihHi
    have hIhLo : 0 ≤ sumWeightedChsh tl + 2 * sumWeights tl := by
      have h := Int.sub_nonneg.mpr ihLo
      have hId : sumWeightedChsh tl - -(2 * sumWeights tl) =
          sumWeightedChsh tl + 2 * sumWeights tl :=
        Int.sub_neg (sumWeightedChsh tl) (2 * sumWeights tl)
      rw [hId] at h
      exact h
    have hCombUp : 0 ≤ (2 * c - c * chshDet a0 a1 b0 b1) +
        (2 * sumWeights tl - sumWeightedChsh tl) := Int.add_nonneg hUpTerm hIhUp
    have hCombLo : 0 ≤ (c * chshDet a0 a1 b0 b1 + 2 * c) +
        (sumWeightedChsh tl + 2 * sumWeights tl) := Int.add_nonneg hLoTerm hIhLo
    dsimp [sumWeights, sumWeightedChsh]
    refine ⟨?_, ?_⟩
    · apply Int.sub_nonneg.mp
      have hEq : (c * chshDet a0 a1 b0 b1 + sumWeightedChsh tl) - -(2 * (c + sumWeights tl)) =
          (c * chshDet a0 a1 b0 b1 + 2 * c) + (sumWeightedChsh tl + 2 * sumWeights tl) := by
        omega
      rw [hEq]
      exact hCombLo
    · apply Int.sub_nonneg.mp
      have hEq : 2 * (c + sumWeights tl) - (c * chshDet a0 a1 b0 b1 + sumWeightedChsh tl) =
          (2 * c - c * chshDet a0 a1 b0 b1) + (2 * sumWeights tl - sumWeightedChsh tl) := by
        omega
      rw [hEq]
      exact hCombUp

/-- Counterexample CE26 (`0` `Classical.choice` — BS09 Wiring Non-Closure of Intermediate Cuts):
    1. For ANY positive integer ratio `0 < p < D`, Brunner–Skrzypczyk parity wiring
       strictly increases the weight (`D * p < 2 * D * p - p * p < D * D`).
    2. Concrete witness `p = 414, D = 1000` starts strictly below Tsirelson
       (`2828^2 < 8 * 1000^2`) and jumps strictly above Tsirelson after ONE wiring
       (`p1 = 656604`, `3313208^2 > 8 * 1000000^2`). -/
theorem r3_ce26_intermediate_correlated_cut_not_wiring_closed :
    (∀ D p : Int, 0 < p → p < D → D * p < 2 * D * p - p * p ∧ 2 * D * p - p * p < D * D) ∧
    (let p0 : Int := 414
     let D0 : Int := 1000
     let chsh0 := 2 * D0 + 2 * p0
     let p1 := 2 * D0 * p0 - p0 * p0
     let D1 := D0 * D0
     let chsh1 := 2 * D1 + 2 * p1
     chsh0 = 2828 ∧ chsh0 * chsh0 < 8 * D0 * D0 ∧
     p1 = 656604 ∧ chsh1 = 3313208 ∧ chsh1 * chsh1 > 8 * D1 * D1) := by
  refine ⟨?_, by decide⟩
  intro D p hp hpD
  have hDmP : 0 < D - p := Int.sub_pos.mpr hpD
  have hStep1 : 0 < p * (D - p) := Int.mul_pos hp hDmP
  have hStep2 : 0 < (D - p) * (D - p) := Int.mul_pos hDmP hDmP
  refine ⟨Int.sub_pos.mp ?_, Int.sub_pos.mp ?_⟩
  · have hId : (2 * D * p - p * p) - D * p = p * (D - p) := by
      rw [Int.mul_sub, Int.mul_comm p D, Int.mul_assoc 2 D p]
      omega
    rw [hId]
    exact hStep1
  · have hId : D * D - (2 * D * p - p * p) = (D - p) * (D - p) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm p D, Int.mul_assoc 2 D p]
      omega
    rw [hId]
    exact hStep2

/-- Euclidean inner product over integer lists of arbitrary finite length. -/
def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotList xs ys

/-- Componentwise vector difference over integer lists. -/
def subList : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x - y) :: subList xs ys

/-- Constructive square nonnegativity (`0` axioms) via `Int.ofNat` / `Int.negSucc`. -/
private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n =>
    change 0 ≤ Int.ofNat n * Int.ofNat n
    exact Int.ofNat_le.mpr (Nat.zero_le _)
  | negSucc n =>
    have hmul : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [hmul]
    exact Int.ofNat_le.mpr (Nat.zero_le _)

private theorem dotList_self_nonneg (xs : List Int) : 0 ≤ dotList xs xs := by
  induction xs with
  | nil => exact by decide
  | cons x xs ih =>
    dsimp [dotList]
    exact Int.add_nonneg (int_sq_nonneg x) ih

private theorem dotList_sub_eq_zero_imp_eq (xs ys : List Int) (hlen : xs.length = ys.length) :
    dotList (subList xs ys) (subList xs ys) = 0 → xs = ys := by
  induction xs generalizing ys with
  | nil =>
    intro _
    cases ys with
    | nil => rfl
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons y ys =>
      intro hzero
      dsimp [subList, dotList] at hzero
      have hsq : 0 ≤ (x - y) * (x - y) := int_sq_nonneg (x - y)
      have htail : 0 ≤ dotList (subList xs ys) (subList xs ys) := dotList_self_nonneg _
      have hsq0 : (x - y) * (x - y) = 0 := by omega
      have htail0 : dotList (subList xs ys) (subList xs ys) = 0 := by omega
      have hxy0 : x - y = 0 := by
        rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h
      have hxy : x = y := Int.sub_eq_zero.mp hxy0
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      rw [hxy, ih ys hlen' htail0]

private theorem dotList_sub_self (xs ys : List Int) (hlen : xs.length = ys.length) :
    dotList (subList xs ys) (subList xs ys) = dotList xs xs - 2 * dotList xs ys + dotList ys ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons y ys =>
      dsimp [subList, dotList]
      have ih' := ih ys (Nat.succ.inj hlen)
      have hterm : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
        omega
      rw [hterm, ih']
      omega

/-- R3.2 (`0` `Classical.choice` — All-Dimension Inner-Product Exclusion of Correlated `P_ε`):
    In EVERY finite dimension `d`, Euclidean inner-product vectors (`‖u‖² = ‖v‖² = D`)
    satisfying `⟨u0,v0⟩ = ⟨u0,v1⟩ = ⟨u1,v0⟩ = D` force `u1 = v1` and `⟨u1,v1⟩ = D`,
    forbidding `ε > 0` on the correlated nonlocal facet and explaining why quantum `Q` avoids CE26. -/
theorem r3_inner_product_forbids_positive_correlated_facet
    (u0 u1 v0 v1 : List Int) (D : Int)
    (hl01 : u0.length = u1.length)
    (hl0v0 : u0.length = v0.length)
    (hl0v1 : u0.length = v1.length)
    (hu0 : dotList u0 u0 = D) (hu1 : dotList u1 u1 = D)
    (hv0 : dotList v0 v0 = D) (hv1 : dotList v1 v1 = D)
    (h00 : dotList u0 v0 = D) (h01 : dotList u0 v1 = D) (h10 : dotList u1 v0 = D) :
    u1 = v1 ∧ dotList u1 v1 = D := by
  have hl1v0 : u1.length = v0.length := hl01.symm.trans hl0v0
  have hd00 : dotList (subList u0 v0) (subList u0 v0) = 0 := by
    rw [dotList_sub_self u0 v0 hl0v0, hu0, hv0, h00]; omega
  have hd01 : dotList (subList u0 v1) (subList u0 v1) = 0 := by
    rw [dotList_sub_self u0 v1 hl0v1, hu0, hv1, h01]; omega
  have hd10 : dotList (subList u1 v0) (subList u1 v0) = 0 := by
    rw [dotList_sub_self u1 v0 hl1v0, hu1, hv0, h10]; omega
  have eu0v0 : u0 = v0 := dotList_sub_eq_zero_imp_eq u0 v0 hl0v0 hd00
  have eu0v1 : u0 = v1 := dotList_sub_eq_zero_imp_eq u0 v1 hl0v1 hd01
  have eu1v0 : u1 = v0 := dotList_sub_eq_zero_imp_eq u1 v0 hl1v0 hd10
  have eu1v1 : u1 = v1 := eu1v0.trans (eu0v0.symm.trans eu0v1)
  refine ⟨eu1v1, ?_⟩
  rw [← eu1v1]
  exact hu1

end GRF.EmergentCorrelationBounds
