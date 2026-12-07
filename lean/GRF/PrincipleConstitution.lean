/-
  GRF/PrincipleConstitution.lean

  Phase P2 — Constitutive Relationships Among Physical Principles.

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout) the exact
  all-dimension Jordan Local-Tomography Theorem across ALL composite dimensions
  `nA, nB ≥ 2` and ALL symmetric-cone Frobenius-type Jordan degrees `r`:
    - `r = 0`: Classical simplices (`K_0(n) = n`)
    - `r = 1`: Real Quantum Theory (`K_1(n) = n(n+1)/2`)
    - `r = 2`: Complex Quantum Theory (`K_2(n) = n^2`)
    - `r = 4`: Quaternionic Quantum Theory (`K_4(n) = n(2n-1)`)

  Theorems:
    1. `p2_jordan_local_tomography_identity`:
       `twoJordanDim r nA * twoJordanDim r nB - 2 * twoJordanDim r (nA * nB) =`
       `nA * nB * r * (r - 2) * (nA - 1) * (nB - 1)` for all integers `r, nA, nB`.
    2. `p2_jordan_local_tomography_iff_complex`:
       Under any non-classical degree `r ≥ 1` and composite dimensions `nA, nB ≥ 2`,
       Local Tomography (`K_r(nA) * K_r(nB) = K_r(nA * nB)`) holds IF AND ONLY IF `r = 2`.
    3. `p2_real_qt_holistic_surplus_all_dims`:
       For `r = 1` (Real QT) and ALL `nA, nB ≥ 2`, `K_1(nA) * K_1(nB) < K_1(nA * nB)`.
    4. `p2_quaternionic_qt_dimensional_deficit_all_dims`:
       For `r = 4` (Quaternionic QT) and ALL `nA, nB ≥ 2`, `K_4(nA * nB) < K_4(nA) * K_4(nB)`.
    5. `p2_classical_simplex_local_tomography_all_dims`:
       For `r = 0` (Classical), `K_0(nA) * K_0(nB) = K_0(nA * nB)` unconditionally.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.PrincipleConstitution

/-- Twice the generalized state-space dimension `2 * K_r(n) = n * (r * n + 2 - r)`
    over `Int`, eliminating division by `2` for exact integer proofs across all `r, n`. -/
def twoJordanDim (r n : Int) : Int :=
  n * (r * n + 2 - r)

/-- Exact polynomial factorization helper for `(r * u + 2) * (r * v + 2) - 2 * (r * (u * v + u + v) + 2)`. -/
private theorem jordan_uv_identity (r u v : Int) :
    (r * u + 2) * (r * v + 2) - 2 * (r * (u * v + u + v) + 2) =
    r * (r - 2) * u * v := by
  have hL : (r * u + 2) * (r * v + 2) = (r * u) * (r * v) + 2 * (r * u) + 2 * (r * v) + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (r * u) 2]
    omega
  have hR : 2 * (r * (u * v + u + v) + 2) = 2 * (r * (u * v)) + 2 * (r * u) + 2 * (r * v) + 4 := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  have hSub :
      ((r * u) * (r * v) + 2 * (r * u) + 2 * (r * v) + 4) -
      (2 * (r * (u * v)) + 2 * (r * u) + 2 * (r * v) + 4) =
      (r * u) * (r * v) - 2 * (r * (u * v)) := by
    omega
  have hMid1 : (r * u) * (r * v) = (r * r) * (u * v) := by
    calc (r * u) * (r * v)
        = r * (u * (r * v)) := Int.mul_assoc r u (r * v)
      _ = r * ((r * v) * u) := by rw [Int.mul_comm u (r * v)]
      _ = r * (r * (v * u)) := by rw [Int.mul_assoc r v u]
      _ = (r * r) * (v * u) := by rw [← Int.mul_assoc r r (v * u)]
      _ = (r * r) * (u * v) := by rw [Int.mul_comm v u]
  have hMid2 : 2 * (r * (u * v)) = (2 * r) * (u * v) :=
    (Int.mul_assoc 2 r (u * v)).symm
  have hFac : (r * r) * (u * v) - (2 * r) * (u * v) = r * (r - 2) * u * v := by
    rw [← Int.sub_mul, Int.mul_comm 2 r, ← Int.mul_sub]
    simp only [Int.mul_assoc]
  rw [hL, hR, hSub, hMid1, hMid2, hFac]

/-- P2.1 (All-Dimension Jordan Local-Tomography Algebraic Identity, `0` axioms):
    Exact closed-form defect identity for ALL integers `r, nA, nB`:
      `2*K_r(nA) * 2*K_r(nB) - 4*K_r(nA*nB) = nA * nB * r * (r - 2) * (nA - 1) * (nB - 1)`. -/
theorem p2_jordan_local_tomography_identity (r nA nB : Int) :
    twoJordanDim r nA * twoJordanDim r nB - 2 * twoJordanDim r (nA * nB) =
    nA * nB * r * (r - 2) * (nA - 1) * (nB - 1) := by
  have h1 : r * nA + 2 - r = r * (nA - 1) + 2 := by
    rw [Int.mul_sub, Int.mul_one]
    omega
  have h2 : r * nB + 2 - r = r * (nB - 1) + 2 := by
    rw [Int.mul_sub, Int.mul_one]
    omega
  have h3 : r * (nA * nB) + 2 - r = r * ((nA - 1) * (nB - 1) + (nA - 1) + (nB - 1)) + 2 := by
    have hu : (nA - 1) * (nB - 1) + (nA - 1) + (nB - 1) = nA * nB - 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    rw [hu, Int.mul_sub, Int.mul_one]
    omega
  have hPull :
      (nA * (r * (nA - 1) + 2)) * (nB * (r * (nB - 1) + 2)) -
      2 * ((nA * nB) * (r * ((nA - 1) * (nB - 1) + (nA - 1) + (nB - 1)) + 2)) =
      (nA * nB) * ((r * (nA - 1) + 2) * (r * (nB - 1) + 2) -
        2 * (r * ((nA - 1) * (nB - 1) + (nA - 1) + (nB - 1)) + 2)) := by
    have ha :
        (nA * (r * (nA - 1) + 2)) * (nB * (r * (nB - 1) + 2)) =
        (nA * nB) * ((r * (nA - 1) + 2) * (r * (nB - 1) + 2)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have hb :
        2 * ((nA * nB) * (r * ((nA - 1) * (nB - 1) + (nA - 1) + (nB - 1)) + 2)) =
        (nA * nB) * (2 * (r * ((nA - 1) * (nB - 1) + (nA - 1) + (nB - 1)) + 2)) := by
      rw [← Int.mul_assoc, Int.mul_comm 2 (nA * nB), Int.mul_assoc]
    rw [ha, hb, ← Int.mul_sub]
  dsimp [twoJordanDim]
  rw [h1, h2, h3, hPull, jordan_uv_identity r (nA - 1) (nB - 1)]
  simp only [Int.mul_assoc]

/-- Helper: positive integer `1 ≤ x` implies `x ≠ 0`. -/
private theorem int_ne_zero_of_one_le {x : Int} (hx : 1 ≤ x) : x ≠ 0 := by
  intro h0
  rw [h0] at hx
  exact absurd hx (by decide)

/-- Helper: `2 ≤ x` implies `0 < x - 1`, `x ≠ 0`, and `x - 1 ≠ 0`. -/
private theorem int_two_le_facts {x : Int} (hx : 2 ≤ x) :
    0 < x ∧ 0 < x - 1 ∧ x ≠ 0 ∧ x - 1 ≠ 0 := by
  have hx1 : 1 ≤ x := Int.le_trans (by decide : (1 : Int) ≤ 2) hx
  have hpos : 0 < x := Int.lt_of_lt_of_le (by decide : (0 : Int) < 2) hx
  have hm1 : 1 ≤ x - 1 := by
    have := Int.sub_le_sub_right hx 1
    exact this
  have hpos1 : 0 < x - 1 := Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) hm1
  exact ⟨hpos, hpos1, int_ne_zero_of_one_le hx1, int_ne_zero_of_one_le hm1⟩

/-- P2.2 (All-Dimension Characterization of Complex QT via Local Tomography, `0` axioms):
    For every non-classical Jordan degree `r ≥ 1` and every pair of composite
    dimensions `nA, nB ≥ 2`, local tomography `K_r(nA) * K_r(nB) = K_r(nA * nB)`
    holds IF AND ONLY IF `r = 2` (Complex Quantum Theory). -/
theorem p2_jordan_local_tomography_iff_complex (r nA nB : Int)
    (hr : 1 ≤ r) (hnA : 2 ≤ nA) (hnB : 2 ≤ nB) :
    twoJordanDim r nA * twoJordanDim r nB = 2 * twoJordanDim r (nA * nB) ↔ r = 2 := by
  constructor
  · intro hEq
    have hzero : twoJordanDim r nA * twoJordanDim r nB - 2 * twoJordanDim r (nA * nB) = 0 :=
      Int.sub_eq_zero.mpr hEq
    rw [p2_jordan_local_tomography_identity] at hzero
    obtain ⟨_, _, hnA0, hnAm0⟩ := int_two_le_facts hnA
    obtain ⟨_, _, hnB0, hnBm0⟩ := int_two_le_facts hnB
    have hr0 : r ≠ 0 := int_ne_zero_of_one_le hr
    rcases Int.mul_eq_zero.mp hzero with h1 | hnBm
    · rcases Int.mul_eq_zero.mp h1 with h2 | hnAm
      · rcases Int.mul_eq_zero.mp h2 with h3 | hr2
        · rcases Int.mul_eq_zero.mp h3 with h4 | hrZero
          · rcases Int.mul_eq_zero.mp h4 with ha | hb
            · exact absurd ha hnA0
            · exact absurd hb hnB0
          · exact absurd hrZero hr0
        · exact Int.sub_eq_zero.mp hr2
      · exact absurd hnAm hnAm0
    · exact absurd hnBm hnBm0
  · intro hr2
    apply Int.sub_eq_zero.mp
    rw [p2_jordan_local_tomography_identity, hr2]
    omega

/-- Corollary P2.2a (`0` axioms): Real QT (`r = 1`) has strictly less local-product
    parameters than global state parameters in EVERY composite dimension `nA, nB ≥ 2`. -/
theorem p2_real_qt_holistic_surplus_all_dims (nA nB : Int)
    (hnA : 2 ≤ nA) (hnB : 2 ≤ nB) :
    twoJordanDim 1 nA * twoJordanDim 1 nB < 2 * twoJordanDim 1 (nA * nB) := by
  obtain ⟨hposA, hposAm, _, _⟩ := int_two_le_facts hnA
  obtain ⟨hposB, hposBm, _, _⟩ := int_two_le_facts hnB
  have hprod : 0 < nA * nB * (nA - 1) * (nB - 1) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hposA hposB) hposAm) hposBm
  have hid := p2_jordan_local_tomography_identity 1 nA nB
  have hneg : nA * nB * 1 * (1 - 2) * (nA - 1) * (nB - 1) =
      -(nA * nB * (nA - 1) * (nB - 1)) := by
    calc nA * nB * 1 * (1 - 2) * (nA - 1) * (nB - 1)
        = (nA * nB * (-1)) * (nA - 1) * (nB - 1) := by rw [Int.mul_one]; rfl
      _ = (-(nA * nB)) * (nA - 1) * (nB - 1) := by rw [Int.mul_neg_one]
      _ = -(nA * nB * (nA - 1) * (nB - 1)) := by rw [Int.neg_mul, Int.neg_mul]
  rw [hneg] at hid
  have hrev : 2 * twoJordanDim 1 (nA * nB) - twoJordanDim 1 nA * twoJordanDim 1 nB =
      nA * nB * (nA - 1) * (nB - 1) := by
    have hflip : -(twoJordanDim 1 nA * twoJordanDim 1 nB - 2 * twoJordanDim 1 (nA * nB)) =
        2 * twoJordanDim 1 (nA * nB) - twoJordanDim 1 nA * twoJordanDim 1 nB := by
      omega
    rw [← hflip, hid, Int.neg_neg]
  have hsubpos : 0 < 2 * twoJordanDim 1 (nA * nB) - twoJordanDim 1 nA * twoJordanDim 1 nB := by
    rw [hrev]
    exact hprod
  exact Int.sub_pos.mp hsubpos

/-- Corollary P2.2b (`0` axioms): Quaternionic QT (`r = 4`) has strictly MORE local-product
    parameters than global state parameters in EVERY composite dimension `nA, nB ≥ 2`. -/
theorem p2_quaternionic_qt_dimensional_deficit_all_dims (nA nB : Int)
    (hnA : 2 ≤ nA) (hnB : 2 ≤ nB) :
    2 * twoJordanDim 4 (nA * nB) < twoJordanDim 4 nA * twoJordanDim 4 nB := by
  obtain ⟨hposA, hposAm, _, _⟩ := int_two_le_facts hnA
  obtain ⟨hposB, hposBm, _, _⟩ := int_two_le_facts hnB
  have hprod : 0 < nA * nB * (nA - 1) * (nB - 1) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hposA hposB) hposAm) hposBm
  have h8 : (0 : Int) < 8 := by decide
  have hid := p2_jordan_local_tomography_identity 4 nA nB
  have hpos8 : nA * nB * 4 * (4 - 2) * (nA - 1) * (nB - 1) =
      8 * (nA * nB * (nA - 1) * (nB - 1)) := by
    have h42 : (4 : Int) * (4 - 2) = 8 := by decide
    calc nA * nB * 4 * (4 - 2) * (nA - 1) * (nB - 1)
        = (nA * nB * (4 * (4 - 2))) * (nA - 1) * (nB - 1) := by rw [Int.mul_assoc (nA * nB) 4 (4 - 2)]
      _ = (nA * nB * 8) * (nA - 1) * (nB - 1) := by rw [h42]
      _ = (8 * (nA * nB)) * (nA - 1) * (nB - 1) := by rw [Int.mul_comm (nA * nB) 8]
      _ = 8 * (nA * nB * (nA - 1) * (nB - 1)) := by simp only [Int.mul_assoc]
  rw [hpos8] at hid
  have hgtzero : 0 < twoJordanDim 4 nA * twoJordanDim 4 nB - 2 * twoJordanDim 4 (nA * nB) := by
    rw [hid]
    exact Int.mul_pos h8 hprod
  exact Int.sub_pos.mp hgtzero

/-- Corollary P2.2c (`0` axioms): Classical simplex theories (`r = 0`) satisfy
    exact local tomography in ALL dimensions `nA, nB`. -/
theorem p2_classical_simplex_local_tomography_all_dims (nA nB : Int) :
    twoJordanDim 0 nA * twoJordanDim 0 nB = 2 * twoJordanDim 0 (nA * nB) := by
  apply Int.sub_eq_zero.mp
  rw [p2_jordan_local_tomography_identity]
  simp

end GRF.PrincipleConstitution
