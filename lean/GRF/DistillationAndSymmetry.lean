/-
  GRF/DistillationAndSymmetry.lean

  Phase S1, S3 & S5 — Exact BS09 Distillation, Symmetry Obstruction (CE28),
  and Intrinsic Measurement Classicality Bound (`0` `Classical.choice`).

  Establishes cleanly:
    1. `s1_bs09_symmetric_distillation_exact`:
       Proves the exact 16-entry operational recurrence of Brunner & Skrzypczyk
       (2009, PRL 102, 160403, Eqs. 5–6) directly on integer-scaled joint boxes
       `mixSym D p = ε PR + (1-ε) P_C`:
         `wireBS09 (mixSym D p) false = mixSym (2*D*D) (p * (3*D - p))`
       (i.e. `ε' = ε(3 - ε)/2`), proves strict amplification for all `0 < p < D`,
       and verifies `707/250 = 2.828 < 2√2 -> 767651/250000 = 3.070604 > 2√2`.
    2. `s1_biased_p11_flipped_wiring_realizes_two_minus_eps`:
       Proves Phase R's algebraic recurrence `ε' = ε(2 - ε)` is realized
       entry-for-entry across all 16 entries by the flipped parity wiring on the
       biased deterministic local mix `mixBiased D p = ε PR + (1-ε) P_{11}`.
    3. `s3_symmetry_obstruction_no_equivariant_choice` (`0` axioms):
       No symmetry-equivariant deterministic choice exists on a free orbit.
    4. Counterexample CE28 (`s3_ce28_lex_probe_breaks_relabeling_invariance`, `0` axioms):
       Reproduces the S3 witness `[(0,1),(0,2),(0,3),(0,4),(1,5),(3,5)]` vs.
       `0 ↔ 2` swap (`0` vs `1` under lexicographic pick), while intrinsic `AllClose`
       (`0 = 0`) and `SymProbe` (`(2, 4, 6)`, i.e. `1/3, 2/3`) remain invariant.
    5. `s5_factorized_intrinsic_symprobe_forces_classical_chsh_le_two`:
       General bounded bilinear proof that factorized intrinsic region probes
       obey `|CHSH| ≤ 2 * D^2` unconditionally.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.DistillationAndSymmetry

/-! ### 1. S1 — Exact 16-Entry BS09 Operational Distillation -/

/-- Integer-scaled (`× 2*D`) symmetric correlated noisy PR box:
    `mixSym D p a b x y` corresponds to `(2*D) * (ε * PR + (1 - ε) * P_C)` with `ε = p / D`. -/
def mixSym (D p : Int) (a b x y : Bool) : Int :=
  (if xor a b == (x && y) then p else 0) + (if a == b then (D - p) else 0)

private theorem mul_two_right (a b : Int) : a * (2 * b) = 2 * (a * b) := by
  rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]

private theorem mul_three_right (a b : Int) : a * (3 * b) = 3 * (a * b) := by
  rw [← Int.mul_assoc, Int.mul_comm a 3, Int.mul_assoc]

/-- Integer-scaled (`× 2*D`) biased deterministic noisy PR box:
    `mixBiased D p a b x y` corresponds to `(2*D) * (ε * PR + (1 - ε) * P_{11})` with `ε = p / D`. -/
def mixBiased (D p : Int) (a b x y : Bool) : Int :=
  (if xor a b == (x && y) then p else 0) + (if a && b then 2 * (D - p) else 0)

/-- Sum over `Bool`. -/
def sumBool (f : Bool → Int) : Int := f false + f true

/-- Exact 16-entry BS09 2-copy parity wiring:
    `x1 = x`, `y1 = y`, `x2 = x && a1`, `y2 = y && b1`,
    `a = a1 ^^ a2 ^^ flip`, `b = b1 ^^ b2 ^^ flip`. -/
def wireBS09 (P : Bool → Bool → Bool → Bool → Int) (flip : Bool) (a b x y : Bool) : Int :=
  sumBool fun a1 => sumBool fun b1 => sumBool fun a2 => sumBool fun b2 =>
    if (xor (xor a1 a2) flip == a && xor (xor b1 b2) flip == b)
    then P a1 b1 x y * P a2 b2 (x && a1) (y && b1)
    else 0

/-- S1.1 (`0` `Classical.choice` — Exact BS09 Eqs. 5–6 Derivation & Witness):
    1. Exact 16-entry identity `wireBS09 (mixSym D p) false = mixSym (2*D*D) (p*(3*D - p))`
       (i.e. `ε' = ε(3 - ε)/2`).
    2. General strict amplification `2*D*p < p*(3*D - p) < 2*D*D` for all `0 < p < D`.
    3. Witness `414 / 1000` (`707/250 = 2.828 < 2√2`) distills in 1 step to
       `267651 / 500000` (`767651/250000 = 3.070604 > 2√2`). -/
theorem s1_bs09_symmetric_distillation_exact :
    (∀ D p : Int, ∀ a b x y : Bool,
      wireBS09 (mixSym D p) false a b x y = mixSym (2 * D * D) (p * (3 * D - p)) a b x y) ∧
    (∀ D p : Int, 0 < p → p < D →
      2 * D * p < p * (3 * D - p) ∧ p * (3 * D - p) < 2 * D * D) ∧
    (let p0 : Int := 414
     let D0 : Int := 1000
     let p1 := p0 * (3 * D0 - p0)
     let D1 := 2 * D0 * D0
     (707 : Int) * 707 < 8 * 250 * 250 ∧
     p1 = 1070604 ∧ D1 = 2000000 ∧
     (767651 : Int) * 767651 > 8 * 250000 * 250000) := by
  refine ⟨?_, ?_, by decide⟩
  · intro D p a b x y
    have hpd : p * D = D * p := Int.mul_comm p D
    cases a <;> cases b <;> cases x <;> cases y <;>
      · dsimp [wireBS09, sumBool, mixSym]
        simp only [Int.add_zero, Int.zero_add, Int.mul_zero, Int.zero_mul,
                   Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
                   Int.mul_assoc, mul_three_right, hpd]
        omega
  · intro D p hp hpD
    have hDmP : 0 < D - p := Int.sub_pos.mpr hpD
    have hStep1 : 0 < p * (D - p) := Int.mul_pos hp hDmP
    have hTwoDmP : 0 < 2 * D - p := by
      have hDpos : 0 < D := Int.lt_trans hp hpD
      have hSum : 0 < D + (D - p) := Int.add_pos hDpos hDmP
      have hId : D + (D - p) = 2 * D - p := by omega
      rw [← hId]
      exact hSum
    have hStep2 : 0 < (D - p) * (2 * D - p) := Int.mul_pos hDmP hTwoDmP
    have hpd : p * D = D * p := Int.mul_comm p D
    refine ⟨Int.sub_pos.mp ?_, Int.sub_pos.mp ?_⟩
    · have hId : p * (3 * D - p) - 2 * D * p = p * (D - p) := by
        simp only [Int.mul_sub, Int.mul_assoc, mul_three_right, hpd]
        omega
      rw [hId]
      exact hStep1
    · have hId : 2 * D * D - p * (3 * D - p) = (D - p) * (2 * D - p) := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, mul_two_right, mul_three_right, hpd]
        omega
      rw [hId]
      exact hStep2

/-- S1.2 (`0` `Classical.choice` — Exact Operational Realization of `ε(2 - ε)`):
    Flipped BS09 parity wiring on the biased deterministic-local mix `mixBiased D p`
    reproduces `ε' = ε(2 - ε)` across ALL 16 joint `(a, b, x, y)` entries (`2*D` scale). -/
theorem s1_biased_p11_flipped_wiring_realizes_two_minus_eps :
    ∀ D p : Int, ∀ a b x y : Bool,
      wireBS09 (mixBiased D p) true a b x y = 2 * mixBiased (D * D) (p * (2 * D - p)) a b x y := by
  intro D p a b x y
  have hpd : p * D = D * p := Int.mul_comm p D
  cases a <;> cases b <;> cases x <;> cases y <;>
    · dsimp [wireBS09, sumBool, mixBiased]
      simp only [Int.add_zero, Int.zero_add, Int.mul_zero, Int.zero_mul,
                 Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
                 Int.mul_assoc, mul_two_right, hpd]
      omega

/-! ### 2. S3 — Symmetry Obstruction & CE28 Witness Verification -/

/-- S3.1 (`0` axioms — Symmetry Obstruction to Deterministic Equivariant Selection):
    No symmetry-fixed deterministic choice `f` can exist inside a free symmetry orbit
    (`∀ x, Elig x → σ x ≠ x`). -/
theorem s3_symmetry_obstruction_no_equivariant_choice {X : Type}
    (Elig : X → Prop) (σ : X → X) (hFree : ∀ x, Elig x → σ x ≠ x) :
    ¬ ∃ f : X, Elig f ∧ σ f = f := by
  rintro ⟨f, hElig, hFix⟩
  exact hFree f hElig hFix

/-- Structural adjacency predicate over an edge list on `Nat` vertices (`0` axioms). -/
def hasEdgeNat : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | (a, b) :: rest, u, v =>
      ((Nat.beq a u && Nat.beq b v) || (Nat.beq a v && Nat.beq b u)) || hasEdgeNat rest u v

/-- All 15 unordered vertex pairs `(u, w)` with `u < w` on `{0..5}`. -/
def pairs6Nat : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),
   (1,2),(1,3),(1,4),(1,5),
   (2,3),(2,4),(2,5),
   (3,4),(3,5),
   (4,5)]

/-- All 20 unordered vertex triples `(a, b, c)` with `a < b < c` on `{0..5}`. -/
def triples6Nat : List (Nat × Nat × Nat) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
   (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),
   (2,3,4),(2,3,5),(2,4,5),
   (3,4,5)]

/-- True iff `u` and `w` share a neighbor inside measurement region `{0, 1, 2}`. -/
def hasSharedInA (edges : List (Nat × Nat)) (u w : Nat) : Bool :=
  (hasEdgeNat edges u 0 && hasEdgeNat edges 0 w) ||
  (hasEdgeNat edges u 1 && hasEdgeNat edges 1 w) ||
  (hasEdgeNat edges u 2 && hasEdgeNat edges 2 w)

/-- Filter candidate pairs touching `{0, 1, 2}` with a shared neighbor in `{0, 1, 2}`. -/
def filterPairsA (edges : List (Nat × Nat)) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (u, w) :: rest =>
      let keep := !(hasEdgeNat edges u w) && (Nat.blt u 3 || Nat.blt w 3) && hasSharedInA edges u w
      if keep then (u, w) :: filterPairsA edges rest else filterPairsA edges rest

/-- Eligible `local_probe` candidate pairs touching measurement region `{0, 1, 2}`
    with a shared neighbor inside `{0, 1, 2}`. -/
def eligiblePairsA (edges : List (Nat × Nat)) : List (Nat × Nat) :=
  filterPairsA edges pairs6Nat

/-- Count triangles touching `{0, 1, 2}` in `edges`. -/
def countTriA (edges : List (Nat × Nat)) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (a, b, c) :: rest =>
      let inc :=
        if (Nat.blt a 3 || Nat.blt b 3 || Nat.blt c 3) &&
           hasEdgeNat edges a b && hasEdgeNat edges b c && hasEdgeNat edges a c
        then 1 else 0
      inc + countTriA edges rest

/-- Parity mod 2 of triangles touching `{0, 1, 2}` in `edges`. -/
def triParityA (edges : List (Nat × Nat)) : Nat :=
  countTriA edges triples6Nat % 2

/-- Lexicographic first-eligible outcome (Phase R probe, order-dependent). -/
def lexOutcomeA (edges : List (Nat × Nat)) : Nat :=
  match eligiblePairsA edges with
  | [] => triParityA edges
  | e :: _ => triParityA (e :: edges)

/-- Intrinsic simultaneous closure (`AllClose`, permutation-invariant). -/
def allCloseOutcomeA (edges : List (Nat × Nat)) : Nat :=
  triParityA (eligiblePairsA edges ++ edges)

/-- Tally zero/one outcomes across eligible pairs structurally. -/
def tallySym (edges : List (Nat × Nat)) : List (Nat × Nat) → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | e :: rest =>
      let (n0, n1, tot) := tallySym edges rest
      if Nat.beq (triParityA (e :: edges)) 0 then (n0 + 1, n1, tot + 1)
      else (n0, n1 + 1, tot + 1)

/-- Intrinsic uniform symmetry-preserving distribution counts `(n0, n1, total)`. -/
def symCountsA (edges : List (Nat × Nat)) : Nat × Nat × Nat :=
  tallySym edges (eligiblePairsA edges)

def origEdgesS3 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,5),(3,5)]

def relabEdgesS3 : List (Nat × Nat) :=
  [(1,2),(0,2),(2,3),(2,4),(1,5),(3,5)]

/-- Counterexample CE28 (`0` axioms — Verification of S3 Relabeling Witness):
    1. Phase R lexicographic selection breaks relabeling invariance (`0 ≠ 1`) on
       the `0 ↔ 2` relabeled isomorphic pair `origEdgesS3` / `relabEdgesS3`;
    2. Intrinsic simultaneous closure `allCloseOutcomeA` stays invariant (`0 = 0`);
    3. Intrinsic symmetry-preserving `symCountsA` stays invariant (`(2, 4, 6)`, i.e. `1/3, 2/3`). -/
theorem s3_ce28_lex_probe_breaks_relabeling_invariance :
    lexOutcomeA origEdgesS3 = 0 ∧
    lexOutcomeA relabEdgesS3 = 1 ∧
    allCloseOutcomeA origEdgesS3 = 0 ∧
    allCloseOutcomeA relabEdgesS3 = 0 ∧
    symCountsA origEdgesS3 = (2, 4, 6) ∧
    symCountsA relabEdgesS3 = (2, 4, 6) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. S5 — General Classicality Bound for Factorized Intrinsic Region Probes -/

/-- Helper: if `-D ≤ x ≤ D` and `0 ≤ D` and `0 ≤ y`, then `-(D * y) ≤ x * y ≤ D * y`. -/
private theorem abs_mul_bound_nonneg {D x y : Int}
    (hxLo : -D ≤ x) (hxHi : x ≤ D) (hy : 0 ≤ y) :
    -(D * y) ≤ x * y ∧ x * y ≤ D * y := by
  refine ⟨?_, ?_⟩
  · have h1 : 0 ≤ x + D := by omega
    have h2 : 0 ≤ (x + D) * y := Int.mul_nonneg h1 hy
    rw [Int.add_mul] at h2
    omega
  · have h1 : 0 ≤ D - x := Int.sub_nonneg.mpr hxHi
    have h2 : 0 ≤ (D - x) * y := Int.mul_nonneg h1 hy
    rw [Int.sub_mul] at h2
    omega

private theorem int_nonneg_or_neg_nonneg (z : Int) : 0 ≤ z ∨ 0 ≤ -z := by
  cases z with
  | ofNat n => left; exact Int.ofNat_le.mpr (Nat.zero_le n)
  | negSucc n => right; exact Int.ofNat_le.mpr (Nat.zero_le (n + 1))

/-- S5.1 (`0` `Classical.choice` — Intrinsic Factorized Region Probes Remain Classical):
    For ANY integer expectation scale `D ≥ 0` and local bounded expectations
    `eA0, eA1, eB0, eB1 ∈ [-D, D]` of independent disjoint region probes,
    the joint CHSH value satisfies `|S| ≤ 2 * D^2` unconditionally. -/
theorem s5_factorized_intrinsic_symprobe_forces_classical_chsh_le_two
    (D eA0 eA1 eB0 eB1 : Int)
    (hD : 0 ≤ D)
    (hA0L : -D ≤ eA0) (hA0U : eA0 ≤ D)
    (hA1L : -D ≤ eA1) (hA1U : eA1 ≤ D)
    (hB0L : -D ≤ eB0) (hB0U : eB0 ≤ D)
    (hB1L : -D ≤ eB1) (hB1U : eB1 ≤ D) :
    let S := eA0 * eB0 + eA0 * eB1 + eA1 * eB0 - eA1 * eB1;
    -(2 * D * D) ≤ S ∧ S ≤ 2 * D * D := by
  intro S
  have hS : S = eA0 * (eB0 + eB1) + eA1 * (eB0 - eB1) := by
    dsimp [S]
    rw [Int.mul_add, Int.mul_sub]
    omega
  rw [hS]
  rcases int_nonneg_or_neg_nonneg (eB0 + eB1) with h1pos | h1neg
  · rcases int_nonneg_or_neg_nonneg (eB0 - eB1) with h2pos | h2neg
    · have h1 := abs_mul_bound_nonneg hA0L hA0U h1pos
      have h2 := abs_mul_bound_nonneg hA1L hA1U h2pos
      have hSum : D * (eB0 + eB1) + D * (eB0 - eB1) ≤ 2 * (D * D) := by
        have hId : D * (eB0 + eB1) + D * (eB0 - eB1) = 2 * (D * eB0) := by
          rw [Int.mul_add, Int.mul_sub]
          omega
        have hRem : 0 ≤ 2 * D * (D - eB0) :=
          Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) hD) (Int.sub_nonneg.mpr hB0U)
        rw [Int.mul_sub, Int.mul_assoc 2 D D, Int.mul_assoc 2 D eB0] at hRem
        rw [hId]
        omega
      simp only [Int.mul_assoc]
      exact ⟨by omega, by omega⟩
    · have h2neg' : 0 ≤ eB1 - eB0 := by omega
      have h1 := abs_mul_bound_nonneg hA0L hA0U h1pos
      have h2 := abs_mul_bound_nonneg (show -D ≤ -eA1 by omega) (show -eA1 ≤ D by omega) h2neg'
      have hFlip : -eA1 * (eB1 - eB0) = eA1 * (eB0 - eB1) := by
        rw [Int.neg_mul, Int.mul_sub, Int.mul_sub]
        omega
      rw [hFlip] at h2
      have hSum : D * (eB0 + eB1) + D * (eB1 - eB0) ≤ 2 * (D * D) := by
        have hId : D * (eB0 + eB1) + D * (eB1 - eB0) = 2 * (D * eB1) := by
          rw [Int.mul_add, Int.mul_sub]
          omega
        have hRem : 0 ≤ 2 * D * (D - eB1) :=
          Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) hD) (Int.sub_nonneg.mpr hB1U)
        rw [Int.mul_sub, Int.mul_assoc 2 D D, Int.mul_assoc 2 D eB1] at hRem
        rw [hId]
        omega
      simp only [Int.mul_assoc]
      exact ⟨by omega, by omega⟩
  · rcases int_nonneg_or_neg_nonneg (eB0 - eB1) with h2pos | h2neg
    · have h1 := abs_mul_bound_nonneg (show -D ≤ -eA0 by omega) (show -eA0 ≤ D by omega) h1neg
      have h2 := abs_mul_bound_nonneg hA1L hA1U h2pos
      have hFlip : -eA0 * -(eB0 + eB1) = eA0 * (eB0 + eB1) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [hFlip] at h1
      have hSum : D * -(eB0 + eB1) + D * (eB0 - eB1) ≤ 2 * (D * D) := by
        have hId : D * -(eB0 + eB1) + D * (eB0 - eB1) = -(2 * (D * eB1)) := by
          rw [Int.mul_neg, Int.mul_add, Int.mul_sub]
          omega
        have hRem : 0 ≤ 2 * D * (D + eB1) :=
          Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) hD) (by omega)
        rw [Int.mul_add, Int.mul_assoc 2 D D, Int.mul_assoc 2 D eB1] at hRem
        rw [hId]
        omega
      simp only [Int.mul_assoc]
      exact ⟨by omega, by omega⟩
    · have h2neg' : 0 ≤ eB1 - eB0 := by omega
      have h1 := abs_mul_bound_nonneg (show -D ≤ -eA0 by omega) (show -eA0 ≤ D by omega) h1neg
      have h2 := abs_mul_bound_nonneg (show -D ≤ -eA1 by omega) (show -eA1 ≤ D by omega) h2neg'
      have hF1 : -eA0 * -(eB0 + eB1) = eA0 * (eB0 + eB1) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have hF2 : -eA1 * (eB1 - eB0) = eA1 * (eB0 - eB1) := by
        rw [Int.neg_mul, Int.mul_sub, Int.mul_sub]
        omega
      rw [hF1] at h1
      rw [hF2] at h2
      have hSum : D * -(eB0 + eB1) + D * (eB1 - eB0) ≤ 2 * (D * D) := by
        have hId : D * -(eB0 + eB1) + D * (eB1 - eB0) = -(2 * (D * eB0)) := by
          rw [Int.mul_neg, Int.mul_add, Int.mul_sub]
          omega
        have hRem : 0 ≤ 2 * D * (D + eB0) :=
          Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) hD) (by omega)
        rw [Int.mul_add, Int.mul_assoc 2 D D, Int.mul_assoc 2 D eB0] at hRem
        rw [hId]
        omega
      simp only [Int.mul_assoc]
      exact ⟨by omega, by omega⟩

end GRF.DistillationAndSymmetry
