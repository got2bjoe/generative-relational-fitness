/-
  GRF/HarmonicProportionsAndClosure.lean

  Phase X1–X2 — Independent McClain / Kappraff / Barbour Harmonic Mathematics (ZERO GRF Imports).

  Formalizes integer harmonic proportions, reciprocal means, Pythagorean & syntonic comma
  incommensurability, and unbounded 5-limit expansion from:
    1. McClain (1976), *The Myth of Invariance* (`X-F1`), Chs. 3, 6 & Ch. 29 (pp. 26–29, 61–67, 132):
       reciprocal arithmetic and harmonic means (`IsArithMean`, `IsHarmMean`), `A * H = a * b`,
       `H ≤ A`, `H = A ↔ a = b`, and Sexagesimal `60`-frame identities (`3*4*5=60`, `60^2=3600`, `60^3=216000`).
    2. McClain (1978), *The Pythagorean Plato* (`X-F2`), Atlantis / Magnesia numerical bounds (`720`, `5040`).
    3. Barbour (1951), *Tuning and Temperament* (`X-F5`):
       Pythagorean comma (`3^a ≠ 2^b` for `a ≥ 1`), syntonic comma (`2^a * 5^c ≠ 3^b` for `c ≥ 1`, `81 ≠ 80`),
       and unbounded distinct prime-power ratios / shrinking minimal intervals (`81^k > 80^k`).

  All proofs run purely constructively in Core Lean 4 (`0` axioms `[]`, `0` `Classical.choice`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.HarmonicProportionsAndClosure

/-! ### Part 1: Reciprocal Arithmetic & Harmonic Means (McClain 1976, p. 26) -/

/-- Arithmetic mean witness `2 * A = a + b`. -/
def IsArithMean (a b A : Nat) : Prop := 2 * A = a + b

/-- Harmonic mean witness `(a + b) * H = 2 * a * b`. -/
def IsHarmMean (a b H : Nat) : Prop := (a + b) * H = 2 * a * b

private theorem two_mul_add_two_mul (x d : Nat) :
    x * x + (x + d) * (x + d) = 2 * x * (x + d) + d * d := by
  calc x * x + (x + d) * (x + d)
      = x * x + (x * (x + d) + d * (x + d)) := by rw [Nat.add_mul]
    _ = x * x + (x * x + x * d + (d * x + d * d)) := by rw [Nat.mul_add, Nat.mul_add]
    _ = ((x * x + x * x) + (x * d + d * x)) + d * d := by simp only [Nat.add_assoc]
    _ = (2 * x * x + 2 * x * d) + d * d := by
        rw [Nat.mul_comm d x, ← Nat.two_mul (x * x), ← Nat.two_mul (x * d),
            Nat.mul_assoc 2 x x, Nat.mul_assoc 2 x d]
    _ = 2 * x * (x + d) + d * d := by rw [← Nat.mul_add (2 * x) x d]

private theorem am_gm_diff_le_aux (d x : Nat) : 2 * x * (x + d) ≤ x * x + (x + d) * (x + d) := by
  rw [two_mul_add_two_mul x d]
  exact Nat.le_add_right _ _

private theorem diff_le_nat (x y : Nat) : (x ≤ y → ∃ d, y = x + d) := by
  intro h
  induction h with
  | refl => exact ⟨0, (Nat.add_zero x).symm⟩
  | @step m _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, by rw [hd]; rfl⟩

private theorem am_gm_diff_le {x y : Nat} : 2 * x * y ≤ x * x + y * y := by
  cases Nat.le_total x y with
  | inl hxy =>
    obtain ⟨d, rfl⟩ := diff_le_nat x y hxy
    exact am_gm_diff_le_aux d x
  | inr hyx =>
    obtain ⟨d, rfl⟩ := diff_le_nat y x hyx
    rw [Nat.add_comm ((y + d) * (y + d)) (y * y), Nat.mul_right_comm 2 (y + d) y]
    exact am_gm_diff_le_aux d y

private theorem am_gm_diff_eq {x y : Nat} (h : 2 * x * y = x * x + y * y) : x = y := by
  cases Nat.le_total x y with
  | inl hxy =>
    obtain ⟨d, rfl⟩ := diff_le_nat x y hxy
    rw [two_mul_add_two_mul x d] at h
    have hd2 : 0 = d * d := by
      have h0 : 2 * x * (x + d) + 0 = 2 * x * (x + d) + d * d := by rw [Nat.add_zero]; exact h
      exact Nat.add_left_cancel h0
    cases d with
    | zero => exact (Nat.add_zero x).symm
    | succ d' => exact absurd hd2.symm (Nat.mul_ne_zero (Nat.succ_ne_zero d') (Nat.succ_ne_zero d'))
  | inr hyx =>
    obtain ⟨d, rfl⟩ := diff_le_nat y x hyx
    rw [Nat.add_comm ((y + d) * (y + d)) (y * y), Nat.mul_right_comm 2 (y + d) y, two_mul_add_two_mul y d] at h
    have hd2 : 0 = d * d := by
      have h0 : 2 * y * (y + d) + 0 = 2 * y * (y + d) + d * d := by rw [Nat.add_zero]; exact h
      exact Nat.add_left_cancel h0
    cases d with
    | zero => exact Nat.add_zero y
    | succ d' => exact absurd hd2.symm (Nat.mul_ne_zero (Nat.succ_ne_zero d') (Nat.succ_ne_zero d'))

private theorem expand_sq_add (a b : Nat) : (a + b) * (a + b) = a * a + b * b + 2 * a * b := by
  calc (a + b) * (a + b)
      = a * (a + b) + b * (a + b) := Nat.add_mul a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [Nat.mul_add, Nat.mul_add]
    _ = (a * a + b * b) + (a * b + b * a) := by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    _ = a * a + b * b + 2 * a * b := by rw [Nat.mul_comm b a, ← Nat.two_mul (a * b), Nat.mul_assoc]

private theorem four_split (a b : Nat) : 4 * a * b = 2 * a * b + 2 * a * b := by
  calc 4 * a * b = (2 + 2) * a * b := rfl
    _ = (2 * a + 2 * a) * b := by rw [Nat.add_mul]
    _ = 2 * a * b + 2 * a * b := Nat.add_mul (2 * a) (2 * a) b

/-- Theorem X2.4 (`0` axioms — McClain 1976 Reciprocal Means & Mean Inequality):
    For all `a, b, A, H : Nat` with `1 ≤ a + b`:
    1. `A * H = a * b` (geometric mean-square invariance);
    2. `H ≤ A`;
    3. `H = A` holds if and only if `a = b` (verified on concrete octave `a = 6, b = 12 → A = 9, H = 8`). -/
theorem x2_mcclain_reciprocal_means_and_invariance :
    (∀ a b A H : Nat, 1 ≤ a + b → IsArithMean a b A → IsHarmMean a b H →
      A * H = a * b ∧ H ≤ A ∧ (H = A → a = b)) ∧
    (∀ a A : Nat, IsArithMean a a A → A = a ∧ IsHarmMean a a A) ∧
    (IsArithMean 6 12 9 ∧ IsHarmMean 6 12 8 ∧ 8 < 9 ∧ 9 * 8 = 6 * 12) := by
  refine ⟨?_, ?_, rfl, rfl, Nat.lt_succ_self 8, rfl⟩
  · intro a b A H hPos hA hH
    have h4AH : 2 * (a + b) * (A * H) = 2 * (a + b) * (a * b) := by
      calc 2 * (a + b) * (A * H)
          = (2 * A) * ((a + b) * H) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = (a + b) * (2 * a * b) := by rw [hA, hH]
        _ = 2 * (a + b) * (a * b) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hc : 1 ≤ 2 * (a + b) := Nat.le_trans hPos (by
      rw [Nat.two_mul]; exact Nat.le_add_right (a + b) (a + b))
    have hProd : A * H = a * b := Nat.eq_of_mul_eq_mul_left hc h4AH
    have h4 : 4 * a * b ≤ (a + b) * (a + b) := by
      rw [expand_sq_add a b, four_split a b]
      exact Nat.add_le_add_right am_gm_diff_le (2 * a * b)
    have hScaleH : 2 * (a + b) * H = 4 * a * b := by
      calc 2 * (a + b) * H = 2 * ((a + b) * H) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * a * b) := by rw [hH]
        _ = 4 * a * b := by simp only [← Nat.mul_assoc]
    have hScaleA : 2 * (a + b) * A = (a + b) * (a + b) := by
      calc 2 * (a + b) * A = (a + b) * (2 * A) := by
            rw [Nat.mul_comm 2 (a + b), Nat.mul_assoc]
        _ = (a + b) * (a + b) := by rw [hA]
    have hLe : H ≤ A := by
      apply Nat.le_of_mul_le_mul_left _ hc
      rw [hScaleH, hScaleA]
      exact h4
    refine ⟨hProd, hLe, ?_⟩
    intro hEq
    rw [hEq, hScaleA] at hScaleH
    rw [expand_sq_add a b, four_split a b] at hScaleH
    exact am_gm_diff_eq (Nat.add_right_cancel hScaleH).symm
  · intro a A hA
    have ha : 2 * A = 2 * a := by
      calc 2 * A = a + a := hA
        _ = 2 * a := (Nat.two_mul a).symm
    have hAa : A = a := Nat.eq_of_mul_eq_mul_left (Nat.succ_le_succ (Nat.zero_le 1)) ha
    refine ⟨hAa, ?_⟩
    unfold IsHarmMean
    rw [hAa, ← Nat.two_mul a, Nat.mul_assoc 2 a a]

/-! ### Part 2: Pythagorean & Syntonic Comma Obstructions (McClain 1976; Barbour 1951) -/

private theorem pow3_mod2_eq_one (a : Nat) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => rfl
  | succ a' ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem pow2_mod2_eq_zero (b : Nat) (hb : 1 ≤ b) : 2 ^ b % 2 = 0 := by
  cases b with
  | zero => exact absurd hb (Nat.not_succ_le_zero 0)
  | succ b' =>
    rw [Nat.pow_succ]
    exact Nat.mul_mod_left (2 ^ b') 2

private theorem pow3_ge_three (a : Nat) (ha : 1 ≤ a) : 3 ≤ 3 ^ a := by
  cases a with
  | zero => exact absurd ha (Nat.not_succ_le_zero 0)
  | succ a' =>
    rw [Nat.pow_succ]
    have hPos : 1 ≤ 3 ^ a' := Nat.pow_pos (Nat.succ_le_succ (Nat.zero_le 2))
    calc 3 = 1 * 3 := (Nat.one_mul 3).symm
      _ ≤ 3 ^ a' * 3 := Nat.mul_le_mul_right 3 hPos

private theorem pow3_mod5_ne_zero (b : Nat) : 3 ^ b % 5 ≠ 0 := by
  have hCycle : 3 ^ b % 5 = 1 ∨ 3 ^ b % 5 = 2 ∨ 3 ^ b % 5 = 3 ∨ 3 ^ b % 5 = 4 := by
    induction b with
    | zero => exact Or.inl rfl
    | succ b' ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      rcases ih with h | h | h | h
      · rw [h]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h]; exact Or.inl rfl
      · rw [h]; exact Or.inr (Or.inr (Or.inr rfl))
      · rw [h]; exact Or.inr (Or.inl rfl)
  rcases hCycle with h | h | h | h <;> rw [h] <;> exact Nat.noConfusion

private theorem mul_pow5_mod5_zero (a c : Nat) (hc : 1 ≤ c) : (2 ^ a * 5 ^ c) % 5 = 0 := by
  cases c with
  | zero => exact absurd hc (Nat.not_succ_le_zero 0)
  | succ c' =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have h5 : 5 ^ c' * 5 % 5 = 0 := Nat.mul_mod_left (5 ^ c') 5
    rw [h5, Nat.mul_zero]

/-- Theorem X2.5 (`0` axioms — Pythagorean & Syntonic Comma Non-Closure):
    1. No positive stack of pure fifths (`3^a`, `a ≥ 1`) closes onto any octave (`2^b`);
    2. No non-trivial `5`-limit major third / octave stack (`2^a * 5^c`, `c ≥ 1`) matches any stack of fifths (`3^b`);
    3. Concrete syntonic comma defect (`3^4 = 81`, `2^4 * 5 = 80`, `81 ≠ 80`). -/
theorem x2_pythagorean_and_syntonic_comma_obstructions :
    (∀ a b : Nat, 1 ≤ a → 3 ^ a ≠ 2 ^ b) ∧
    (∀ a b c : Nat, 1 ≤ c → 2 ^ a * 5 ^ c ≠ 3 ^ b) ∧
    (3 ^ 4 = 81 ∧ 2 ^ 4 * 5 = 80 ∧ 81 ≠ 80) := by
  refine ⟨?_, ?_, rfl, rfl, fun h => Nat.lt_irrefl 80 (Nat.lt_of_lt_of_eq (Nat.lt_succ_self 80) h)⟩
  · intro a b ha hEq
    cases b with
    | zero =>
      have h3 := pow3_ge_three a ha
      rw [hEq, Nat.pow_zero] at h3
      exact Nat.not_le_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) h3
    | succ b' =>
      have hL := pow3_mod2_eq_one a
      have hR := pow2_mod2_eq_zero (b' + 1) (Nat.succ_le_succ (Nat.zero_le b'))
      rw [hEq, hR] at hL
      exact Nat.noConfusion hL
  · intro a b c hc hEq
    have hL := mul_pow5_mod5_zero a c hc
    have hR := pow3_mod5_ne_zero b
    rw [hEq] at hL
    exact hR hL

/-! ### Part 3: McClain 5-Limit `60`-Frame & Unbounded Comma Crowding (1976 / 1978) -/

private theorem pow_strict_mono_base3 {m n : Nat} (h : m < n) : 3 ^ m < 3 ^ n := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ n' ih =>
    have hStep : 3 ^ n' < 3 ^ (n' + 1) := by
      rw [Nat.pow_succ]
      have hPos : 1 ≤ 3 ^ n' := Nat.pow_pos (Nat.succ_le_succ (Nat.zero_le 2))
      calc 3 ^ n' = 3 ^ n' * 1 := (Nat.mul_one _).symm
        _ < 3 ^ n' * 3 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hPos
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt => exact Nat.lt_trans (ih hlt) hStep
    | inr heq => rw [heq]; exact hStep

private theorem comma_pow_strict_gt_succ (k' : Nat) : 80 ^ (k' + 1) < 81 ^ (k' + 1) := by
  induction k' with
  | zero => exact Nat.lt_succ_self 80
  | succ m ih =>
    rw [Nat.pow_succ 80 (m + 1), Nat.pow_succ 81 (m + 1)]
    calc 80 ^ (m + 1) * 80
        < 81 ^ (m + 1) * 80 := Nat.mul_lt_mul_of_pos_right ih (Nat.succ_le_succ (Nat.zero_le 79))
      _ < 81 ^ (m + 1) * 81 := by
          have h81Pos : 0 < 81 ^ (m + 1) := Nat.pow_pos (Nat.succ_le_succ (Nat.zero_le 80))
          exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self 80) h81Pos

private theorem comma_pow_strict_gt (k : Nat) (hk : 1 ≤ k) : 80 ^ k < 81 ^ k := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k' => exact comma_pow_strict_gt_succ k'

/-- Theorem X2.6 (`0` axioms — McClain 5-Limit `60`-Frame & Unbounded Comma Drift):
    1. Exact historical `60`-frame and Plato's *Laws* / *Timaeus* proportions (`3*4*5=60`, `60^2=3600`, `60^3=216000`, `720=12*60`, `5040=7*720`);
    2. Pure fifth powers `3 ^ n` remain strictly injective (`m ≠ n → 3 ^ m ≠ 3 ^ n`), generating arbitrarily many distinct pitch-class ratios as depth `N` grows;
    3. Iterated syntonic commas diverge strictly (`80 ^ k < 81 ^ k` for all `k ≥ 1`). -/
theorem x2_mcclain_five_limit_expansion_and_comma_crowding :
    (3 * 4 * 5 = 60 ∧ 60 ^ 2 = 3600 ∧ 60 ^ 3 = 216000 ∧ 720 = 12 * 60 ∧ 5040 = 7 * 720) ∧
    (∀ m n : Nat, m ≠ n → 3 ^ m ≠ 3 ^ n) ∧
    (∀ k : Nat, 1 ≤ k → 80 ^ k < 81 ^ k) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, comma_pow_strict_gt⟩
  intro m n hNe
  cases Nat.lt_or_gt_of_ne hNe with
  | inl hlt => exact Nat.ne_of_lt (pow_strict_mono_base3 hlt)
  | inr hgt => exact Nat.ne_of_gt (pow_strict_mono_base3 hgt)

end GRF.HarmonicProportionsAndClosure
