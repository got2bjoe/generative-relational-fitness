/-
  GRF/AncientHarmonicMatrices.lean

  Phase X+1 (Stage 1 — ZERO GRF.* Imports): Independent Formal Reconstruction of McClain
  Harmonic Yantra Matrices, Atlantis Concentric Octave Bounds, and Universal Pigeonhole
  Comma Crowding (`X9.1–X9.2`).

  Addresses GPT's original-intent audit (`98f4403`) on its own independent mathematical
  terms BEFORE any GRF predicate is introduced:
    1. `xplus_mcclain_reciprocal_yantra_and_atlantis_octaves`:
       Reconstructs McClain (1976) *The Myth of Invariance*:
       - Chart 3 (p. 13): exact `30:60` Hindu-Greek diatonic ratios (`15:16`, `8:9`, `9:10`)
         and reciprocal harmonic pairing (`30*60 = 36*50 = 40*45 = 1800`);
       - Universal `3^p * 5^q` yantra multiplicative reciprocity
         (`yantraVal p q * yantraVal (P - p) (Q - q) = yantraVal P Q` for `p ≤ P, q ≤ Q`);
       - Chart 25 (p. 110): `144000 = 2^7 * 3^2 * 5^3`;
       - Chart 44–45 (pp. 166–169, *Plain & Islands of Atlantis*): `60^1..60^4` boundaries
         (`60, 3600, 216000, 12960000`) and concentric octave doubles (`30:60`, `1800:3600`,
         `108000:216000`, `6480000:12960000`).
       (Historical/textual interpretations are strictly separated from arithmetic theorems.)
    2. `xplus_octave_reduced_fifth_powers_distinct`:
       Constructs explicit octave-normalization exponent `octExp3 n` proving universally
       that `2 ^ octExp3 n ≤ 3 ^ n < 2 ^ (octExp3 n + 1)`, and proves that ALL octave-reduced
       pure fifths remain pairwise distinct (`m ≠ n → 3 ^ m * 2 ^ a ≠ 3 ^ n * 2 ^ b`).
    3. `xplus_universal_arbitrary_small_harmonic_gaps`:
       Replaces the bounded `N = 1..6` Python sweep with a universal Core Lean 4 theorem:
       for EVERY precision denominator `M ≥ 1`, constructive finite pigeonhole produces
       distinct fifth powers `m < n ≤ M` whose octave-reduced positions share the exact same
       `1/M` unit bin (`octBin M m = octBin M n`), proving arbitrarily small distinct gaps
       without `Classical.choice`.

  Primary Sources:
    - Ernest G. McClain (1976), *The Myth of Invariance*, Charts 3, 25, 44, 45 (pp. 13, 110, 166–169)
    - Jay Kappraff (2006, 2007), reciprocal harmonic arrays (PDFs on offline DGX queued separately)

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.AncientHarmonicMatrices

/-! ### Part 1: McClain Yantra Matrices & Atlantis Concentric Octave Bounds (`X9.1–X9.2`) -/

/-- General `(p, q)` entry `3^p * 5^q` of a McClain tonal yantra lattice. -/
def yantraVal (p q : Nat) : Nat :=
  3 ^ p * 5 ^ q

private theorem yantra_reciprocity (p q P Q : Nat) (hp : p ≤ P) (hq : q ≤ Q) :
    yantraVal p q * yantraVal (P - p) (Q - q) = yantraVal P Q := by
  unfold yantraVal
  have h3 : 3 ^ p * 3 ^ (P - p) = 3 ^ P := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hp]
  have h5 : 5 ^ q * 5 ^ (Q - q) = 5 ^ Q := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hq]
  calc (3 ^ p * 5 ^ q) * (3 ^ (P - p) * 5 ^ (Q - q))
      = (3 ^ p * 3 ^ (P - p)) * (5 ^ q * 5 ^ (Q - q)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (5 ^ q) (3 ^ (P - p)) (5 ^ (Q - q)), ← Nat.mul_assoc]
    _ = 3 ^ P * 5 ^ Q := by rw [h3, h5]

/-- Theorem X+1 (Zero `Classical.choice` — McClain Yantra Reciprocity & Atlantis Octaves):
    1. Chart 3 (`30:60`): exact step proportions (`15:16`, `8:9`, `9:10`) and `1800`
       reciprocal pairing (`30*60 = 36*50 = 40*45 = 1800`);
    2. Universal `3^p * 5^q` yantra symmetry: opposite corners multiply to `yantraVal P Q`;
    3. Chart 25 (`144,000 = 2^7 * 3^2 * 5^3`) & Chart 44–45 Atlantis octave bounds
       (`60, 3600, 216000, 12960000` and octave doubles `30:60` through `6480000:12960000`). -/
theorem xplus_mcclain_reciprocal_yantra_and_atlantis_octaves :
    (30 * 16 = 32 * 15 ∧ 32 * 9 = 36 * 8 ∧ 36 * 10 = 40 * 9 ∧
     40 * 9 = 45 * 8 ∧ 45 * 16 = 48 * 15 ∧ 48 * 9 = 54 * 8 ∧ 54 * 10 = 60 * 9) ∧
    (30 * 60 = 1800 ∧ 36 * 50 = 1800 ∧ 40 * 45 = 1800) ∧
    (∀ p q P Q : Nat, p ≤ P → q ≤ Q → yantraVal p q * yantraVal (P - p) (Q - q) = yantraVal P Q) ∧
    (144000 = 2 ^ 7 * 3 ^ 2 * 5 ^ 3) ∧
    (60 ^ 1 = 60 ∧ 60 ^ 2 = 3600 ∧ 60 ^ 3 = 216000 ∧ 60 ^ 4 = 12960000 ∧
     2 * 30 = 60 ∧ 2 * 1800 = 3600 ∧ 2 * 108000 = 216000 ∧ 2 * 6480000 = 12960000) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, yantra_reciprocity, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ### Part 2: Octave-Normalized Fifths & Distinctness (`0` `Classical.choice`) -/

/-- Exact octave shift `octExp3 n` such that `2 ^ (octExp3 n) ≤ 3 ^ n < 2 ^ (octExp3 n + 1)`. -/
def octExp3 : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let k := octExp3 n
    if 3 ^ (n + 1) < 2 ^ (k + 2) then k + 1 else k + 2

private theorem octExp3_bounds (n : Nat) :
    2 ^ octExp3 n ≤ 3 ^ n ∧ 3 ^ n < 2 ^ (octExp3 n + 1) := by
  induction n with
  | zero => exact ⟨Nat.le_refl 1, Nat.lt_succ_self 1⟩
  | succ n ih =>
    rcases ih with ⟨hLo, hHi⟩
    dsimp [octExp3]
    have hLow3 : 2 ^ (octExp3 n + 1) ≤ 3 ^ (n + 1) := by
      have hL2 : 2 ^ (octExp3 n) * 2 ≤ 3 ^ n * 3 :=
        Nat.le_trans (Nat.mul_le_mul_right 2 hLo) (Nat.mul_le_mul_left (3 ^ n) (by decide))
      rw [Nat.pow_succ, Nat.pow_succ]
      exact hL2
    have hHigh3 : 3 ^ (n + 1) < 2 ^ (octExp3 n + 3) := by
      have hMul : 3 ^ n * 3 < 2 ^ (octExp3 n + 1) * 4 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hHi (by decide))
          (Nat.mul_le_mul_left (2 ^ (octExp3 n + 1)) (by decide))
      have hPow4 : 2 ^ (octExp3 n + 1) * 4 = 2 ^ (octExp3 n + 3) := by
        rw [Nat.pow_succ _ (octExp3 n + 2), Nat.pow_succ _ (octExp3 n + 1), Nat.mul_assoc]
      rw [Nat.pow_succ, ← hPow4]
      exact hMul
    split
    · exact ⟨hLow3, ‹_›⟩
    · have hGe : 2 ^ (octExp3 n + 2) ≤ 3 ^ (n + 1) := Nat.le_of_not_lt ‹_›
      exact ⟨hGe, hHigh3⟩

private theorem pow3_mod2_one (a : Nat) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => rfl
  | succ a' ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem pow2_mod2_zero {b : Nat} (hb : 1 ≤ b) : 2 ^ b % 2 = 0 := by
  cases b with
  | zero => exact absurd hb (Nat.not_succ_le_zero 0)
  | succ b' => rw [Nat.pow_succ]; exact Nat.mul_mod_left (2 ^ b') 2

private theorem pow3_ne_pow2 {k b : Nat} (hk : 1 ≤ k) : 3 ^ k ≠ 2 ^ b := by
  intro hEq
  cases b with
  | zero =>
    have h3 : 3 ≤ 3 ^ k := by
      cases k with
      | zero => exact absurd hk (Nat.not_succ_le_zero 0)
      | succ k' =>
        rw [Nat.pow_succ]
        have hP : 1 ≤ 3 ^ k' := Nat.pow_pos (by decide)
        calc 3 = 1 * 3 := (Nat.one_mul 3).symm
          _ ≤ 3 ^ k' * 3 := Nat.mul_le_mul_right 3 hP
    rw [hEq, Nat.pow_zero] at h3
    exact Nat.not_le_of_gt (by decide) h3
  | succ b' =>
    have hL := pow3_mod2_one k
    have hR := pow2_mod2_zero (b := b' + 1) (Nat.succ_le_succ (Nat.zero_le b'))
    rw [hEq, hR] at hL
    exact Nat.noConfusion hL

private theorem fifth_cross_ne {m n a b : Nat} (hmn : m < n) :
    3 ^ m * 2 ^ a ≠ 3 ^ n * 2 ^ b := by
  intro hEq
  have hk : 1 ≤ n - m := Nat.sub_pos_of_lt hmn
  have hn : m + (n - m) = n := Nat.add_sub_of_le (Nat.le_of_lt hmn)
  rw [← hn, Nat.pow_add, Nat.mul_assoc] at hEq
  have h3Pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have hRed : 2 ^ a = 3 ^ (n - m) * 2 ^ b := Nat.eq_of_mul_eq_mul_left h3Pos hEq
  cases Nat.le_total a b with
  | inl hab =>
    have hba : a + (b - a) = b := Nat.add_sub_of_le hab
    rw [← hba, Nat.pow_add, Nat.mul_left_comm] at hRed
    have h2Pos : 0 < 2 ^ a := Nat.pow_pos (by decide)
    have hOne : 1 = 3 ^ (n - m) * 2 ^ (b - a) := by
      apply Nat.eq_of_mul_eq_mul_left h2Pos
      calc 2 ^ a * 1 = 2 ^ a := Nat.mul_one _
        _ = 2 ^ a * (3 ^ (n - m) * 2 ^ (b - a)) := hRed
    have hGe3 : 3 ≤ 3 ^ (n - m) * 2 ^ (b - a) := by
      have h1 : 3 ≤ 3 ^ (n - m) := by
        cases hsub : n - m with
        | zero => rw [hsub] at hk; exact absurd hk (Nat.not_succ_le_zero 0)
        | succ d =>
          rw [Nat.pow_succ]
          have hP : 1 ≤ 3 ^ d := Nat.pow_pos (by decide)
          calc 3 = 1 * 3 := (Nat.one_mul 3).symm
            _ ≤ 3 ^ d * 3 := Nat.mul_le_mul_right 3 hP
      have h2 : 1 ≤ 2 ^ (b - a) := Nat.pow_pos (by decide)
      calc 3 = 3 * 1 := (Nat.mul_one 3).symm
        _ ≤ 3 ^ (n - m) * 2 ^ (b - a) := Nat.mul_le_mul h1 h2
    rw [← hOne] at hGe3
    exact Nat.not_le_of_gt (by decide) hGe3
  | inr hba =>
    have hab : b + (a - b) = a := Nat.add_sub_of_le hba
    rw [← hab, Nat.pow_add, Nat.mul_comm (2 ^ b) (2 ^ (a - b))] at hRed
    have h2Pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
    have hPowEq : 2 ^ (a - b) = 3 ^ (n - m) := by
      apply Nat.eq_of_mul_eq_mul_right h2Pos
      exact hRed
    exact pow3_ne_pow2 hk hPowEq.symm

/-- Theorem X+2 (Zero `Classical.choice` — Octave Normalization & Universal Fifth Distinctness):
    1. Every power of `3` lies strictly inside `[2^k, 2^(k+1))` under `k = octExp3 n`;
    2. For ALL `m ≠ n`, ANY octave-normalized fractions `3^m / 2^a` and `3^n / 2^b` are distinct. -/
theorem xplus_octave_reduced_fifth_powers_distinct :
    (∀ n : Nat, 2 ^ octExp3 n ≤ 3 ^ n ∧ 3 ^ n < 2 ^ (octExp3 n + 1)) ∧
    (∀ m n a b : Nat, m ≠ n → 3 ^ m * 2 ^ a ≠ 3 ^ n * 2 ^ b) := by
  refine ⟨octExp3_bounds, ?_⟩
  intro m n a b hNe
  cases Nat.lt_or_gt_of_ne hNe with
  | inl hlt => exact fifth_cross_ne hlt
  | inr hgt => exact fun hEq => fifth_cross_ne hgt hEq.symm

/-! ### Part 3: Self-Contained Choice-Free Pigeonhole & Arbitrary Small Harmonic Gaps -/

private def findMatch {m n : Nat} (f : Fin m → Fin n) (target : Fin n) :
    (k : Nat) → k ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
    let idx : Fin m := ⟨k, hk⟩
    if f idx = target then some idx
    else findMatch f target k (Nat.le_of_lt hk)

private theorem findMatch_spec {m n : Nat} (f : Fin m → Fin n) (target : Fin n) :
    ∀ (k : Nat) (hk : k ≤ m),
      (∃ i : Fin m, findMatch f target k hk = some i ∧ i.val < k ∧ f i = target) ∨
      (findMatch f target k hk = none ∧ ∀ i : Fin m, i.val < k → f i ≠ target)
  | 0, _ => Or.inr ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    dsimp [findMatch]
    by_cases hhit : f ⟨k, hk⟩ = target
    · left
      refine ⟨⟨k, hk⟩, ?_, Nat.lt_succ_self k, hhit⟩
      simp only [hhit, ↓reduceIte]
    · simp only [hhit, ↓reduceIte]
      rcases findMatch_spec f target k (Nat.le_of_lt hk) with
        ⟨i, hs, hlt, hv⟩ | ⟨hn, hall⟩
      · exact Or.inl ⟨i, hs, Nat.lt_trans hlt (Nat.lt_succ_self k), hv⟩
      · right
        refine ⟨hn, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hall i hlt
        · have heqFin : i = ⟨k, hk⟩ := Fin.ext heq
          rw [heqFin]
          exact hhit

private def punchOut {m : Nat} (v x : Fin (m + 1)) (hneq : x ≠ v) : Fin m :=
  if _ : x.val < v.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by have hne : x.val ≠ v.val := fun h => hneq (Fin.ext h); omega⟩

private theorem punchOut_val {m : Nat} (v x : Fin (m + 1)) (hx : x ≠ v) :
    (punchOut v x hx).val = if x.val < v.val then x.val else x.val - 1 := by
  dsimp [punchOut]; split <;> rfl

private theorem punchOut_inj {m : Nat} (v x y : Fin (m + 1)) (hx : x ≠ v) (hy : y ≠ v) :
    punchOut v x hx = punchOut v y hy → x = y := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [punchOut_val, punchOut_val] at hv
  apply Fin.ext
  have hxne : x.val ≠ v.val := fun h => hx (Fin.ext h)
  have hyne : y.val ≠ v.val := fun h => hy (Fin.ext h)
  split at hv <;> split at hv <;> omega

private theorem fin_pigeonhole :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
      ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, by decide⟩)
  | m + 1, f => by
    let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    rcases findMatch_spec f (f last) (m + 1) (Nat.le_of_lt (Nat.lt_succ_self (m + 1))) with
      ⟨i, _, hilt, hval⟩ | ⟨_, hnone⟩
    · exact ⟨i, last, hilt, hval⟩
    · have hneq : ∀ k : Fin (m + 1), f ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩ ≠ f last :=
        fun k => hnone ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩ k.isLt
      let g : Fin (m + 1) → Fin m := fun k =>
        punchOut (f last) (f ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩) (hneq k)
      rcases fin_pigeonhole m g with ⟨a, b, hab, hgab⟩
      exact ⟨⟨a.val, Nat.lt_trans a.isLt (Nat.lt_succ_self _)⟩,
             ⟨b.val, Nat.lt_trans b.isLt (Nat.lt_succ_self _)⟩,
             hab, punchOut_inj (f last) _ _ (hneq a) (hneq b) hgab⟩

/-- Integer `1/M` sub-interval bin (`0 ≤ octBin M n < M`) inside octave `[1, 2)` for fifth power `n`. -/
def octBin (M n : Nat) : Nat :=
  ((3 ^ n - 2 ^ octExp3 n) * M) / (2 ^ octExp3 n)

private theorem div_lt_clean {a b M : Nat} (h : a < M * b) : a / b < M := by
  cases Nat.lt_or_ge (a / b) M with
  | inl hlt => exact hlt
  | inr hge =>
    have h1 : M * b ≤ (a / b) * b := Nat.mul_le_mul_right b hge
    have h2 : (a / b) * b ≤ a := by
      have hEq : b * (a / b) + a % b = a := Nat.div_add_mod a b
      rw [Nat.mul_comm] at hEq
      exact Nat.le_trans (Nat.le_add_right _ (a % b)) (Nat.le_of_eq hEq)
    exact False.elim (Nat.not_le_of_gt h (Nat.le_trans h1 h2))

private theorem octBin_lt {M : Nat} (hM : 1 ≤ M) (n : Nat) : octBin M n < M := by
  unfold octBin
  have hLo := (octExp3_bounds n).1
  have hHi := (octExp3_bounds n).2
  have hDiff : 3 ^ n - 2 ^ octExp3 n < 2 ^ octExp3 n := by
    have hPow2 : 2 ^ (octExp3 n + 1) = 2 ^ octExp3 n * 2 := Nat.pow_succ _ _
    have hLt2 : 3 ^ n < 2 ^ octExp3 n + 2 ^ octExp3 n := by
      have hMul2 : 2 ^ octExp3 n * 2 = 2 ^ octExp3 n + 2 ^ octExp3 n := Nat.mul_two _
      rw [hPow2, hMul2] at hHi
      exact hHi
    exact Nat.sub_lt_left_of_lt_add hLo hLt2
  have hNumLt : (3 ^ n - 2 ^ octExp3 n) * M < M * (2 ^ octExp3 n) := by
    rw [Nat.mul_comm M (2 ^ octExp3 n)]
    exact Nat.mul_lt_mul_of_pos_right hDiff (Nat.lt_of_lt_of_le (by decide) hM)
  exact div_lt_clean hNumLt

/-- Theorem X+3 (`0` `Classical.choice` — Universal Arbitrary-Small Harmonic Gap Crowding):
    For EVERY finite partition granularity `M ≥ 1`, there exist `m < n ≤ M` whose
    octave-reduced pure fifth ratios are strictly distinct (`3^m * 2^(octExp3 n) ≠ 3^n * 2^(octExp3 m)`)
    AND fall into the identical `1/M`-width sub-interval (`octBin M m = octBin M n`). -/
theorem xplus_universal_arbitrary_small_harmonic_gaps :
    ∀ M : Nat, 1 ≤ M →
      ∃ m n : Nat, m < n ∧ n ≤ M ∧
        (3 ^ m * 2 ^ octExp3 n ≠ 3 ^ n * 2 ^ octExp3 m) ∧
        octBin M m = octBin M n := by
  intro M hM
  let f : Fin (M + 1) → Fin M := fun k => ⟨octBin M k.val, octBin_lt hM k.val⟩
  rcases fin_pigeonhole M f with ⟨i, j, hij, hEq⟩
  refine ⟨i.val, j.val, hij, Nat.le_of_lt_succ j.isLt, ?_, congrArg Fin.val hEq⟩
  exact fifth_cross_ne hij

end GRF.AncientHarmonicMatrices
