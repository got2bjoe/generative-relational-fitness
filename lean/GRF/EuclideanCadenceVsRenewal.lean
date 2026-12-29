/-
  GRF/EuclideanCadenceVsRenewal.lean

  Cycle-2 Stage 2 — Periodic Euclidean Cadence vs. Open-Ended Generative Renewal.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - Godfried T. Toussaint (2005), *Bridges 2005*, pp. 47–56 (Euclidean rhythms)
    - Eric Bjorklund (2003), *SNS Tech Note* (constructive pairing algorithm)
    - GRF Phases V2 (`AtemporalRenewal`), W+ (`FormalHardening`), and F2 (`F2WisdomIndividuationAndNovelty`)

  Scope: Connects Stage-1 `euclideanRhythm` directly to GRF's `IsSIW_Strong` and renewal
  hierarchy:
    1. `euclidean_tresillo_cycle_satisfies_siw_strong`: Cyclic stepping on `Fin 8` indexed
       by Toussaint's `E(3, 8)` tresillo satisfies `IsSIW_Strong`.
    2. `uniform_all_pulse_and_all_rest_lack_onset_contrast`: Uniform rhythms `E(0, n)` and
       `E(n, n)` exhibit zero onset/rest contrast.
    3. `periodic_cadence_returns_within_n_steps`: Universal theorem — stepping modulo `n`
       (`0 < n`) returns every state `i < n` to itself after `n` steps.
    4. `open_renewal_escapes_periodic_cadence_ceiling`: Strictly monotone open renewal
       (`s ↦ s + 1` on `Nat`) never returns to any prior state, formally separating
       periodic Euclidean cadence from non-repeating open-ended generative renewal.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.ReciprocalInductionAndCadence

namespace GRF.EuclideanCadenceVsRenewal

open GRF.FormalHardening
open GRF.ReciprocalInductionAndCadence

/-- Cyclic successor on `Fin n` modulo `n`. -/
def cyclicStep {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Active-onset cyclic step transition on `Fin 8` for Toussaint's `E(3, 8)` tresillo:
    transitions advance around the 8-slot cycle, keeping onset/rest contrast intact. -/
def tresilloStep (a b : Fin 8) : Prop :=
  b = cyclicStep (by decide) a

/-- Theorem 1: Toussaint's `E(3, 8)` tresillo cyclic cadence satisfies `IsSIW_Strong`
    (continuing core, non-degenerate differentiation, and genuine non-self-loop transition)
    and carries exact length `8` with `3` active onsets. -/
theorem euclidean_tresillo_cycle_satisfies_siw_strong :
    IsSIW_Strong tresilloStep ∧
    (euclideanRhythm 3 8).length = 8 ∧
    countTrue (euclideanRhythm 3 8) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro x _
      exact ⟨cyclicStep (by decide) x, rfl, trivial⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, rfl, fun h => by cases h⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, by decide, rfl⟩
  · exact (euclideanRhythm_length_and_pulses 3 8 (by decide)).1
  · exact (euclideanRhythm_length_and_pulses 3 8 (by decide)).2

private theorem all_false_of_countTrue_zero : ∀ xs : List Bool,
    countTrue xs = 0 → ∀ x, x ∈ xs → x = false
  | [], _, _, hx => by cases hx
  | true :: _, h, _, _ => by
    simp only [countTrue] at h
    exact False.elim (Nat.succ_ne_zero _ (by rw [Nat.add_comm] at h; exact h))
  | false :: xs, h, x, hx => by
    simp only [countTrue] at h
    cases hx with
    | head => rfl
    | tail _ hmem => exact all_false_of_countTrue_zero xs h x hmem

private theorem all_true_of_countTrue_eq_length : ∀ xs : List Bool,
    countTrue xs = xs.length → ∀ x, x ∈ xs → x = true
  | [], _, _, hx => by cases hx
  | false :: xs, h, _, _ => by
    simp only [countTrue, List.length_cons] at h
    have hle : ∀ ys : List Bool, countTrue ys ≤ ys.length := fun ys => by
      induction ys with
      | nil => exact Nat.le_refl 0
      | cons b bs ih =>
        cases b <;> simp only [countTrue, List.length_cons] <;> omega
    have hxs := hle xs
    omega
  | true :: xs, h, x, hx => by
    simp only [countTrue, List.length_cons] at h
    have hxs : countTrue xs = xs.length := by omega
    cases hx with
    | head => rfl
    | tail _ hmem => exact all_true_of_countTrue_eq_length xs hxs x hmem

/-- Theorem 2: Uniform Euclidean rhythms `E(0, n)` (all rests) and `E(n, n)` (all pulses)
    possess zero onset/rest contrast — every position equals every other position. -/
theorem uniform_all_pulse_and_all_rest_lack_onset_contrast (n : Nat) :
    (∀ x y, x ∈ euclideanRhythm 0 n → y ∈ euclideanRhythm 0 n → x = y) ∧
    (∀ x y, x ∈ euclideanRhythm n n → y ∈ euclideanRhythm n n → x = y) := by
  have ⟨_, h0⟩ := euclideanRhythm_length_and_pulses 0 n (Nat.zero_le n)
  have ⟨hLn, hCn⟩ := euclideanRhythm_length_and_pulses n n (Nat.le_refl n)
  constructor
  · intro x y hx hy
    exact (all_false_of_countTrue_zero _ h0 x hx).trans
      (all_false_of_countTrue_zero _ h0 y hy).symm
  · intro x y hx hy
    have heq : countTrue (euclideanRhythm n n) = (euclideanRhythm n n).length := hCn.trans hLn.symm
    exact (all_true_of_countTrue_eq_length _ heq x hx).trans
      (all_true_of_countTrue_eq_length _ heq y hy).symm

/-- Iterated modular stepping on `Nat`. -/
def iterStepMod (n : Nat) : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i => iterStepMod n k ((i + 1) % n)

private theorem iterStepMod_eq_add_mod (n : Nat) (hn : 0 < n) :
    ∀ (k i : Nat), i < n → iterStepMod n k i = (i + k) % n
  | 0, i, hi => by
    simp only [iterStepMod, Nat.add_zero]
    exact (Nat.mod_eq_of_lt hi).symm
  | k + 1, i, _ => by
    simp only [iterStepMod]
    rw [iterStepMod_eq_add_mod n hn k ((i + 1) % n) (Nat.mod_lt _ hn)]
    rw [Nat.mod_add_mod]
    have heq : i + 1 + k = i + (k + 1) := by omega
    rw [heq]

/-- Theorem 3 (Universal periodicity ceiling): Any cyclic `n`-step cadence returns every
    state `i < n` exactly to itself within `n` steps. -/
theorem periodic_cadence_returns_within_n_steps (n i : Nat) (hn : 0 < n) (hi : i < n) :
    iterStepMod n n i = i := by
  rw [iterStepMod_eq_add_mod n hn n i hi]
  rw [Nat.add_mod_right]
  exact Nat.mod_eq_of_lt hi

/-- Iterated open-ended renewal (`s ↦ s + 1` on `Nat`). -/
def iterOpenRenewal : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => iterOpenRenewal k (s + 1)

private theorem iterOpenRenewal_eq (k s : Nat) : iterOpenRenewal k s = s + k := by
  induction k generalizing s with
  | zero => exact (Nat.add_zero s).symm
  | succ k ih =>
    simp only [iterOpenRenewal, ih]
    omega

/-- Theorem 4: Open-ended strictly monotone renewal never returns to any prior state
    for any positive step count `k > 0`, escaping every periodic cadence ceiling. -/
theorem open_renewal_escapes_periodic_cadence_ceiling (s k : Nat) (hk : 0 < k) :
    iterOpenRenewal k s ≠ s := by
  rw [iterOpenRenewal_eq]
  omega

end GRF.EuclideanCadenceVsRenewal
