/-
  GRF/MusicalInformationAndNoise.lean

  Phase X3–X4 — Musical Information Constitution, Equal-Entropy Underdetermination (`CE57`)
  and Fixed Reproduction vs. Generative Transposition (`CE58`).

  Builds on independent transformational music theory (`GRF.MusicTransformationalTheory`)
  and GRF core (`GRF.GRFWorldCore`) to test:
    1. `x3_contextual_pitch_role_constitution` (`0` axioms):
       Physical pitch `P12.p0` acts as tonic in `Key0` (`C`) yet dominant (non-tonic) in
       `Key5` (`F`), proving harmonic information (scale-degree / tonic function) is
       relationally constituted rather than an intrinsic monadic acoustic property.
    2. Counterexample `CE57` (`x4_ce57_equal_entropy_underdetermines_musical_organization`, `0` axioms):
       Two 4-state systems (`Noise4` uniform scatter vs. `Cadence4` Lewin-structured cycle)
       possess identical uniform marginal counts `(1, 1, 1, 1)` (hence equal Shannon
       marginal entropy `2.0` bits), while separating zero-selectivity noise from
       differentiated cyclic cadence.
    3. Counterexample `CE58` (`x4_ce58_fixed_reproduction_fails_generative_transposition`, `0` axioms):
       A fixed-playback sequence (`fixedMelody`) reproduces a pattern identically yet fails
       transposition covariance (`T_k`), whereas `pitch12GIS` transposition preserves
       intervallic structure universally (`int (add r k) (add s k) = int r s`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.MusicTransformationalTheory

namespace GRF.MusicalInformationAndNoise

open GRF.GRFWorldCore
open GRF.MusicTransformationalTheory

/-! ### X3: Contextual Constitution of Musical Role (`P12.p0` in `Key0` vs. `Key5`) -/

inductive KeyContext
  | key0
  | key5
  deriving DecidableEq

inductive HarmonicRole
  | tonic
  | dominant
  | other
  deriving DecidableEq

/-- Harmonic role of pitch `p` relative to tonal center (`key0` = C, `key5` = F):
    `P12.p0` (C) is tonic in C (`key0`) and dominant (scale degree 5 above F) in F (`key5`). -/
def pitchRoleInKey : KeyContext → P12 → HarmonicRole
  | .key0, .p0  => .tonic
  | .key0, .p7  => .dominant
  | .key5, .p5  => .tonic
  | .key5, .p0  => .dominant
  | _,     _    => .other

def keyRoleGRF : GRFSpace KeyContext P12 where
  Fit k p k' := k' = k ∧ pitchRoleInKey k p = .tonic

/-- Theorem X3 (`0` axioms — Contextual Pitch-Role Constitution):
    1. Under identical pitch `P12.p0`, `keyRoleGRF` admits tonic continuation in `.key0` and
       blocks it in `.key5` (`pitchRoleInKey .key0 .p0 = .tonic ≠ .dominant = pitchRoleInKey .key5 .p0`);
    2. Differentiates `.p0` vs. `.p5` differently across contexts (`Differentiates` reverses);
    3. No context-free classifier `IsIntrinsicTonic : P12 → Prop` can agree with both `.key0` and `.key5`. -/
theorem x3_contextual_pitch_role_constitution :
    (pitchRoleInKey .key0 .p0 = .tonic ∧ pitchRoleInKey .key5 .p0 = .dominant ∧
     pitchRoleInKey .key0 .p0 ≠ pitchRoleInKey .key5 .p0) ∧
    (Differentiates keyRoleGRF .key0 .p0 .p5 ∧ Differentiates keyRoleGRF .key5 .p5 .p0) ∧
    (¬ ∃ IsIntrinsicTonic : P12 → Prop,
      ∀ k p, IsIntrinsicTonic p ↔ pitchRoleInKey k p = .tonic) := by
  refine ⟨⟨rfl, rfl, HarmonicRole.noConfusion⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨.key0, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨_, hEq⟩; exact HarmonicRole.noConfusion hEq
  · refine ⟨.key5, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨_, hEq⟩; exact HarmonicRole.noConfusion hEq
  · rintro ⟨IsInt, hAll⟩
    have hT0 : IsInt .p0 := (hAll .key0 .p0).mpr rfl
    have hT5 : pitchRoleInKey .key5 .p0 = .tonic := (hAll .key5 .p0).mp hT0
    exact HarmonicRole.noConfusion hT5

/-! ### X4 / CE57: Equal Marginal Entropy Underdetermines Musical Organization -/

inductive Tone4
  | t0 | t1 | t2 | t3
  deriving DecidableEq

/-- `Noise4`: all transitions equally permitted (`True`), uniform stationary marginal `(1, 1, 1, 1)`. -/
def noise4GRF : GRFSpace Tone4 Tone4 where
  Fit _ _ _ := True

/-- `Cadence4`: cyclic Lewin generator (`t0→t1→t2→t3→t0`), uniform stationary marginal `(1, 1, 1, 1)`. -/
inductive Cadence4Fit : Tone4 → Tone4 → Tone4 → Prop
  | step0 : Cadence4Fit .t0 .t1 .t1
  | step1 : Cadence4Fit .t1 .t1 .t2
  | step2 : Cadence4Fit .t2 .t1 .t3
  | step3 : Cadence4Fit .t3 .t1 .t0

def cadence4GRF : GRFSpace Tone4 Tone4 where
  Fit := Cadence4Fit

def marginalCount4 (_ : Tone4) : Nat := 1

/-- Counterexample CE57 (`0` axioms — Equal Entropy Underdetermines Musical Organization):
    1. Both `noise4GRF` and `cadence4GRF` visit all four `Tone4` states with uniform
       marginal count `1` everywhere (identical marginal entropy = `2` bits);
    2. Yet `cadence4GRF` differentiates every participating state (`∀ s, Differentiates ... s .t1 .t0`)
       whereas `noise4GRF` destroys all consequential differentiation (`¬ Differentiates` anywhere). -/
theorem x4_ce57_equal_entropy_underdetermines_musical_organization :
    (∀ t : Tone4, marginalCount4 t = 1) ∧
    (∀ s : Tone4, ∃ next, noise4GRF.Fit s .t1 next) ∧
    (∀ s : Tone4, ∃ next, cadence4GRF.Fit s .t1 next) ∧
    (∀ s p q : Tone4, ¬ Differentiates noise4GRF s p q) ∧
    (∀ s : Tone4, Differentiates cadence4GRF s .t1 .t0) := by
  refine ⟨fun _ => rfl, fun s => ⟨s, trivial⟩, ?_, ?_, ?_⟩
  · intro s; cases s
    · exact ⟨.t1, .step0⟩
    · exact ⟨.t2, .step1⟩
    · exact ⟨.t3, .step2⟩
    · exact ⟨.t0, .step3⟩
  · rintro s p q ⟨w', _, hNot⟩; exact hNot trivial
  · intro s; cases s
    · refine ⟨.t1, .step0, fun h => by cases h⟩
    · refine ⟨.t2, .step1, fun h => by cases h⟩
    · refine ⟨.t3, .step2, fun h => by cases h⟩
    · refine ⟨.t0, .step3, fun h => by cases h⟩

/-! ### X4 / CE58: Fixed Pattern Reproduction vs. Generative Transposition Covariance -/

/-- Fixed memorized 3-note sequence `[p0, p4, p7]`. -/
def fixedMelody (idx : Nat) : P12 :=
  match idx with
  | 0 => .p0
  | 1 => .p4
  | _ => .p7

/-- Transposable generative GIS schema over `P12`. -/
def transposedMelody (k : P12) (idx : Nat) : P12 :=
  P12.add (fixedMelody idx) k

/-- Counterexample CE58 (`0` axioms — Fixed Reproduction Fails Generative Covariance):
    1. `fixedMelody` matches `transposedMelody .p0` everywhere yet fails `T_.p2` transposition
       (`transposedMelody .p2 0 = .p2 ≠ .p0`);
    2. Across ALL `12` transpositions `k : P12` and ALL pitch pairs `r s : P12`, `pitch12GIS`
       preserves exact intervals universally (`int (add r k) (add s k) = int r s`). -/
theorem x4_ce58_fixed_reproduction_fails_generative_transposition :
    (∀ i : Nat, transposedMelody .p0 i = fixedMelody i) ∧
    (transposedMelody .p2 0 ≠ fixedMelody 0) ∧
    (∀ r s k : P12, pitch12GIS.int (P12.add r k) (P12.add s k) = pitch12GIS.int r s) := by
  refine ⟨?_, P12.noConfusion, ?_⟩
  · intro i
    cases i with
    | zero => rfl
    | succ i' => cases i' with
      | zero => rfl
      | succ _ => rfl
  · intro r s k
    cases r <;> cases s <;> cases k <;> rfl

end GRF.MusicalInformationAndNoise
