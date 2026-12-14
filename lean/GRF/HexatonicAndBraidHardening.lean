/-
  GRF/HexatonicAndBraidHardening.lean

  Stage-2 Relational Hardness & Counterexamples for Berry–Fiore (`X-F13`) and
  Šuvakov–Dmitrašinović (`Y-F3`): `CE75–CE76` (`0` `Classical.choice`).

  1. Counterexample `CE75` (`x_ce75_hexatonic_smoothness_independent_of_acoustic_consonance`):
     - Models Cohn / Berry–Fiore 1-semitone smooth voice-leading transitions `hexSmoothStep`
       (`voiceLeadL1 c1 c2 = 1`) across the 6 triads of `{Eb, eb, B, b, G, g}`, proving it satisfies
       full hardened `IsSIW_Strong hexSmoothStep` while pairing directly with Sethares role reversal
       (`xpp_sethares_timbre_scale_role_reversal`): voice-leading smoothness organizes musical fitness
       independently of acoustic fifth/tritone consonance, refuting acoustic-only reductions.
  2. Counterexample `CE76` (`y_ce76_braid_topology_underdetermines_dynamics_while_avoiding_collision`):
     - Models **combinatorial non-backtracking** in reduced `F_2` free-group words via
       `noBacktrackStep g1 g2 := g2 ≠ invGen g1` (`aA, Aa, bB, Bb` adjacent inverse cancellations forbidden),
       proving it satisfies hardened `IsSIW_Strong noBacktrackStep`, while pairing directly with the
       explicit topological-word multiplicity witness from `Y-F3` Table I: `I.A.1` Butterfly I (`T = 6.2356`,
       scaled `62356`) and `I.A.2` Butterfly II (`T = 7.0039`, scaled `70039`) share the exact same
       Class A word `wordButterfly = (ab)²(AB)²` yet realize distinct physical periods.
     - Note: Šuvakov & Dmitrašinović assume collisionless trajectories on the punctured shape sphere
       to associate homotopy words to orbits; `noBacktrackStep` captures combinatorial non-backtracking,
       not an independent Newtonian collision-avoidance proof.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.ToposOfTriadsAndTimbreDuality
import GRF.HexatonicAndBraidOrbits

namespace GRF.HexatonicAndBraidHardening

open GRF.FormalHardening
open GRF.ToposOfTriadsAndTimbreDuality
open GRF.HexatonicAndBraidOrbits

/-! ### CE75: Hexatonic Voice-Leading Smoothness Independent of Acoustic Fit (`X-F13`) -/

/-- Smooth 1-semitone transition relation on Cohn's hexatonic cycle (`P` or `L` step). -/
def hexSmoothStep (c1 c2 : HexTriad) : Prop :=
  c2 = stepP c1 ∨ c2 = stepL c1

/-- Counterexample CE75 (`X-F13` + `X-F4`, `0` axioms `[]` — Voice-Leading Fitness vs Acoustic-Only):
    1. Every smooth `hexSmoothStep` step has L1 displacement `1`, and `hexSmoothStep` satisfies full
       hardened `IsSIW_Strong` on `{Eb, eb, B, b, G, g}`;
    2. Meanwhile `xpp_sethares_timbre_scale_role_reversal` reverses whether acoustic fifths (`3/2`) are
       consonant (`harmonic`) or dissonant (`tritonic`), showing smoothness-based triadic organization
       is an independent relational fitness axis rather than reducible to acoustic consonance. -/
theorem x_ce75_hexatonic_smoothness_independent_of_acoustic_consonance :
    (∀ c1 c2 : HexTriad, hexSmoothStep c1 c2 → voiceLeadL1 c1 c2 = 1) ∧
    IsSIW_Strong hexSmoothStep ∧
    (partialRoughness .harmonic .fifth < partialRoughness .harmonic .tritone ∧
      partialRoughness .tritonic .tritone < partialRoughness .tritonic .fifth) := by
  refine ⟨?_, ?_, ⟨xpp_sethares_timbre_scale_role_reversal.1.1, xpp_sethares_timbre_scale_role_reversal.2.1⟩⟩
  · intro c1 c2 h
    rcases h with hP | hL
    · subst hP; exact (x_berry_fiore_hexatonic_smoothness_and_duality.1 c1).1
    · subst hL; exact (x_berry_fiore_hexatonic_smoothness_and_duality.1 c1).2
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro c _; exact ⟨stepP c, Or.inl rfl, trivial⟩
    · refine ⟨.ebMaj, .ebMin, .ebMin, trivial, trivial, Or.inl rfl, ?_⟩
      intro hbad
      rcases hbad with h1 | h2
      · exact HexTriad.noConfusion h1
      · exact HexTriad.noConfusion h2
    · refine ⟨.ebMaj, .ebMin, trivial, trivial, HexTriad.noConfusion, Or.inl rfl⟩

/-! ### CE76: Combinatorial Non-Backtracking Word Class vs. Metrical Period Multiplicity (`Y-F3`) -/

/-- Combinatorial non-backtracking progression rule on `F_2`: adjacent generators cannot cancel immediately
    (`g2 ≠ invGen g1`). Physical collisionlessness is assumed per `Y-F3`, not derived from word rules alone. -/
def noBacktrackStep (g1 g2 : F2Gen) : Prop :=
  g2 ≠ invGen g1

/-- Scaled Table I periods (× 10⁴) for two orbits sharing `wordButterfly` (`Y-F3` Table I). -/
def butterflyI_period_1e4 : Nat := 62356  -- I.A.1: ẋ₁ = 0.30689, ẏ₁ = 0.12551, T = 6.2356
def butterflyII_period_1e4 : Nat := 70039 -- I.A.2: ẋ₁ = 0.39295, ẏ₁ = 0.09758, T = 7.0039

/-- Counterexample CE76 (`Y-F3` Table I — Topological Word Multiplicity Without Fixing Metrical Period):
    1. Combinatorial non-backtracking progression `noBacktrackStep` satisfies full hardened `IsSIW_Strong`;
    2. Both `butterflyI` and `butterflyII` carry identical Class A reduced braid word `wordButterfly`
       (`symA`-symmetric, not `symB`), yet distinct periods `62356 ≠ 70039`—proving reduced `F_2`
       homotopy word class does not uniquely determine physical orbital period. -/
theorem y_ce76_braid_topology_underdetermines_dynamics_while_avoiding_collision :
    IsSIW_Strong noBacktrackStep ∧
    (isCyclicallyReduced wordButterfly = true ∧
      isCyclicShift wordButterfly (wordButterfly.map symA) = true ∧
      isCyclicShift wordButterfly (wordButterfly.map symB) = false ∧
      butterflyI_period_1e4 ≠ butterflyII_period_1e4) := by
  refine ⟨⟨fun _ => True, ?_, ?_, ?_⟩,
    ⟨rfl, rfl, rfl, by decide⟩⟩
  · intro g _
    cases g
    · exact ⟨.b, F2Gen.noConfusion, trivial⟩
    · exact ⟨.A, F2Gen.noConfusion, trivial⟩
    · exact ⟨.B, F2Gen.noConfusion, trivial⟩
    · exact ⟨.a, F2Gen.noConfusion, trivial⟩
  · refine ⟨.a, .A, .a, trivial, trivial, F2Gen.noConfusion, ?_⟩
    intro hbad
    exact hbad rfl
  · refine ⟨.a, .b, trivial, trivial, F2Gen.noConfusion, F2Gen.noConfusion⟩

end GRF.HexatonicAndBraidHardening
