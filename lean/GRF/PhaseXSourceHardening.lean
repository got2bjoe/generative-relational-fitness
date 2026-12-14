/-
  GRF/PhaseXSourceHardening.lean

  Phase X++2 (Stage 2 — Source-Grounded Adversarial Hardening: CE73–CE74).

  Connects the newly extracted Phase X primary-corpus reconstructions (`ToposOfTriadsAndTimbreDuality.lean`:
  Noll `X-F9`, Sethares `X-F4`, McClain Plato `X-F2`) to GRF predicates (`Differentiates`, `IsSIW_Strong`)
  without modifying any prior Phase X/X+ theorem (`0` `Classical.choice`):
    1. Counterexample `CE73` (`xpp_ce73_consonance_not_intrinsic_to_interval_or_timbre_alone`):
       Proves no intrinsic interval-only classifier `clf : IntervalKind → Bool` can agree with
       `setharesStable` across both `harmonic` and `tritonic` timbres (`0` interval-absolutist models);
       builds a coupled `(TimbreKind, IntervalKind)` GRF transition space where fitting resolution is
       co-constituted by spectrum × interval compatibility and satisfies `IsSIW_Strong`.
    2. Counterexample `CE74` (`xpp_ce74_noll_noninvertible_monoid_vs_gis_group_selectivity`):
       Constructs a GRF space `nollMonoidGRF` induced by Noll's 8-element affine stabilizer monoid
       `A({0, 1, 4})` on `Fin 12` (using non-invertible endomorphisms `mkAff 1 3` and `mkAff 4 8`),
       proving it is NON-invertible (`∀ b, affComp (mkAff 1 3) b ≠ mkAff 0 1`), triad-selective
       (`triadC` holds on `{0, 1, 4}` and fails on `9 = Eb`, unlike `12/12` `gisToGRF` saturation in `CE60`),
       and achieves full hardened `IsSIW_Strong` alongside `GenVoice` (`CE41`) non-commutativity.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.FormalHardening
import GRF.MusicalCompoundingAndIsomorphism
import GRF.RootModulationAlgebra
import GRF.ToposOfTriadsAndTimbreDuality

namespace GRF.PhaseXSourceHardening

open GRF.GRFWorldCore
open GRF.FormalHardening
open GRF.MusicalCompoundingAndIsomorphism
open GRF.RootModulationAlgebra
open GRF.ToposOfTriadsAndTimbreDuality

/-! ### CE73: Sethares Consonance Co-Constitution Refutes Interval-Only Intrinsicism -/

/-- Coupled `(TimbreKind × IntervalKind)` modulating transition:
    target state must be `setharesStable`, and resonant states modulate across complementary spectra. -/
def timbreResolveStep (s1 s2 : TimbreKind × IntervalKind) : Prop :=
  setharesStable s2.1 s2.2 ∧ s1.1 ≠ s2.1

/-- GRF ternary realization where participation index selects harmonic vs tritonic resolution rule. -/
def timbreGRF : GRFSpace (TimbreKind × IntervalKind) Bool where
  Fit s1 b s2 := s1.1 = s2.1 ∧
    ((b = true ∧ partialRoughness s2.1 s2.2 ≤ 2) ∨
     (b = false ∧ partialRoughness s2.1 s2.2 > 2))

/-- Counterexample CE73 (`X-F4` Role Reversal Refutes Interval-Only AND Timbre-Only Intrinsic Consonance):
    1. No interval-only predicate `clf : IntervalKind → Bool` matches `(clf iv = true ↔ setharesStable tim iv)`
       simultaneously under `harmonic` and `tritonic` spectra;
    2. No timbre-only predicate `clfT : TimbreKind → Bool` matches `(clfT tim = true ↔ setharesStable tim iv)`
       simultaneously across `.fifth` and `.tritone`;
    3. In `timbreGRF`, participating mode `true` vs `false` induces `Differentiates timbreGRF s true false`
       for every context `s`, while `timbreResolveStep` satisfies `IsSIW_Strong` (co-constituted fitness). -/
theorem xpp_ce73_consonance_not_intrinsic_to_interval_or_timbre_alone :
    (¬ ∃ clf : IntervalKind → Bool,
      ∀ (tim : TimbreKind) (iv : IntervalKind),
        (clf iv = true ↔ setharesStable tim iv)) ∧
    (¬ ∃ clfT : TimbreKind → Bool,
      ∀ (tim : TimbreKind) (iv : IntervalKind),
        (clfT tim = true ↔ setharesStable tim iv)) ∧
    (∀ s : TimbreKind × IntervalKind, Differentiates timbreGRF s true false) ∧
    IsSIW_Strong timbreResolveStep := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨clf, hclf⟩
    have hHarmFifth : clf .fifth = true :=
      (hclf .harmonic .fifth).mpr xpp_sethares_timbre_scale_role_reversal.1.2.1
    have hTritFifth : ¬ (clf .fifth = true) :=
      fun h => xpp_sethares_timbre_scale_role_reversal.2.2.2 ((hclf .tritonic .fifth).mp h)
    exact hTritFifth hHarmFifth
  · rintro ⟨clfT, hclfT⟩
    have hHarmFifth : clfT .harmonic = true :=
      (hclfT .harmonic .fifth).mpr xpp_sethares_timbre_scale_role_reversal.1.2.1
    have hHarmTrit : ¬ (clfT .harmonic = true) :=
      fun h => xpp_sethares_timbre_scale_role_reversal.1.2.2 ((hclfT .harmonic .tritone).mp h)
    exact hHarmTrit hHarmFifth
  · intro s
    rcases s with ⟨tim, _iv⟩
    cases tim with
    | harmonic =>
      refine ⟨(.harmonic, .fifth), ⟨rfl, Or.inl ⟨rfl, by decide⟩⟩, ?_⟩
      intro hbad
      rcases hbad with ⟨_, hb1 | hb2⟩
      · exact Bool.noConfusion hb1.1
      · exact absurd hb2.2 (by decide)
    | tritonic =>
      refine ⟨(.tritonic, .tritone), ⟨rfl, Or.inl ⟨rfl, by decide⟩⟩, ?_⟩
      intro hbad
      rcases hbad with ⟨_, hb1 | hb2⟩
      · exact Bool.noConfusion hb1.1
      · exact absurd hb2.2 (by decide)
  · refine ⟨fun s => setharesStable s.1 s.2, ?_, ?_, ?_⟩
    · intro s hs
      rcases s with ⟨tim, _iv⟩
      cases tim with
      | harmonic =>
        exact ⟨(.tritonic, .tritone), ⟨by decide, TimbreKind.noConfusion⟩, by decide⟩
      | tritonic =>
        exact ⟨(.harmonic, .fifth), ⟨by decide, TimbreKind.noConfusion⟩, by decide⟩
    · refine ⟨(.harmonic, .fifth), (.tritonic, .tritone), (.tritonic, .tritone),
        by decide, by decide, ⟨by decide, TimbreKind.noConfusion⟩, ?_⟩
      intro hbad
      exact hbad.2 rfl
    · refine ⟨(.harmonic, .fifth), (.tritonic, .tritone), by decide, by decide, ?_,
        ⟨by decide, TimbreKind.noConfusion⟩⟩
      intro hEq
      exact TimbreKind.noConfusion (congrArg Prod.fst hEq)

/-! ### CE74: Noll Non-Invertible Triadic Monoid vs. Invertible `GIS` Group Saturation -/

/-- Dynamic step relation induced by Noll's non-invertible triadic overtone generator `mkAff 1 3`
    on `Fin 12` restricted to C-major triad tones `{0, 1, 4}` (in circle-of-fifths indexing). -/
def nollMonoidStep (z1 z2 : Fin 12) : Prop :=
  triadC z1 = true ∧ triadC z2 = true ∧ z2 = affApply (mkAff 1 3) z1

/-- Labelled GRF realization of Noll's triadic monoid actions `{mkAff 1 3, mkAff 4 8}` on `{0, 1, 4}`. -/
def nollMonoidGRF : GRFSpace (Fin 12) Bool where
  Fit z1 b z2 := triadC z1 = true ∧ triadC z2 = true ∧
    ((b = true ∧ z2 = affApply (mkAff 1 3) z1) ∨
     (b = false ∧ z2 = affApply (mkAff 4 8) z1))

/-- Counterexample CE74 (`X-F9` Non-Invertible Affine Stabilizer Monoid Avoids `GIS` Triviality):
    1. Unlike invertible `gisToGRF` (`12/12` universal saturation in `CE60`), Noll's non-invertible
       monoid action `nollMonoidStep` restricts viability cleanly (`triadC` holds for `0, 1, 4` and fails
       for `9 = Eb`, with `∀ b, affComp (mkAff 1 3) b ≠ mkAff 0 1`);
    2. `nollMonoidStep` achieves full hardened `IsSIW_Strong`;
    3. Complements `GenVoice` non-commutativity (`CE41`: `ModVoiceProp` on `seedToggleProp`) cleanly
       with Noll's non-commutative affine monoid. -/
theorem xpp_ce74_noll_noninvertible_monoid_vs_gis_group_selectivity :
    ((∀ b : Aff12, affComp (mkAff 1 3) b ≠ mkAff 0 1) ∧
      affComp (mkAff 1 3) (mkAff 4 8) ≠ affComp (mkAff 4 8) (mkAff 1 3) ∧
      Differentiates nollMonoidGRF ⟨0, by decide⟩ true false ∧
      ¬ (∀ z : Fin 12, triadC z = true)) ∧
    IsSIW_Strong nollMonoidStep ∧
    (∀ x y : Bool, ¬ ModVoiceProp .causative (ModVoiceProp .reflexive seedToggleProp) x y) ∧
    (∀ x : Bool, ModVoiceProp .reflexive (ModVoiceProp .causative seedToggleProp) x x) := by
  refine ⟨⟨xpp_noll_triadic_stabilizer_monoid_and_discordance.2.2.1.2.1,
    xpp_noll_triadic_stabilizer_monoid_and_discordance.2.2.1.1, ?_, ?_⟩, ?_,
    t8_ce41_voice_modulation_non_factorizable_and_non_commutative.2.2.1,
    t8_ce41_voice_modulation_non_factorizable_and_non_commutative.2.2.2.1⟩
  · refine ⟨⟨1, by decide⟩, ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    intro hbad
    rcases hbad with ⟨_, _, hb1 | hb2⟩
    · exact Bool.noConfusion hb1.1
    · exact absurd hb2.2 (by decide)
  · intro hall
    exact Bool.noConfusion (hall ⟨9, by decide⟩)
  · refine ⟨fun z => triadC z = true, ?_, ?_, ?_⟩
    · intro z hz
      have hz2 : triadC (affApply (mkAff 1 3) z) = true := by
        rcases z with ⟨v, hv⟩
        match v with
        | 0 => change triadC (affApply (mkAff 1 3) ⟨0, by decide⟩) = true; rfl
        | 1 => change triadC (affApply (mkAff 1 3) ⟨1, by decide⟩) = true; rfl
        | 4 => change triadC (affApply (mkAff 1 3) ⟨4, by decide⟩) = true; rfl
        | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp [triadC] at hz
        | _ + 12 => exact absurd hv (by omega)
      exact ⟨affApply (mkAff 1 3) z, ⟨hz, hz2, rfl⟩, hz2⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩,
        rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
      intro hbad
      exact absurd hbad.2.2 (by decide)
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, ?_, ⟨rfl, rfl, rfl⟩⟩
      intro hEq
      exact absurd hEq (by decide)

end GRF.PhaseXSourceHardening
