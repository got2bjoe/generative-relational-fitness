/-
  GRF/InvariantOntologySynthesis.lean

  Phase Z — Stage 2 (`Z8–Z11`, `CE81–CE82`): Integrative Synthesis Across Edge Dynamics
  (`Y-F8`), Contextual Magic (`Y-F11`), Closure Upgrades (`X-F8/X-F9`), & Modal Equivalence (`CE51`).

  Formalizes without `Classical.choice`:
    1. `CE81` (`z8_ce81_contextuality_magic_and_modal_info_asymmetry_boundary`):
       - Connects edge-native circulating flow on `K_3` (`boundB1 curlFlow = 0` yet edge-step
         `IsSIW_Strong edgeCurlStep`), Howard's contextual magic violation (`4 > 2`, negative
         Wigner entry), and Noll's selective hexatonic upgrade (`3 → 6 < 12`), while proving
         explicitly via `w4_ce51_complete_modal_info_recovers_fitness_while_restricted_obs_fails`
         that full modal-information bi-interpretability remains intact (refusing to overclaim
         an ontological dominance proof from a restricted projection loss).
    2. `CE82` (`z10_ce82_invariant_ontology_adversarial_synthesis_and_limits`):
       - Proves joint consistency of: (a) mutually constitutive yet explanatorily asymmetric
         Relation & Process (`InseparableAsymPair`, `CE77`), (b) strict `ConstPrior` of the
         primordial pair over derivative Form, (c) Stage-2 recursive indispensability (`CE80`),
         (d) Esfeld/Rovelli strength vs static block collapse (`CE78`), and (e) non-existence of
         an absolute foundational bottom (`w5_relative_fundamentality_without_absolutism`, `W5`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.RelativeFundamentality
import GRF.ExplanatoryAsymmetry
import GRF.FormalHardening
import GRF.SimplicialHodgeAndContextualityResource
import GRF.ThreeOntologiesAndAsymmetry
import GRF.DerivativeSubstanceAndPolarities

namespace GRF.InvariantOntologySynthesis

open GRF.GRFWorldCore
open GRF.RelativeFundamentality
open GRF.ExplanatoryAsymmetry
open GRF.FormalHardening
open GRF.SimplicialHodgeAndContextualityResource
open GRF.ThreeOntologiesAndAsymmetry
open GRF.DerivativeSubstanceAndPolarities

/-! ### 1. Edge-Native Hodge Cycle Step & Source-Bridge Synthesis (`CE81`) -/

/-- Edge-native transition along the 3 circulating edges `(e01 → e12 → e20 → e01)` of `K_3`,
    driven directly by solenoidal `curlFlow` with zero node divergence (`boundB1 curlFlow = 0`). -/
def edgeCurlStep (e1 e2 : Fin 3) : Prop :=
  e2.val = (e1.val + 1) % 3

/-- Hexatonic selective step on `Fin 12` restricted to Noll's Lawvere–Tierney upgrade `hexUpgrade triadC12`. -/
def hexUpgradeStep (z1 z2 : Fin 12) : Prop :=
  hexUpgrade triadC12 z1 = true ∧ hexUpgrade triadC12 z2 = true ∧
  z2 = ⟨(z1.val + 4) % 12, Nat.mod_lt _ (by decide)⟩

/-- Counterexample CE81 (`Z8` / `Z9`, `['propext']` — Source Bridges + Modal Equivalence Boundary):
    1. Edge-native dynamics (`boundB1 curlFlow = 0` yet `IsSIW_Strong edgeCurlStep`) live directly
       on relations without needing standalone node sources;
    2. Howard's contextual magic witness (`-1 < 0` Wigner negativity) strictly surpasses non-contextual
       assignments (`-2 ≤ detCHSH ≤ 2`);
    3. Noll's Lawvere–Tierney closure upgrade expands selectivity (`3 → 6 < 12`) cleanly while
       sustaining `IsSIW_Strong hexUpgradeStep` (`{0, 4, 8} ⊆ hexUpgrade triadC12`);
    4. Yet lossless `CompleteModalInfo ↔ GRFSpace` round-trip (`CE51`) holds across ALL `(W, P)`,
       preserving the honest boundary between representational bi-interpretability and ontology. -/
theorem z8_ce81_contextuality_magic_and_modal_info_asymmetry_boundary :
    (boundB1 curlFlow = ⟨0, 0, 0⟩ ∧ IsSIW_Strong edgeCurlStep) ∧
    ((∀ a0 a1 b0 b1 : Bool, (-2 : Int) ≤ detCHSH a0 a1 b0 b1 ∧ detCHSH a0 a1 b0 b1 ≤ 2) ∧
      magicWigner.x0 < 0 ∧ ¬ isNonNegTriple magicWigner) ∧
    (count12 triadC12 = 3 ∧ count12 (hexUpgrade triadC12) = 6 ∧
      count12 (hexUpgrade triadC12) < 12 ∧ IsSIW_Strong hexUpgradeStep) ∧
    ((∀ {W P : Type} (G : GRFSpace W P), fromModal (toModal G) = G) ∧
      (∀ {W P : Type} (M : CompleteModalInfo W P), toModal (fromModal M) = M)) := by
  refine ⟨⟨rfl, ?_⟩,
    ⟨z_howard_contextuality_magic_facet_separation.1,
      z_howard_contextuality_magic_facet_separation.2.2.2.2.1,
      z_howard_contextuality_magic_facet_separation.2.2.2.2.2⟩,
    ⟨rfl, rfl, by decide, ?_⟩,
    w4_ce51_complete_modal_info_recovers_fitness_while_restricted_obs_fails.2⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro e _; exact ⟨⟨(e.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, rfl, trivial⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, rfl, ?_⟩
      intro hbad; change (1 : Nat) = 2 at hbad; cases hbad
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, by decide, rfl⟩
  · refine ⟨fun z => z.val = 0 ∨ z.val = 4 ∨ z.val = 8, ?_, ?_, ?_⟩
    · intro z hz
      rcases hz with h0 | h4 | h8
      · have hz0 : z = ⟨0, by decide⟩ := Fin.ext h0; subst hz0
        refine ⟨⟨4, by decide⟩, ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · have hz4 : z = ⟨4, by decide⟩ := Fin.ext h4; subst hz4
        refine ⟨⟨8, by decide⟩, ⟨rfl, rfl, rfl⟩, Or.inr (Or.inr rfl)⟩
      · have hz8 : z = ⟨8, by decide⟩ := Fin.ext h8; subst hz8
        refine ⟨⟨0, by decide⟩, ⟨rfl, rfl, rfl⟩, Or.inl rfl⟩
    · refine ⟨⟨0, by decide⟩, ⟨4, by decide⟩, ⟨4, by decide⟩,
        Or.inl rfl, Or.inr (Or.inl rfl), ⟨rfl, rfl, rfl⟩, ?_⟩
      intro hbad; exact absurd hbad.2.2 (by decide)
    · refine ⟨⟨0, by decide⟩, ⟨4, by decide⟩, Or.inl rfl, Or.inr (Or.inl rfl), by decide,
        ⟨rfl, rfl, rfl⟩⟩

/-! ### 2. Adversarial Synthesis & Relative Fundamentality Without Absolutism (`CE82`) -/

/-- Counterexample CE82 (`Z10` / `Z11`, `0` axioms `[]` — Joint Consistency & Foundational Limits):
    Synthesizes the Phase Z finding constructively:
    1. Relation & Process form an inseparable, mutually constitutive yet explanatorily asymmetric
       pair (`InseparableAsymPair`, `CE77`), strictly prior to derivative `HasLiveForm`;
    2. Reified records lose generative history and `PrimPolarity ≠ DerivPolarity` (`CE79`), while
       Stage-2 derivative form achieves recursive indispensability without origin reversal (`CE80`);
    3. Both structural atomism (`Z-F2`) and relational QM (`Z-F3`) sustain `IsSIW_Strong` (`CE78`);
    4. Yet NO ultimate foundational bottom exists (`∀ k, ¬ AbsPrimary DescendingLayer k`, `W5`). -/
theorem z10_ce82_invariant_ontology_adversarial_synthesis_and_limits :
    InseparableAsymPair RelCompat DirectedProc ∧
    (¬ ∃ dec : Nat → GenHistory, ∀ h : GenHistory, dec (recordProj h) = h) ∧
    (IsSIW_Strong originStep ∧ IsSIW_Strong embodiedStep ∧
      ∀ b : Bool, ∀ s2 : RecState, ¬ embodiedStep ⟨true, b, false⟩ s2) ∧
    (IsSIW_Strong esfeldStep ∧ IsSIW_Strong rovelliRelStep ∧ ¬ IsSIW_Strong tegmarkStaticStep) ∧
    (∀ k : Nat, ¬ AbsPrimary DescendingLayer k) := by
  exact ⟨
    z3_ce77_strict_constprior_fails_on_inseparable_pair_resolved_by_asym_unity.2.1,
    z5_ce79_reified_record_loses_generative_history_and_dual_polarities.1.2,
    ⟨z7_ce80_derivative_form_recursive_indispensability_without_origin_reversal.1,
     z7_ce80_derivative_form_recursive_indispensability_without_origin_reversal.2.2.1,
     z7_ce80_derivative_form_recursive_indispensability_without_origin_reversal.2.2.2.1⟩,
    z2_ce78_esfeld_structural_atomism_and_floridi_isr_rivals_vs_timeless_block,
    w5_relative_fundamentality_without_absolutism.2.2.1
  ⟩

end GRF.InvariantOntologySynthesis
