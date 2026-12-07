/-
  GRF/OperationalQuotientSensitivity.lean

  Phase R2 — Unified Operational Equivalence & Viability Preservation (Counterexample CE27).

  Proves constructively (`0` `Classical.choice` throughout) why 1-step operational
  admissibility equivalence (`ObsEquiv` / `RoleQuot`) is too coarse to preserve
  viability kernels, whereas full relational bisimulation preserves `ViableKernel`
  universally across arbitrary graphs:
    1. `r2_bisimulation_preserves_viability_kernel` (`0` axioms):
       For ANY `G : GRFSpace W P`, relational bisimulation `R`, and viability
       kernel `S`, the `R`-saturated image `SatR R S` is also a `ViableKernel`.
    2. Counterexample CE27 (`r2_ce27_coarse_quotient_breaks_viability_invariance`, `0` axioms):
       In `coarse3`, configurations `0` and `1` are 1-step `ObsEquiv` (`Admissible`),
       yet `0` loops inside a `ViableKernel` while `1` transitions solely into dead
       sink `2` and lies inside zero viability kernels.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore

namespace GRF.OperationalQuotientSensitivity

open GRF.GRFWorldCore

/-- Forward simulation / bisimulation relation over configurations in `G`. -/
def IsBisimulation {W P : Type} (G : GRFSpace W P) (R : W → W → Prop) : Prop :=
  ∀ u v p u', R u v → G.Fit u p u' → ∃ v', G.Fit v p v' ∧ R u' v'

/-- Image / saturation of subset `S` along relation `R`. -/
def SatR {W : Type} (R : W → W → Prop) (S : W → Prop) (v : W) : Prop :=
  ∃ u, S u ∧ R u v

/-- R2.1 (`0` axioms — Universal Bisimulation Preservation of Viability Kernels):
    Whenever `R` is a relational simulation over `G` and `S` is a viability kernel,
    every configuration `R`-related to `S` remains indefinitely viable in `SatR R S`. -/
theorem r2_bisimulation_preserves_viability_kernel {W P : Type}
    (G : GRFSpace W P) (R : W → W → Prop) (S : W → Prop)
    (hBisim : IsBisimulation G R) (hViab : ViableKernel G S) :
    ViableKernel G (SatR R S) := by
  intro v ⟨u, huS, huv⟩
  obtain ⟨p, u', hfit, hu'S⟩ := hViab u huS
  obtain ⟨v', hvfit, huv'⟩ := hBisim u v p u' huv hfit
  exact ⟨p, v', hvfit, ⟨u', hu'S, huv'⟩⟩

/-- Concrete 3-configuration system separating 1-step `ObsEquiv` from viability:
    `0 → 0` (viable loop), `1 → 2` (terminal transition), `2` dead sink. -/
def coarse3 : GRFSpace (Fin 3) Unit where
  Fit w _ w' := (w.val = 0 ∧ w'.val = 0) ∨ (w.val = 1 ∧ w'.val = 2)

/-- Counterexample CE27 (`0` axioms — Coarse 1-Step Admissibility Equivalence Fails Viability):
    1. `0` and `1` are operationally equivalent in `RoleQuot coarse3` (`ObsEquiv`);
    2. `{0}` is an exact `ViableKernel`;
    3. NO viability kernel in `coarse3` can contain `1` (because `1` lands in dead sink `2`). -/
theorem r2_ce27_coarse_quotient_breaks_viability_invariance :
    ObsEquiv coarse3 ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    ViableKernel coarse3 (fun w => w.val = 0) ∧
    (∀ S : Fin 3 → Prop, ViableKernel coarse3 S → ¬ S ⟨1, by decide⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _
    constructor <;> intro _
    · exact ⟨⟨2, by decide⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨⟨0, by decide⟩, Or.inl ⟨rfl, rfl⟩⟩
  · intro _ hw
    exact ⟨(), ⟨0, by decide⟩, Or.inl ⟨hw, rfl⟩, rfl⟩
  · intro S hV hs1
    obtain ⟨_, w2, h1, hw2S⟩ := hV ⟨1, by decide⟩ hs1
    have hw2val : w2.val = 2 := by
      rcases h1 with ⟨h0, _⟩ | ⟨_, h2⟩
      · exact False.elim ((by decide : (1 : Nat) ≠ 0) h0)
      · exact h2
    obtain ⟨_, _, h2, _⟩ := hV w2 hw2S
    rcases h2 with ⟨h20, _⟩ | ⟨h21, _⟩
    · rw [hw2val] at h20; exact (by decide : (2 : Nat) ≠ 0) h20
    · rw [hw2val] at h21; exact (by decide : (2 : Nat) ≠ 1) h21

end GRF.OperationalQuotientSensitivity
