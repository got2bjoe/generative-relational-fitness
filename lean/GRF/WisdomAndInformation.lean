/-
  GRF/WisdomAndInformation.lean

  Phase W2 — Wisdom and the Constitution of Information (CE48–CE49).

  Investigates carefully whether consequential differentiation (information) presupposes
  minimal relational compatibility, selective contrast, or full threefold wisdom:
    1. Counterexample CE48 (`w2_ce48_terminal_information_refutes_full_wisdom_constitutive_priority`):
       Terminal 1-shot differentiation (`termGRF`) produces distinct outcomes `.deadA ≠ .deadB`
       whose futures vanish completely (`¬ HasFuture`), refuting the over-broad claim that
       momentary information requires full generative wisdom (`furtherBecoming`).
    2. Counterexample CE49 (`w2_ce49_selective_contrast_and_information_mutually_constitutive`):
       Bare coherence (`HasBareCoherence`) is strictly weaker than information, whereas
       selective compatibility (`HasSelCompat`) and binary information (`HasInfoContrast`) are
       mutually constitutive (`↔`).
    3. `w2_sustained_information_requires_generative_wisdom`:
       Proves universally for ANY `G : GRFSpace W P` and `w0 : W` that **sustained /
       indefinitely continuing** consequential differentiation (`SustainedInfo G w0`) forces
       coherence, consequentiality, AND further becoming (`ReachN (n+1)`) at every horizon `n : Nat`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.Foundations
import GRF.GRFWorldCore

namespace GRF.WisdomAndInformation

open GRF.Foundations
open GRF.GRFWorldCore

/-- Terminal 3-node carrier `{s0, deadA, deadB}` for `CE48`. -/
inductive TermNode
  | s0
  | deadA
  | deadB

/-- Transitions from `.s0`: `false ↦ .deadA` and `true ↦ .deadB`; both endpoints terminate. -/
inductive TermStep : TermNode → Bool → TermNode → Prop
  | toA : TermStep .s0 false .deadA
  | toB : TermStep .s0 true .deadB

def termGRF : GRFSpace TermNode Bool where
  Fit := TermStep

/-- Counterexample CE48 (`0` axioms — Terminal Information Does Not Require Further Becoming):
    1. `.s0` supports genuine consequential differentiation (`Differentiates termGRF .s0 false true`);
    2. Resulting outcomes `.deadA` and `.deadB` are distinct (`deadA ≠ deadB`);
    3. Both outcomes immediately terminate (`¬ HasFuture termGRF .deadA ∧ ¬ HasFuture termGRF .deadB`),
       destroying kernel viability (`¬ ViableKernel termGRF (fun _ => True)`): momentary
       information does NOT constitutively entail full threefold wisdom (`furtherBecoming`). -/
theorem w2_ce48_terminal_information_refutes_full_wisdom_constitutive_priority :
    Differentiates termGRF .s0 false true ∧
    (TermNode.deadA ≠ TermNode.deadB) ∧
    (¬ HasFuture termGRF .deadA ∧ ¬ HasFuture termGRF .deadB) ∧
    ¬ ViableKernel termGRF (fun _ => True) := by
  refine ⟨⟨.deadA, .toA, fun h => by cases h⟩, TermNode.noConfusion, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨_, _, h⟩; cases h
  · rintro ⟨_, _, h⟩; cases h
  · intro hViab
    obtain ⟨_, _, h, _⟩ := hViab .deadA trivial
    cases h

/-- Bare compatibility: at least one self-coherent participation exists. -/
def HasBareCoherence {X : Type} (C : X → X → Prop) : Prop :=
  ∃ x, C x x

/-- Selective compatibility: both compatible and incompatible pairs exist. -/
def HasSelCompat {X : Type} (C : X → X → Prop) : Prop :=
  (∃ x y, C x y) ∧ (∃ x y, ¬ C x y)

/-- Binary informational contrast: probe `P` assumes distinct values across two realizations. -/
def HasInfoContrast {X : Type} (P : X → Bool) : Prop :=
  ∃ x y, P x ≠ P y

/-- Counterexample CE49 (`0` axioms — Bare Coherence < Information ↔ Selective Compatibility):
    1. Bare coherence (`fun _ _ => True` on `Bool`) holds WITHOUT any `HasInfoContrast`
       on constant `fun _ => false`, proving bare compatibility is strictly weaker;
    2. For ANY carrier `X` and probe `P : X → Bool`, `HasInfoContrast P` holds if and only if
       induced compatibility `fun x y => P x = P y` is selectively constrained (`HasSelCompat`),
       establishing exact mutual constitution between selective contrast and binary information. -/
theorem w2_ce49_selective_contrast_and_information_mutually_constitutive :
    (HasBareCoherence (fun _ _ : Bool => True) ∧
      ¬ HasInfoContrast (fun _ : Bool => false)) ∧
    (∀ {X : Type} (P : X → Bool),
      HasInfoContrast P ↔ HasSelCompat (fun x y => P x = P y)) := by
  refine ⟨⟨⟨false, trivial⟩, ?_⟩, ?_⟩
  · rintro ⟨_, _, hNe⟩
    exact hNe rfl
  · intro X P
    constructor
    · rintro ⟨x, y, hNe⟩
      exact ⟨⟨x, x, rfl⟩, ⟨x, y, hNe⟩⟩
    · rintro ⟨_, ⟨x, y, hNe⟩⟩
      exact ⟨x, y, hNe⟩

/-- Indefinitely sustained informational differentiation from `w0`: at every step depth `n`,
    some reachable realization `w` continues to differentiate participations `p` vs `q`. -/
def SustainedInfo {W P : Type} (G : GRFSpace W P) (w0 : W) : Prop :=
  ∀ n : Nat, ∃ w p q, ReachN G n w0 w ∧ Differentiates G w p q

/-- W2.1 (`0` axioms — Sustained Information Constitutively Requires Generative Wisdom):
    Whenever `SustainedInfo G w0` holds, at EVERY horizon `n : Nat` there exists a reachable
    state `w` exhibiting coherence (`G.Fit w p w'`), consequentiality (`Differentiates G w p q`),
    AND further becoming (`ReachN G (n + 1) w0 wNext` continuing past horizon `n`), uniting all
    three pillars of full generative wisdom across sustained trajectories. -/
theorem w2_sustained_information_requires_generative_wisdom {W P : Type}
    (G : GRFSpace W P) (w0 : W) (hSust : SustainedInfo G w0) :
    ∀ n : Nat,
      (∃ w w' p q, ReachN G n w0 w ∧ G.Fit w p w' ∧ Differentiates G w p q ∧ HasFuture G w) ∧
      (∃ w1 w2 p2 q2, ReachN G (n + 1) w0 w1 ∧ G.Fit w1 p2 w2 ∧ Differentiates G w1 p2 q2) := by
  intro n
  obtain ⟨w, p, q, hReach, w', hFit, hnFit⟩ := hSust n
  obtain ⟨w1, p2, q2, hReach1, w2, hFit1, hnFit1⟩ := hSust (n + 1)
  exact ⟨⟨w, w', p, q, hReach, hFit, ⟨w', hFit, hnFit⟩, ⟨p, w', hFit⟩⟩,
    ⟨w1, w2, p2, q2, hReach1, hFit1, ⟨w2, hFit1, hnFit1⟩⟩⟩

end GRF.WisdomAndInformation
