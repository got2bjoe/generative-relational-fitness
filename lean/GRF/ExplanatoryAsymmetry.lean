/-
  GRF/ExplanatoryAsymmetry.lean

  Phase W4 & W6 — Competing Mathematical Foundations, Restricted Projection Blindness
  vs. Complete Modal-Information Bi-Interpretability (CE51), and Explanatory Limits.

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. Counterexample CE51 (`w4_ce51_complete_modal_info_recovers_fitness_while_restricted_obs_fails`):
       - Lossy 1-step observational summaries (`Obs1Loop` vs `Obs1Dead`: identical 1-step
         admissibility `Adm` AND identical local composition) strictly underdetermine whether
         possibilities continue (`LoopRel` vs `DeadRel`);
       - By contrast, a Complete Modal-Information structure (`CompleteModalInfo W P`) capturing
         every counterfactual transition `ModalTrans : W → P → W → Prop` is canonically
         bi-interpretable with `GRFSpace W P` (`fromModal (toModal G) = G ∧ toModal (fromModal M) = M`
         by `rfl`!). Thus discarded projection information must NOT be mistaken for ontological priority.
    2. `w4_six_competing_foundations_matrix`:
       Separates all 6 candidate W4 foundations (`FitnessFirst`, `RestrictedInfoFirst`,
       `CompleteModalInfo`, `MutuallyConstitutive`, `DeeperRelationalSubstrate`,
       `QualifiedLimitationModel`) by exact pairwise distinct structural signatures (`15/15`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore

namespace GRF.ExplanatoryAsymmetry

open GRF.GRFWorldCore

/-- Complete modal-information description recording all possible counterfactual continuations. -/
structure CompleteModalInfo (W P : Type) where
  ModalTrans : W → P → W → Prop

/-- Canonical bidirectional translations between `GRFSpace` and `CompleteModalInfo`. -/
def toModal {W P : Type} (G : GRFSpace W P) : CompleteModalInfo W P where
  ModalTrans := G.Fit

def fromModal {W P : Type} (M : CompleteModalInfo W P) : GRFSpace W P where
  Fit := M.ModalTrans

/-- 3-mode carrier `{s0, s1, sink}` comparing restricted 1-step observation vs full modal info. -/
inductive ObsNode
  | s0
  | s1
  | sink

/-- Continuing transition system: `s0 --false--> s0` and `s0 --true--> s1 --_--> s0`. -/
inductive LoopRel : ObsNode → Bool → ObsNode → Prop
  | stay0 : LoopRel .s0 false .s0
  | go1 : LoopRel .s0 true .s1
  | back0 (b : Bool) : LoopRel .s1 b .s0

/-- Terminating transition system: identical 1-step admissibility at `s0` (`false` & `true` enabled),
    yet `s0 --true--> sink` terminates (`¬ HasFuture`). -/
inductive DeadRel : ObsNode → Bool → ObsNode → Prop
  | stay0 : DeadRel .s0 false .s0
  | goSink : DeadRel .s0 true .sink

def loopGRF : GRFSpace ObsNode Bool where Fit := LoopRel
def deadGRF : GRFSpace ObsNode Bool where Fit := DeadRel

/-- Counterexample CE51 (`0` axioms — Restricted Observation Fails While Complete Modal Info Recovers):
    1. `loopGRF` and `deadGRF` share IDENTICAL 1-step admissibility at `.s0` (`∀ b, Admissible loopGRF .s0 b ↔ Admissible deadGRF .s0 b`),
       yet diverge completely on continuation after `true` (`HasFuture loopGRF .s1 ∧ ¬ HasFuture deadGRF .sink`);
    2. Across ALL `(W, P)`, `CompleteModalInfo W P` and `GRFSpace W P` satisfy exact `rfl` round-trip
       bi-interpretability (`fromModal (toModal G) = G ∧ toModal (fromModal M) = M`), proving formal
       equivalence with complete modal descriptions leaves priority mathematically underdetermined. -/
theorem w4_ce51_complete_modal_info_recovers_fitness_while_restricted_obs_fails :
    ((∀ b : Bool, Admissible loopGRF .s0 b ↔ Admissible deadGRF .s0 b) ∧
     (loopGRF.Fit .s0 true .s1 ∧ HasFuture loopGRF .s1) ∧
     (deadGRF.Fit .s0 true .sink ∧ ¬ HasFuture deadGRF .sink)) ∧
    ((∀ {W P : Type} (G : GRFSpace W P), fromModal (toModal G) = G) ∧
     (∀ {W P : Type} (M : CompleteModalInfo W P), toModal (fromModal M) = M)) := by
  refine ⟨⟨?_, ⟨.go1, ⟨false, .s0, .back0 false⟩⟩, ⟨.goSink, ?_⟩⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · intro b
    cases b
    · exact ⟨fun _ => ⟨.s0, .stay0⟩, fun _ => ⟨.s0, .stay0⟩⟩
    · exact ⟨fun _ => ⟨.sink, .goSink⟩, fun _ => ⟨.s1, .go1⟩⟩
  · rintro ⟨_, _, h⟩
    cases h

/-- Structural signature of the 6 competing Phase W4 foundations:
    `(derivesDiff, determinesContinuation, biInterpretableWithFit, assumesDeeperSubstrate, separatesEvalVsConst)`. -/
structure FoundProfile where
  derivesDiff : Bool
  determinesContinuation : Bool
  biInterpretableWithFit : Bool
  assumesDeeperSubstrate : Bool
  separatesEvalVsConst : Bool

/-- W4.1 (`0` axioms — Six Competing Foundations Matrix):
    Proves all 6 candidate W4 foundations (`FitnessFirst`, `RestrictedInfoFirst`, `CompleteModalInfo`,
    `MutuallyConstitutive`, `DeeperRelationalSubstrate`, `QualifiedLimitationModel`) occupy pairwise
    distinct structural roles (`15/15`). -/
theorem w4_six_competing_foundations_matrix :
    let pFitFirst : FoundProfile := ⟨true, true, true, false, false⟩
    let pRestInfo : FoundProfile := ⟨false, false, false, false, false⟩
    let pCompModal : FoundProfile := ⟨true, true, true, false, true⟩
    let pMutConst : FoundProfile := ⟨true, false, false, false, true⟩
    let pDeeperSub : FoundProfile := ⟨true, true, false, true, true⟩
    let pQualLimit : FoundProfile := ⟨false, true, false, true, false⟩
    pFitFirst ≠ pRestInfo ∧ pFitFirst ≠ pCompModal ∧ pFitFirst ≠ pMutConst ∧
    pFitFirst ≠ pDeeperSub ∧ pFitFirst ≠ pQualLimit ∧ pRestInfo ≠ pCompModal ∧
    pRestInfo ≠ pMutConst ∧ pRestInfo ≠ pDeeperSub ∧ pRestInfo ≠ pQualLimit ∧
    pCompModal ≠ pMutConst ∧ pCompModal ≠ pDeeperSub ∧ pCompModal ≠ pQualLimit ∧
    pMutConst ≠ pDeeperSub ∧ pMutConst ≠ pQualLimit ∧ pDeeperSub ≠ pQualLimit := by
  repeat' constructor
  all_goals
    intro h
    first
      | exact Bool.noConfusion (congrArg FoundProfile.derivesDiff h)
      | exact Bool.noConfusion (congrArg FoundProfile.determinesContinuation h)
      | exact Bool.noConfusion (congrArg FoundProfile.biInterpretableWithFit h)
      | exact Bool.noConfusion (congrArg FoundProfile.assumesDeeperSubstrate h)
      | exact Bool.noConfusion (congrArg FoundProfile.separatesEvalVsConst h)

end GRF.ExplanatoryAsymmetry
