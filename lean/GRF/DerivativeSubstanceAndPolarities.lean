/-
  GRF/DerivativeSubstanceAndPolarities.lean

  Phase Z — Stage 2 (`Z5–Z7`, `CE79–CE80`): Reification Loss ("Ghost of a Dead Process"),
  External vs. Internal Polarities, and Recursive Indispensability Without Origin Reversal.

  Formalizes without `Classical.choice` (`0` axioms `[]`):
    1. `CE79` (`z5_ce79_reified_record_loses_generative_history_and_dual_polarities`):
       - (`Z5`): Two strictly distinct generative histories (`directToggle ≠ doubleBounce`) collapse to the
         exact same stabilized trace (`recordProj = 1`), proving lossy reconstruction from frozen traces;
       - (`Z6`): Proves structural non-isomorphism between `PrimPolarity` (symmetric exchange across
         two primordial roles `sophiaRel ↔ logosProc`) and `DerivPolarity` (asymmetric life–death
         polarity inside the derivative third where `alive → alive/dead` yet `dead` cannot self-generate).
    2. `CE80` (`z7_ce80_derivative_form_recursive_indispensability_without_origin_reversal`):
       - (`Z7`): Constructs a two-stage generative architecture proving:
         * Stage 1 (`origin`, zero form token `false`) satisfies `IsSIW_Strong` without the derivative third;
         * Stage 2 (`embodied`, with form token `true`) satisfies `IsSIW_Strong`, yet loses all outgoing
           continuation (`0` viable transitions) if the derivative form is withdrawn (`embodiedMissing`),
           showing recursive indispensability of the derivative third without reversing origin priority!

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.FormalHardening

namespace GRF.DerivativeSubstanceAndPolarities

open GRF.GRFWorldCore
open GRF.FormalHardening

/-! ### 1. Lossy Record Projection (`Z5`) & Structural Non-Isomorphism of Polarities (`Z6`) -/

/-- Distinct dynamical generative histories producing stabilized traces. -/
inductive GenHistory where
  | directToggle
  | doubleBounce
  | delayedFold
  | deadStop
  deriving DecidableEq, Repr

/-- Non-injective trace / record projection collapsing distinct histories to one frozen integer count. -/
def recordProj : GenHistory → Nat
  | .directToggle => 1
  | .doubleBounce => 1
  | .delayedFold  => 2
  | .deadStop     => 0

/-- External polarity across the two complementary primordial roles (Relation ↔ Process). -/
inductive PrimPole where
  | sophiaRel
  | logosProc
  deriving DecidableEq, Repr

def PrimPolarity (p1 p2 : PrimPole) : Prop :=
  p1 ≠ p2

/-- Internal polarity within the derivative stabilized domain (`Zōē` life ↔ death asymmetry). -/
inductive DerivPole where
  | alive
  | dead
  deriving DecidableEq, Repr

def DerivPolarity (d1 _d2 : DerivPole) : Prop :=
  d1 = .alive

/-- Counterexample CE79 (`Z5` / `Z6`, `0` axioms `[]` — Reification Loss & Dual Polarity Separation):
    1. Distinct generative histories collide under trace projection (`directToggle ≠ doubleBounce`,
       `recordProj = 1`), so no decoder `dec : Nat → GenHistory` can recover full history;
    2. `PrimPolarity` (serial bijection-symmetric swap across two complementary roles) and
       `DerivPolarity` (internal asymmetric continuation vs terminal pole with zero outgoing from `.dead`)
       admit ZERO relation-preserving bijections across `PrimPole ↔ DerivPole`. -/
theorem z5_ce79_reified_record_loses_generative_history_and_dual_polarities :
    ((GenHistory.directToggle ≠ GenHistory.doubleBounce ∧
        recordProj .directToggle = recordProj .doubleBounce) ∧
      ¬ ∃ dec : Nat → GenHistory, ∀ h : GenHistory, dec (recordProj h) = h) ∧
    ((∀ p : PrimPole, ∃ q : PrimPole, PrimPolarity p q) ∧
      (∀ d : DerivPole, ¬ DerivPolarity .dead d) ∧
      ¬ ∃ (f : PrimPole → DerivPole),
        (f .sophiaRel ≠ f .logosProc) ∧
        (∀ p1 p2 : PrimPole, PrimPolarity p1 p2 ↔ DerivPolarity (f p1) (f p2))) := by
  refine ⟨⟨⟨GenHistory.noConfusion, rfl⟩, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨dec, hdec⟩
    have h1 : dec 1 = .directToggle := hdec .directToggle
    have h2 : dec 1 = .doubleBounce := hdec .doubleBounce
    exact GenHistory.noConfusion (h1.symm.trans h2)
  · intro p
    cases p
    · exact ⟨.logosProc, PrimPole.noConfusion⟩
    · exact ⟨.sophiaRel, PrimPole.noConfusion⟩
  · intro d hbad
    exact DerivPole.noConfusion hbad
  · rintro ⟨f, hne, hiff⟩
    have hAlive1 : DerivPolarity (f .sophiaRel) (f .logosProc) :=
      (hiff .sophiaRel .logosProc).mp PrimPole.noConfusion
    have hAlive2 : DerivPolarity (f .logosProc) (f .sophiaRel) :=
      (hiff .logosProc .sophiaRel).mp PrimPole.noConfusion
    have hs : f .sophiaRel = .alive := hAlive1
    have hl : f .logosProc = .alive := hAlive2
    exact hne (hs.trans hl.symm)

/-! ### 2. Derivative Recursive Indispensability Without Origin Reversal (`Z7`) -/

/-- State across a two-stage system: `(phase, phaseToggle, hasForm)`:
    - `phase = false`: Stage-1 origin (requires NO derivative form token `hasForm = false`);
    - `phase = true`: Stage-2 embodied continuation (requires `hasForm = true`; collapses if `hasForm = false`). -/
structure RecState where
  embodiedPhase : Bool
  toggleBit : Bool
  hasForm : Bool
  deriving DecidableEq, Repr

/-- Stage-1 origin dynamics operating purely without derivative form (`hasForm = false`). -/
def originStep (s1 s2 : RecState) : Prop :=
  s1.embodiedPhase = false ∧ s2.embodiedPhase = false ∧
  s1.hasForm = false ∧ s2.hasForm = false ∧
  s2.toggleBit = !s1.toggleBit

/-- Stage-2 embodied dynamics requiring stabilized derivative form (`hasForm = true`) to sustain continuation. -/
def embodiedStep (s1 s2 : RecState) : Prop :=
  s1.embodiedPhase = true ∧ s2.embodiedPhase = true ∧
  s1.hasForm = true ∧ s2.hasForm = true ∧
  s2.toggleBit = !s1.toggleBit

/-- Inert terminal trace with zero outgoing transitions. -/
def terminalStep (_s1 _s2 : RecState) : Prop :=
  False

/-- Counterexample CE80 (`Z7`, `0` axioms `[]` — Origin Independence vs Stage-2 Recursive Indispensability):
    1. Stage-1 `originStep` achieves full hardened `IsSIW_Strong` with `hasForm = false` everywhere
       (derivative substance is NOT required at origin);
    2. Stage-2 `embodiedStep` achieves full hardened `IsSIW_Strong` ONLY when `hasForm = true`
       (every `hasForm = false` state in embodied phase has `0` outgoing `embodiedStep` transitions);
    3. Contrasts cleanly against `terminalStep` (inert trace failing `IsSIW_Strong`). -/
theorem z7_ce80_derivative_form_recursive_indispensability_without_origin_reversal :
    IsSIW_Strong originStep ∧
    (∀ s1 s2, originStep s1 s2 → s1.hasForm = false) ∧
    IsSIW_Strong embodiedStep ∧
    (∀ b : Bool, ∀ s2 : RecState, ¬ embodiedStep ⟨true, b, false⟩ s2) ∧
    ¬ IsSIW_Strong terminalStep := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun s => s.embodiedPhase = false ∧ s.hasForm = false, ?_, ?_, ?_⟩
    · rintro ⟨ep, tb, hf⟩ ⟨h1, h2⟩
      exact ⟨⟨false, !tb, false⟩, ⟨h1, rfl, h2, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · refine ⟨⟨false, false, false⟩, ⟨false, true, false⟩, ⟨false, true, false⟩,
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      intro hbad
      exact Bool.noConfusion hbad.2.2.2.2
    · refine ⟨⟨false, false, false⟩, ⟨false, true, false⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
        by decide, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro s1 _ h; exact h.2.2.1
  · refine ⟨fun s => s.embodiedPhase = true ∧ s.hasForm = true, ?_, ?_, ?_⟩
    · rintro ⟨ep, tb, hf⟩ ⟨h1, h2⟩
      exact ⟨⟨true, !tb, true⟩, ⟨h1, rfl, h2, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · refine ⟨⟨true, false, true⟩, ⟨true, true, true⟩, ⟨true, true, true⟩,
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      intro hbad
      exact Bool.noConfusion hbad.2.2.2.2
    · refine ⟨⟨true, false, true⟩, ⟨true, true, true⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
        by decide, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro _ _ hbad
    exact Bool.noConfusion hbad.2.2.1
  · rintro ⟨_, _, _, ⟨_, _, _, _, _, h⟩⟩
    exact h

end GRF.DerivativeSubstanceAndPolarities
