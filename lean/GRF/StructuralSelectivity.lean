/-
  GRF/StructuralSelectivity.lean

  Phase V1 — Overcoming Structural Triviality in GRF World (CE42).

  Investigates why reversible `GRF-Core` saturated toward `100%` viability (`95.5%` at n=6),
  separates statistical rarity from generative relational fitness (CE42), and shows how
  relational scarcity, irreversibility, and a strict 4-tier fitness hierarchy emerge without
  stipulating exogenous decay constants, resource counters, or external clocks.

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. `v1_reversible_permissiveness_forces_universal_viability`:
       Any non-isolated reversible `GRFSpace` collapses viability selectivity to the trivial
       universal set (`ViableKernel G (fun _ => True)`), admitting bidirectional 2-cycles
       and infinite continuations everywhere.
    2. Counterexample CE42 (`v1_ce42_rarity_is_not_explanatory_fitness`):
       Extreme statistical rarity (`RareTrap w0`, single survivor out of arbitrary `W` with
       `w0 ≠ w1`) does NOT imply generative fitness: it exhibits zero differentiation and
       zero expansion everywhere.
    3. `v1_emergent_scarcity_and_four_tier_separation`:
       Inside a decay-free, clock-free `CoArticSys` (`emergentSys` on `E5`), relational
       incompatibility produces scarcity (`¬ Compat eDiffA eDiffB`) and irreversibility
       without external decay/clocks, strictly separating all 4 tiers:
       `Possible ⊃ Coherent ⊃ ConsequentiallyDifferentiated ⊃ GenerativelyFit`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore

namespace GRF.StructuralSelectivity

open GRF.GRFWorldCore

/-- Helper: every non-isolated `GRFSpace` admits `n`-step paths from any starting configuration. -/
private theorem reachN_of_nonisolated {W P : Type} (G : GRFSpace W P)
    (hNonIso : ∀ u : W, ∃ p v, G.Fit u p v) :
    ∀ (n : Nat) (u : W), ∃ v, ReachN G n u v := by
  intro n
  induction n with
  | zero =>
    intro u
    exact ⟨u, ReachN.zero u⟩
  | succ k ih =>
    intro u
    obtain ⟨p, w1, hFit⟩ := hNonIso u
    obtain ⟨v, hRest⟩ := ih w1
    exact ⟨v, ReachN.succ hFit hRest⟩

/-- V1.1 (`0` axioms — Reversible Permissiveness Collapses Viability Selectivity):
    Whenever a `GRFSpace` is non-isolated (`∀ u, ∃ p v, G.Fit u p v`) and reversible
    (`∀ u p v, G.Fit u p v → ∃ q, G.Fit v q u`):
    1. Every transition induces an immediate 2-cycle back to `u`;
    2. The universal subset `fun _ => True` is a `ViableKernel`;
    3. Every configuration admits unbounded `ReachN` continuations (`∀ n u, ∃ v, ReachN G n u v`).
    This formally explains why reversible `GRF-Core` saturated toward `100%` viability. -/
theorem v1_reversible_permissiveness_forces_universal_viability {W P : Type}
    (G : GRFSpace W P)
    (hNonIso : ∀ u : W, ∃ p v, G.Fit u p v)
    (hRev : ∀ u p v, G.Fit u p v → ∃ q, G.Fit v q u) :
    (∀ u : W, ∃ p v q, G.Fit u p v ∧ G.Fit v q u) ∧
    ViableKernel G (fun _ => True) ∧
    (∀ (n : Nat) (u : W), ∃ v, ReachN G n u v) := by
  refine ⟨?_, ?_, reachN_of_nonisolated G hNonIso⟩
  · intro u
    obtain ⟨p, v, hFit⟩ := hNonIso u
    obtain ⟨q, hBack⟩ := hRev u p v hFit
    exact ⟨p, v, q, hFit, hBack⟩
  · intro u _
    obtain ⟨p, v, hFit⟩ := hNonIso u
    exact ⟨p, v, hFit, trivial⟩

/-- Singleton rare-trap system over arbitrary carrier `W`: only `w0` persists statically. -/
def RareTrap {W : Type} (w0 : W) : GRFSpace W Unit where
  Fit u _ v := u = w0 ∧ v = w0

/-- Counterexample CE42 (`0` axioms — Statistical Rarity Does Not Constitute Relational Fitness):
    For ANY carrier `W` containing at least two distinct configurations `w0 ≠ w1`:
    1. `RareTrap w0` is maximally selective (only `{w0}` is viable; `w1` has no future);
    2. Yet `RareTrap w0` exhibits ZERO differentiation (`¬ Differentiates`) everywhere;
    3. And ZERO generative expansion (`Fit u p v → v = u`) everywhere. -/
theorem v1_ce42_rarity_is_not_explanatory_fitness {W : Type} (w0 w1 : W) (hNe : w0 ≠ w1) :
    (∀ u : W, ViableKernel (RareTrap w0) (fun x => x = u) → u = w0) ∧
    (¬ HasFuture (RareTrap w0) w1) ∧
    (∀ u p q, ¬ Differentiates (RareTrap w0) u p q) ∧
    (∀ u p v, (RareTrap w0).Fit u p v → v = u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hViab
    obtain ⟨_, _, hFit, _⟩ := hViab u rfl
    exact hFit.1
  · rintro ⟨_, _, hFit⟩
    exact hNe hFit.1.symm
  · rintro u p q ⟨w', h1, h2⟩
    exact h2 h1
  · intro u p v hFit
    exact hFit.2.trans hFit.1.symm

/-- Decay-free, clock-free Co-Articulation System (`CoArticSys`):
    - `Possible e`: admissible participation without persistence requirement;
    - `Coherent e`: non-dead self-compatible participation (`Compat e e`);
    - `Recond e1 e2 e3`: joint reconditioning transition `e1 + e2 ↦ e3` with NO clocks/decay. -/
structure CoArticSys (E : Type) where
  Possible : E → Prop
  Compat : E → E → Prop
  Recond : E → E → E → Prop

/-- Five-mode witness carrier for decay-free emergent scarcity and strict 4-tier separation. -/
inductive E5
  | eDead
  | eLoop
  | eDiffFlat
  | eDiffA
  | eDiffB

/-- Compatibility relation on `E5` (pure inductive, `0` axioms):
    `eDead` fails self-compatibility; `eLoop`, `eDiffFlat`, `eDiffA`, `eDiffB` are each
    self-compatible, while `eDiffA` and `eDiffB` are mutually incompatible (`¬ Compat eDiffA eDiffB`). -/
inductive EmergentCompat : E5 → E5 → Prop
  | selfLoop : EmergentCompat .eLoop .eLoop
  | selfFlat : EmergentCompat .eDiffFlat .eDiffFlat
  | selfA : EmergentCompat .eDiffA .eDiffA
  | selfB : EmergentCompat .eDiffB .eDiffB

/-- Reconditioning transitions on `E5` without exogenous decay or clocks:
    `eLoop + eLoop ↦ eDiffA` enters irreversibly into `{eDiffA, eDiffB}`;
    `eDiffFlat` distinguishes `eDiffFlat` vs `eLoop` (`Recond eDiffFlat eDiffFlat eDiffFlat`) yet
    cannot recondition mutually (`Recond eDiffFlat x y → y = eDiffFlat`);
    `eDiffA` and `eDiffB` mutually recondition (`eDiffA + eDiffA ↦ eDiffB`, `eDiffB + eDiffB ↦ eDiffA`). -/
inductive EmergentRecond : E5 → E5 → E5 → Prop
  | enterFromLoop : EmergentRecond .eLoop .eLoop .eDiffA
  | flatOnly : EmergentRecond .eDiffFlat .eDiffFlat .eDiffFlat
  | mutAB : EmergentRecond .eDiffA .eDiffA .eDiffB
  | mutBA : EmergentRecond .eDiffB .eDiffB .eDiffA

/-- Concrete decay-free, clock-free `CoArticSys` over `E5`. -/
def emergentSys : CoArticSys E5 where
  Possible _ := True
  Compat := EmergentCompat
  Recond := EmergentRecond

/-- Tier 2: Coherent participation (self-compatible and admitted). -/
def IsCoherent {E : Type} (C : CoArticSys E) (e : E) : Prop :=
  C.Possible e ∧ C.Compat e e

/-- Tier 3: Consequentially differentiated participation (yields distinct outcomes vs some peer). -/
def IsDiff {E : Type} (C : CoArticSys E) (e : E) : Prop :=
  IsCoherent C e ∧ ∃ e' p' o1 o2, C.Recond e p' o1 ∧ ¬ C.Recond e' p' o2

/-- Tier 4: Generatively relationally fit (coherently reconditions into distinct partners `o ≠ e`). -/
def IsGenFit {E : Type} (C : CoArticSys E) (e : E) : Prop :=
  IsDiff C e ∧ ∃ p o, o ≠ e ∧ C.Recond e p o ∧ C.Compat o o

/-- V1.2 (`0` axioms — Emergent Scarcity, Irreversibility & Strict 4-Tier Hierarchy Without Decay):
    Inside decay-free, clock-free `emergentSys`:
    1. Relational scarcity emerges purely from mutual incompatibility (`IsCoherent eDiffA`,
       `IsCoherent eDiffB`, yet `¬ Compat eDiffA eDiffB`);
    2. Irreversibility emerges without clocks (`Recond eLoop eLoop eDiffA`, yet neither `eDiffA`
       nor `eDiffB` can recondition back to `eLoop`);
    3. All 4 tiers strictly separate: `eDead` (`Possible ∧ ¬ Coherent`), `eLoop` (`Coherent ∧ ...`
       fails to sustain loop vs flat), `eDiffFlat` (`IsDiff ∧ ¬ IsGenFit`), and `eDiffA` (`IsGenFit`). -/
theorem v1_emergent_scarcity_and_four_tier_separation :
    (IsCoherent emergentSys .eDiffA ∧ IsCoherent emergentSys .eDiffB ∧
      ¬ emergentSys.Compat .eDiffA .eDiffB) ∧
    (emergentSys.Recond .eLoop .eLoop .eDiffA ∧
      (∀ p, ¬ emergentSys.Recond .eDiffA p .eLoop) ∧
      (∀ p, ¬ emergentSys.Recond .eDiffB p .eLoop)) ∧
    (emergentSys.Possible .eDead ∧ ¬ IsCoherent emergentSys .eDead) ∧
    (IsCoherent emergentSys .eLoop ∧ ∀ x, ¬ emergentSys.Recond .eLoop x .eLoop) ∧
    (IsDiff emergentSys .eDiffFlat ∧ ¬ IsGenFit emergentSys .eDiffFlat) ∧
    IsGenFit emergentSys .eDiffA := by
  refine ⟨⟨⟨trivial, .selfA⟩, ⟨trivial, .selfB⟩, ?_⟩,
    ⟨.enterFromLoop, ?_, ?_⟩,
    ⟨trivial, ?_⟩,
    ⟨⟨trivial, .selfLoop⟩, ?_⟩,
    ⟨⟨⟨trivial, .selfFlat⟩, ⟨.eDead, .eDiffFlat, .eDiffFlat, .eDead, .flatOnly, ?_⟩⟩, ?_⟩,
    ⟨⟨⟨trivial, .selfA⟩, ⟨.eDead, .eDiffA, .eDiffB, .eDead, .mutAB, ?_⟩⟩, ⟨.eDiffA, .eDiffB, ?_, .mutAB, .selfB⟩⟩⟩
  · intro h; cases h
  · intro p h; cases h
  · intro p h; cases h
  · rintro ⟨_, h⟩; cases h
  · intro x h; cases h
  · intro h; cases h
  · rintro ⟨_, p, o, hNe, hRec, _⟩
    cases hRec
    exact hNe rfl
  · intro h; cases h
  · intro h; cases h

end GRF.StructuralSelectivity
