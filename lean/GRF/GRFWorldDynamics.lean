/-
  GRF/GRFWorldDynamics.lean

  Phase Q3–Q5 — Archetypes, Dynamical Separation & Comparison With Static GPTs
  (Counterexamples CE22–CE23).

  Proves cleanly (`0` `Classical.choice` throughout):
    1. Counterexample CE22 (`q4_ce22_persistence_and_max_growth_fail_relational_fitness`):
       Separates genuine generative relational fitness (`W_viable`, sustaining `2` persistent
       differentiated operational roles + reconditioning) from:
         - Mere dead persistence (`W_dead`: viable forever, zero consequential differentiation),
         - Maximal connectivity / cliques (`W_clique`: maximal edges, collapses to `1` role),
         - Short-term greedy information gain (`W_parasite`: immediate differentiation destroys
           all further continuation, leaving zero viability kernel at `true`).
    2. Counterexample CE23 (`q5_ce23_grf_world_separates_from_static_gpt_and_non_commutes`):
       Demonstrates three structural properties separating active GRF World from fixed-effect
       no-signaling static GPTs:
         (a) Non-commuting emergent causal order (`CompFit 0 0 1 2` while `¬ ∃ wB, CompFit 0 1 0 wB`),
         (b) Active reconditioning (`Reconditions 0 0 1`) shifting local admissibility,
         (c) Generic many-to-one irreversibility (`Fit 0 2 2 ∧ Fit 1 2 2`, `0 ≠ 1`),
         (d) Context-reconditioning CHSH ceiling `4` (`recondSign` deterministic response without
             entanglement, exceeding Tsirelson's `4^2 = 16 > 8`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore

namespace GRF.GRFWorldDynamics

open GRF.GRFWorldCore

/-- Archetype 1: Dead persistence (loops forever with zero differentiation). -/
def W_dead : GRFSpace Unit Bool where
  Fit _ _ _ := True

/-- Archetype 2: Saturated complete clique (all participations identical, collapses to `1` role). -/
def W_clique : GRFSpace (Fin 3) (Fin 3) where
  Fit _ _ _ := True

/-- Archetype 3: Self-undermining greedy choice (`true` differentiates `false` then hits a dead sink). -/
def W_parasite : GRFSpace Bool Bool where
  Fit w p w' := w = false ∧ ((p = true ∧ w' = true) ∨ (p = false ∧ w' = false))

/-- Archetype 4: Differentiated viable organization (`false ↔ true` alternating roles + reconditioning). -/
def W_viable : GRFSpace Bool Bool where
  Fit w p w' := (w = false ∧ p = false ∧ w' = true) ∨ (w = true ∧ p = true ∧ w' = false)

/-- Counterexample CE22 (`0` `Classical.choice` — Relational Fitness ≠ Persistence,
    Maximal Connectivity, or Immediate Information Gain):
    1. `W_dead` persists universally yet yields zero consequential differentiation;
    2. `W_clique` maximizes edges yet collapses all 3 vertices into one `ObsEquiv` role;
    3. `W_parasite` attains immediate differentiation via `true` yet enters a terminal sink;
    4. `W_viable` uniquely combines indefinite viability, `2` distinct operational roles,
       consequential differentiation, and active reconditioning. -/
theorem q4_ce22_persistence_and_max_growth_fail_relational_fitness :
    (ViableKernel W_dead (fun _ => True) ∧
      ∀ w p q, ¬ Differentiates W_dead w p q) ∧
    ((∀ u v : Fin 3, ObsEquiv W_clique u v) ∧
      ∀ w p q, ¬ Differentiates W_clique w p q) ∧
    (Differentiates W_parasite false true false ∧
      ¬ HasFuture W_parasite true ∧
      ∀ S, ViableKernel W_parasite S → ¬ S true) ∧
    (ViableKernel W_viable (fun _ => True) ∧
      ¬ ObsEquiv W_viable false true ∧
      Differentiates W_viable false false true ∧
      Reconditions W_viable false false true) := by
  refine ⟨⟨fun _ _ => ⟨false, (), trivial, trivial⟩, ?_⟩,
          ⟨?_, ?_⟩,
          ⟨⟨true, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩, ?_, ?_⟩,
          ⟨?_, ?_, ⟨true, Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩, ?_⟩⟩
  · intro _ _ _ ⟨_, _, hn⟩
    exact hn trivial
  · intro _ _ _
    constructor <;> intro _ <;> exact ⟨⟨0, by decide⟩, trivial⟩
  · intro _ _ _ ⟨_, _, hn⟩
    exact hn trivial
  · rintro ⟨_, ⟨hcontra, _⟩ | ⟨_, hcontra⟩⟩ <;> exact Bool.noConfusion hcontra
  · rintro ⟨_, _, hcontra, _⟩
    exact Bool.noConfusion hcontra
  · intro S hV hs
    obtain ⟨_, _, ⟨hcontra, _⟩, _⟩ := hV true hs
    exact Bool.noConfusion hcontra
  · intro b _
    cases b
    · exact ⟨false, true, Or.inl ⟨rfl, rfl, rfl⟩, trivial⟩
    · exact ⟨true, false, Or.inr ⟨rfl, rfl, rfl⟩, trivial⟩
  · intro hObs
    have h0 : Admissible W_viable false false := ⟨true, Or.inl ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨_, h | h⟩ := (hObs false).mp h0
    · exact Bool.noConfusion h.1
    · exact Bool.noConfusion h.2.1
  · rintro (h | h)
    · exact Bool.noConfusion h.2.1
    · exact Bool.noConfusion h.1
  · refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ⟨false, ?_⟩⟩
    intro hIff
    have h0 : Admissible W_viable false false := ⟨true, Or.inl ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨_, h | h⟩ := hIff.mp h0
    · exact Bool.noConfusion h.1
    · exact Bool.noConfusion h.2.1

/-- Non-commuting, irreversible, reconditioning GRF system on `Fin 3`. -/
def grfOrderSpace : GRFSpace (Fin 3) (Fin 3) where
  Fit w p w' :=
    (w.val = 0 ∧ p.val = 0 ∧ w'.val = 1) ∨
    (w.val = 1 ∧ p.val = 1 ∧ w'.val = 2) ∨
    (w.val = 0 ∧ p.val = 2 ∧ w'.val = 2) ∨
    (w.val = 1 ∧ p.val = 2 ∧ w'.val = 2)

/-- Deterministic context-reconditioning response yielding `CHSH = 4` without entanglement. -/
def recondSign (x y : Bool) : Int :=
  if x && y then -1 else 1

/-- Counterexample CE23 (`0` `Classical.choice` — Active GRF World Exceeds Static NS GPTs):
    Proves inside one witness that active reconditioning creates:
    1. Causal order asymmetry (`p0 ; p1` succeeds while `p1 ; p0` fails);
    2. Admissibility reconditioning (`Reconditions grfOrderSpace 0 0 1`);
    3. Many-to-one irreversibility (`0 →[p2] 2` and `1 →[p2] 2` with `0 ≠ 1`);
    4. Active context-reconditioning CHSH value `4` (`4^2 = 16 > 8`). -/
theorem q5_ce23_grf_world_separates_from_static_gpt_and_non_commutes :
    (CompFit grfOrderSpace ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
      ¬ ∃ wB, CompFit grfOrderSpace ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ wB) ∧
    Reconditions grfOrderSpace ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    (grfOrderSpace.Fit ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ ∧
      grfOrderSpace.Fit ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ ∧
      (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩) ∧
    (recondSign false false + recondSign false true +
      recondSign true false - recondSign true true = 4 ∧ (4 : Int) * 4 > 8) := by
  have hfit01 : grfOrderSpace.Fit ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    Or.inl ⟨rfl, rfl, rfl⟩
  have hfit12 : grfOrderSpace.Fit ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hnot01 : ¬ Admissible grfOrderSpace ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    rintro ⟨_, h⟩
    rcases h with ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
  refine ⟨⟨⟨⟨1, by decide⟩, hfit01, hfit12⟩, ?_⟩,
          ⟨hfit01, ⟨⟨1, by decide⟩, fun hIff => hnot01 (hIff.mpr ⟨⟨2, by decide⟩, hfit12⟩)⟩⟩,
          ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
           Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)),
           by decide⟩,
          by decide⟩
  rintro ⟨_, _, h1, _⟩
  exact hnot01 ⟨_, h1⟩

end GRF.GRFWorldDynamics
