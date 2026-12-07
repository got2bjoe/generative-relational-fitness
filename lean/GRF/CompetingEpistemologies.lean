/-
  GRF/CompetingEpistemologies.lean

  Phase T2 — Constructive Epistemological Adversarial Audit:
  Competing-Epistemology Formulations of GRF World (Worlds A–D as non-exhaustive
  investigative starting points) and Cross-Epistemology Blind-Spot Theorems
  (Counterexamples CE35–CE36).

  Notice: Phase T fills the S -> U designation gap while executed chronologically
  after Phase U so it audits the full Phases A–S + U program.

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. Counterexample CE35 (`t2_ce35_sequential_state_world_flattens_true_concurrency`, `0` axioms):
       World A (`diamondA : GRFSpace (Fin 4) Bool`) flattens parallel co-occurrence
       (`parEvents`) and mutually exclusive racing (`raceEvents`) onto identical
       sequential interleaving paths, missing true concurrency distinctions in World B (`EventWorld`).
    2. Counterexample CE36 (`t2_ce36_exclusion_world_blind_to_path_turnover`, `0` axioms):
       Every World C (`ExclusionWorld D`) survivability predicate is universally
       `Hereditary` (closed under taking subsets), whereas Phase U's synergistic
       co-catalysis (`synergySys` on `{0, 2}`) fails subset closure on `{0}`—proving NO
       `ExclusionWorld (Fin 4)` can encode `IsActiveOrg synergySys`.
    3. `t2_process_world_recovers_identities_without_states` (`0` axioms):
       World D (`ProcessWorld P` with partial `comp : P → P → Option P`) constitutes
       stable operational roles (`comp e e = some e`) without primitive state nouns AND
       exhibits `nonAssocPW` where associativity fails (`some 0 ≠ some 1`), showing
       associativity in Phase M1 was an optional epistemological premise.
    4. `t2_world_comparison_non_collapse_theorem` (`0` axioms):
       Consolidates the mutual irreducibility across Worlds A, B, C, and D cleanly.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.DissipativeCatalysis

namespace GRF.CompetingEpistemologies

open GRF.GRFWorldCore
open GRF.DissipativeCatalysis

/-- World B (Occurrence-Only / Zero-State Event World): no primitive snapshot
    states—only causal enabling `Causes` and symmetric mutual exclusion `Conflict`.
    One non-exhaustive investigative starting point alongside Worlds A, C, D, E. -/
structure EventWorld (E : Type) where
  Causes : E → E → Prop
  Conflict : E → E → Prop

/-- A history `H : E → Prop` is consistent in an `EventWorld` iff it contains no
    conflicting events and includes all causal prerequisites of its occurrences. -/
def IsHistory {E : Type} (EW : EventWorld E) (H : E → Prop) : Prop :=
  (∀ e1 e2, H e1 → H e2 → ¬ EW.Conflict e1 e2) ∧
  (∀ e1 e2, H e2 → EW.Causes e1 e2 → H e1)

/-- Two distinct occurrences are genuinely concurrent iff neither causes nor excludes the other. -/
def Concurrent {E : Type} (EW : EventWorld E) (e1 e2 : E) : Prop :=
  ¬ EW.Causes e1 e2 ∧ ¬ EW.Causes e2 e1 ∧ ¬ EW.Conflict e1 e2

/-- Independent concurrent occurrences (`false`, `true`): zero causation, zero conflict. -/
def parEvents : EventWorld Bool where
  Causes _ _ := False
  Conflict _ _ := False

/-- Mutually exclusive racing occurrences (`false`, `true`): share singleton histories, forbid union. -/
def raceEvents : EventWorld Bool where
  Causes _ _ := False
  Conflict u v := u ≠ v

/-- World A sequential interleaving diamond on `Fin 4`: `0 --false--> 1 --true--> 3`
    and `0 --true--> 2 --false--> 3`. -/
def diamondA : GRFSpace (Fin 4) Bool where
  Fit w p w' :=
    (w.val = 0 ∧ p = false ∧ w'.val = 1) ∨
    (w.val = 0 ∧ p = true ∧ w'.val = 2) ∨
    (w.val = 1 ∧ p = true ∧ w'.val = 3) ∨
    (w.val = 2 ∧ p = false ∧ w'.val = 3)

/-- Counterexample CE35 (`0` axioms — State-Transition Interleaving Flattens True Concurrency):
    Sequential diamond `diamondA` supports interleaving paths `(false ; true)` and `(true ; false)`
    to `3`, erasing whether events genuinely co-occur (`parEvents`) or mutually exclude
    (`raceEvents`), while both event worlds still agree on all singletons `{false}` and `{true}`. -/
theorem t2_ce35_sequential_state_world_flattens_true_concurrency :
    (diamondA.Fit ⟨0, by decide⟩ false ⟨1, by decide⟩ ∧
     diamondA.Fit ⟨1, by decide⟩ true ⟨3, by decide⟩ ∧
     diamondA.Fit ⟨0, by decide⟩ true ⟨2, by decide⟩ ∧
     diamondA.Fit ⟨2, by decide⟩ false ⟨3, by decide⟩) ∧
    (IsHistory parEvents (fun _ => True) ∧ Concurrent parEvents false true) ∧
    (¬ IsHistory raceEvents (fun _ => True) ∧ ¬ Concurrent raceEvents false true) ∧
    (IsHistory raceEvents (fun b => b = false) ∧ IsHistory raceEvents (fun b => b = true)) := by
  refine ⟨⟨Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
           Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩,
          ⟨⟨fun _ _ _ _ h => h, fun _ _ _ h => False.elim h⟩, ⟨fun h => h, fun h => h, fun h => h⟩⟩,
          ⟨?_, ?_⟩, ⟨⟨?_, fun _ _ _ h => False.elim h⟩, ⟨?_, fun _ _ _ h => False.elim h⟩⟩⟩
  · rintro ⟨hNoConf, _⟩
    exact hNoConf false true trivial trivial Bool.noConfusion
  · rintro ⟨_, _, hNoConf⟩
    exact hNoConf Bool.noConfusion
  · intro e1 e2 he1 he2 hNe
    rw [he1, he2] at hNe
    exact hNe rfl
  · intro e1 e2 he1 he2 hNe
    rw [he1, he2] at hNe
    exact hNe rfl

/-- World C (Exclusion-First / Boundary-Only World): no objects or transitions—only
    forbidden binary co-articulations `Forbids`. Possibilities are whatever survives exclusion. -/
structure ExclusionWorld (D : Type) where
  Forbids : D → D → Prop

/-- A selection `S : D → Prop` survives exclusion iff no two members mutually forbid. -/
def Survives {D : Type} (XW : ExclusionWorld D) (S : D → Prop) : Prop :=
  ∀ x y, S x → S y → ¬ XW.Forbids x y

/-- Downward subset-closure (heredity) predicate over selections on `D`. -/
def Hereditary {D : Type} (P : (D → Prop) → Prop) : Prop :=
  ∀ S T : D → Prop, (∀ x, T x → S x) → P S → P T

/-- Every `ExclusionWorld` survivability predicate is unconditionally `Hereditary`. -/
theorem exclusion_world_always_hereditary {D : Type} (XW : ExclusionWorld D) :
    Hereditary (Survives XW) := by
  intro S T hSub hSurv x y hx hy
  exact hSurv x y (hSub x hx) (hSub y hy)

/-- Counterexample CE36 (`0` axioms — Exclusion-First Worlds Cannot Capture Co-Catalytic Synergy):
    Because every binary `ExclusionWorld` is unconditionally `Hereditary` (`S` survives → all
    subsets `T ⊆ S` survive), NO `ExclusionWorld (Fin 4)` can characterize Phase U's
    `synergySys` (`{0, 2}` is active while its subset `{0}` fails self-maintenance). -/
theorem t2_ce36_exclusion_world_blind_to_path_turnover :
    (∀ {D : Type} (XW : ExclusionWorld D), Hereditary (Survives XW)) ∧
    ¬ Hereditary (IsActiveOrg synergySys) ∧
    ¬ ∃ XW : ExclusionWorld (Fin 4),
        ∀ S : Fin 4 → Prop, Survives XW S ↔ IsActiveOrg synergySys S := by
  have hNotH : ¬ Hereditary (IsActiveOrg synergySys) := by
    intro hH
    have hPair : IsActiveOrg synergySys (fun r => r.val = 0 ∨ r.val = 2) :=
      u1_ce31_compositional_catalysis_vs_poisoning_duality.1.2.2
    have hSing : IsActiveOrg synergySys (fun r => r.val = 0) :=
      hH _ _ (fun _ hx => Or.inl hx) hPair
    rcases hSing.1 ⟨0, by decide⟩ rfl with ⟨_, hA2⟩ | ⟨hc, _⟩
    · exact absurd hA2 (by decide)
    · exact absurd hc (by decide)
  refine ⟨fun XW => exclusion_world_always_hereditary XW, hNotH, ?_⟩
  rintro ⟨XW, hEq⟩
  apply hNotH
  intro S T hSub hS
  exact (hEq T).mp (exclusion_world_always_hereditary XW S T hSub ((hEq S).mpr hS))

/-- World D (Process/Operation-Only World): no static configurations `W`—only
    composable participations with partial composition `comp : P → P → Option P`. -/
structure ProcessWorld (P : Type) where
  comp : P → P → Option P

/-- Self-stabilizing operational identity role in a `ProcessWorld` (`e ∘ e = some e`). -/
def IsStableRole {P : Type} (PW : ProcessWorld P) (e : P) : Prop :=
  PW.comp e e = some e

/-- Non-associative partial process world over `Fin 3`:
    `0 ∘ 0 = some 0` (stable identity), `1 ∘ 1 = some 2`, `2 ∘ 1 = some 0`, `1 ∘ 2 = some 1`. -/
def nonAssocPW : ProcessWorld (Fin 3) where
  comp p q :=
    if p.val = 0 ∧ q.val = 0 then some ⟨0, by decide⟩
    else if p.val = 1 ∧ q.val = 1 then some ⟨2, by decide⟩
    else if p.val = 2 ∧ q.val = 1 then some ⟨0, by decide⟩
    else if p.val = 1 ∧ q.val = 2 then some ⟨1, by decide⟩
    else none

/-- T2.1 (`0` axioms — State-Free Process Identities & Optionality of Associativity):
    In `nonAssocPW`, `0` emerges as a stabilized operational identity (`0 ∘ 0 = some 0`)
    without primitive state nouns, `1` fails stability (`1 ∘ 1 ≠ some 1`), and
    `(1 ∘ 1) ∘ 1 = some 0 ≠ some 1 = 1 ∘ (1 ∘ 1)` proves associativity (assumed in
    Phase M1's `ParticipationSemigroup`) is an optional rather than forced premise. -/
theorem t2_process_world_recovers_identities_without_states :
    IsStableRole nonAssocPW ⟨0, by decide⟩ ∧
    ¬ IsStableRole nonAssocPW ⟨1, by decide⟩ ∧
    (nonAssocPW.comp ⟨1, by decide⟩ ⟨1, by decide⟩).bind
      (fun x => nonAssocPW.comp x ⟨1, by decide⟩) = some ⟨0, by decide⟩ ∧
    (nonAssocPW.comp ⟨1, by decide⟩ ⟨1, by decide⟩).bind
      (fun y => nonAssocPW.comp ⟨1, by decide⟩ y) = some ⟨1, by decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [IsStableRole, nonAssocPW]
  · simp [IsStableRole, nonAssocPW]
  · simp [nonAssocPW, Option.bind]
  · simp [nonAssocPW, Option.bind]

/-- T2.2 (`0` axioms — Joint Irreducibility Summary Across Worlds B, C, and D):
    Collects the constructive blind-spot separations showing Worlds A–D yield genuinely
    different structural expressive power rather than trivial notational copies. -/
theorem t2_world_comparison_non_collapse_theorem :
    (IsHistory parEvents (fun _ => True) ∧ ¬ IsHistory raceEvents (fun _ => True)) ∧
    ¬ Hereditary (IsActiveOrg synergySys) ∧
    (∀ {D : Type} (XW : ExclusionWorld D), Hereditary (Survives XW)) ∧
    (IsStableRole nonAssocPW ⟨0, by decide⟩ ∧ ¬ IsStableRole nonAssocPW ⟨1, by decide⟩) :=
  ⟨⟨t2_ce35_sequential_state_world_flattens_true_concurrency.2.1.1,
    t2_ce35_sequential_state_world_flattens_true_concurrency.2.2.1.1⟩,
   t2_ce36_exclusion_world_blind_to_path_turnover.2.1,
   t2_ce36_exclusion_world_blind_to_path_turnover.1,
   ⟨t2_process_world_recovers_identities_without_states.1,
    t2_process_world_recovers_identities_without_states.2.1⟩⟩

end GRF.CompetingEpistemologies
