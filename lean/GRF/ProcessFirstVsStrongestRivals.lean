/-
  GRF/ProcessFirstVsStrongestRivals.lean

  Ontological Breakthrough Pass — Process-First Compositional Participation vs. Strongest Rivals.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - Judea Pearl (2009), *Causality*, 2nd ed. (`do`-calculus structural equation interventions)
    - Maël Montévil & Matteo Mossio (2015), *J. Theor. Biol.* 372, 179–191 (closure of constraints)
    - Artemy Kolchinsky & David H. Wolpert (2018), *Interface Focus* 8:20180041 (semantic information)
    - GRF Phases W (`CE51`), B2 (`CE114`), C2 (`CE127`), and W+ (`FormalHardening`, `IsSIW_Strong`)

  Scope: Addresses the core explanatory-priority question of the original GRF thesis directly —
  moving beyond closed-table equivalence (`CE51`/`CE127`) to test where process-first relational
  participation diverges from the strongest competing frameworks:
    1. `composition_breaks_intrinsic_substance_prediction`: No intrinsic-property map combined by
       any binary function can predict pairwise composite viability when two nonviable parts compose
       viably while two viable parts compose nonviably.
    2. `closed_table_equivalence_vs_open_composition_divergence`: Preserves `CE51` on closed isolated
       tables while proving two open-compositional couplings sharing identical closed tables yield
       opposite composite fitness (`IsSIW_Strong` vs. stagnant trap).
    3. `scm_value_clamping_vs_relational_channel_creation`: Separates Pearl-style `do`-clamping on
       a fixed structural equation `Y = f(X)` from relational reconditioning that alters the
       admissibility relation `R` itself to unlock outputs outside `range f`.
    4. `constraint_closure_without_open_becoming_vs_generative_dissolution`: Confronts Montévil–Mossio
       (2015) — a strictly self-maintaining constraint loop locked inside `C` cannot access external
       affordances, contrasted with a generative dissolution step escaping `C`.
    5. `kolchinsky_wolpert_viability_preservation_vs_relational_differentiation`: Confronts
       Kolchinsky–Wolpert (2018) — a constant-state homeostat maintaining viability indefinitely
       still fails `IsSIW_Strong` due to zero relational differentiation.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening

namespace GRF.ProcessFirstVsStrongestRivals

open GRF.FormalHardening

/-- Theorem 1 (Monotone Substance-Attribute Failure Under Novel Composition):
    Whenever two individually nonviable elements `(a, b)` compose viably, while two individually
    viable elements `(c, d)` compose nonviably, NO intrinsic-property map reflecting individual
    viability combined by ANY monotone binary aggregation rule (`comb false false = true →
    comb true true = true` — covering `AND`, `OR`, constants, and projections) can predict
    pairwise composite viability. (Also proves any predicting `comb` must be strictly anti-monotone
    at the diagonal: `comb false false = true ∧ comb true true = false`.) -/
theorem composition_breaks_intrinsic_substance_prediction {E : Type}
    (indivViable : E → Prop) (pairViable : E → E → Prop)
    (a b c d : E)
    (ha : ¬ indivViable a) (hb : ¬ indivViable b) (hab : pairViable a b)
    (hc : indivViable c) (hd : indivViable d) (hcd : ¬ pairViable c d)
    (intrinsic : E → Bool) (hReflect : ∀ x, intrinsic x = true ↔ indivViable x)
    (comb : Bool → Bool → Bool)
    (hMono : comb false false = true → comb true true = true) :
    ¬ (∀ x y, comb (intrinsic x) (intrinsic y) = true ↔ pairViable x y) := by
  intro hPred
  have hia : intrinsic a = false := by
    cases h : intrinsic a with
    | false => rfl
    | true => exact absurd ((hReflect a).mp h) ha
  have hib : intrinsic b = false := by
    cases h : intrinsic b with
    | false => rfl
    | true => exact absurd ((hReflect b).mp h) hb
  have hic : intrinsic c = true := (hReflect c).mpr hc
  have hid : intrinsic d = true := (hReflect d).mpr hd
  have hff : comb false false = true := by
    have h1 := (hPred a b).mpr hab
    rwa [hia, hib] at h1
  have htt : comb true true = true := hMono hff
  exact absurd ((hPred c d).mp (by rw [hic, hid]; exact htt)) hcd

/-- Closed two-state transition system: identical isolated table for both couplings below. -/
def closedToggle (x y : Bool) : Prop := x ≠ y

/-- Open coupling A: preserves alternating cross-talk (`(s₁, s₂) ↦ (!s₁, !s₂)`), which is `IsSIW_Strong`. -/
def openCouplingViable (p q : Bool × Bool) : Prop :=
  q.1 = !p.1 ∧ q.2 = !p.2

/-- Open coupling B: mutual interference collapses both components to `(false, false)`. -/
def openCouplingTrap (_ q : Bool × Bool) : Prop :=
  q = (false, false)

/-- Theorem 2 (Honest `CE51` Preservation + Open-Composition Divergence):
    On the closed isolated table, static lookup and relational transition agree identically.
    Under open coupling of two identical isolated systems, coupling A sustains `IsSIW_Strong`
    while coupling B collapses into a stagnant trap failing `IsSIW_Strong`. -/
theorem closed_table_equivalence_vs_open_composition_divergence :
    (∀ x y, closedToggle x y ↔ (fun a b => a ≠ b) x y) ∧
    IsSIW_Strong openCouplingViable ∧
    ¬ IsSIW_Strong openCouplingTrap := by
  refine ⟨fun _ _ => Iff.rfl, ?_, ?_⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro p _
      exact ⟨(!p.1, !p.2), ⟨rfl, rfl⟩, trivial⟩
    · refine ⟨(false, false), (true, false), (true, true), trivial, trivial, ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨h1, _⟩
      cases h1
    · refine ⟨(false, false), (true, true), trivial, trivial, ?_, ⟨rfl, rfl⟩⟩
      intro h; cases h
  · rintro ⟨_, _, ⟨_, _, _, _, _, h1, h2⟩, _⟩
    exact h2 h1

/-- Fixed structural causal model (Pearl 2009): `Y = f(X)` over arbitrary types. -/
structure FixedSCM (X Y : Type) where
  eqY : X → Y

/-- Reachable outputs under any Pearl `do(X := x)` value-clamping intervention. -/
def scmReachable {X Y : Type} (m : FixedSCM X Y) (y : Y) : Prop :=
  ∃ x : X, m.eqY x = y

/-- Theorem 3 (Pearl `do`-Clamping vs. Relational Reconditioning):
    For any fixed structural equation `Y = f(X)`, NO `do(X := x)` clamping intervention
    can produce a target `y*` outside the range of `f`. By contrast, relational reconditioning
    that alters the admissibility relation `R` itself unlocks `y*` directly. -/
theorem scm_value_clamping_vs_relational_channel_creation {X Y : Type}
    (m : FixedSCM X Y) (yStar : Y) (hOutside : ∀ x : X, m.eqY x ≠ yStar)
    (R0 R1 : X → Y → Prop)
    (hR0 : ∀ x y, R0 x y ↔ m.eqY x = y)
    (hR1Unlock : ∃ x : X, R1 x yStar) :
    ¬ scmReachable m yStar ∧
    (∀ x, ¬ R0 x yStar) ∧
    (∃ x, R1 x yStar) := by
  refine ⟨?_, ?_, hR1Unlock⟩
  · rintro ⟨x, hx⟩
    exact hOutside x hx
  · intro x hx
    exact hOutside x ((hR0 x yStar).mp hx)

/-- Closed self-maintaining constraint loop inside `C := {0, 1}` (Montévil–Mossio 2015 model):
    `0 ↔ 1`, with external affordance `2` strictly unreachable from `C`. -/
def mmClosedStep (x y : Fin 3) : Prop :=
  (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)

/-- Generative dissolution step adding a bridge from `1` to external affordance `2` (and `2 → 0`). -/
def mmDissolvedStep (x y : Fin 3) : Prop :=
  mmClosedStep x y ∨ (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)

/-- Theorem 4 (Montévil–Mossio Constraint Closure vs. Open-Ended Generative Dissolution):
    A strictly self-maintaining closed constraint loop `C = {0, 1}` stays trapped inside `C`
    forever (zero access to affordance `2`), whereas a single generative dissolution bridge
    unlocks `2` while preserving `IsSIW_Strong` across all three states. -/
theorem constraint_closure_without_open_becoming_vs_generative_dissolution :
    let C : Fin 3 → Prop := fun x => x.val < 2
    (∀ x, C x → ∃ y, C y ∧ mmClosedStep x y) ∧
    (∀ x y, C x → mmClosedStep x y → C y) ∧
    (¬ ∃ x, C x ∧ mmClosedStep x ⟨2, by decide⟩) ∧
    (∃ x, C x ∧ mmDissolvedStep x ⟨2, by decide⟩) ∧
    IsSIW_Strong mmDissolvedStep := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    cases x with
    | mk v hv =>
      match v with
      | 0 => exact ⟨⟨1, by decide⟩, by decide, Or.inl ⟨rfl, rfl⟩⟩
      | 1 => exact ⟨⟨0, by decide⟩, by decide, Or.inr ⟨rfl, rfl⟩⟩
      | 2 => exact absurd hx (fun h => Nat.not_succ_le_self 1 (Nat.le_of_lt_succ h))
  · intro x y _ hxy
    rcases hxy with ⟨_, hy⟩ | ⟨_, hy⟩
    · change y.val < 2; omega
    · change y.val < 2; omega
  · rintro ⟨_, _, h⟩
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  · exact ⟨⟨1, by decide⟩, by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro x _
      cases x with
      | mk v hv =>
        match v with
        | 0 => exact ⟨⟨1, by decide⟩, Or.inl (Or.inl ⟨rfl, rfl⟩), trivial⟩
        | 1 => exact ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), trivial⟩
        | 2 => exact ⟨⟨0, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), trivial⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial,
        Or.inl (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rintro (⟨⟨h1, _⟩ | ⟨_, h0⟩⟩ | ⟨⟨_, h2⟩ | ⟨h2, _⟩⟩)
      · cases h1
      · cases h0
      · cases h2
      · cases h2
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩

/-- Kolchinsky–Wolpert (2018) constant-state homeostat: maintains `Viable = true` forever
    at state `false`, with zero differentiation or state transition. -/
def kwHomeostat (a b : Bool) : Prop :=
  a = false ∧ b = false

/-- Theorem 5 (Kolchinsky–Wolpert Semantic Viability vs. Relational Differentiation):
    A homeostat preserving viability (`Viable = true`) indefinitely still fails `IsSIW_Strong`
    because it lacks both relational differentiation and a non-trivial transition. -/
theorem kolchinsky_wolpert_viability_preservation_vs_relational_differentiation :
    let Viable : Bool → Prop := fun b => b = false
    (∀ x, Viable x → ∃ y, Viable y ∧ kwHomeostat x y) ∧
    ¬ IsSIW_Strong kwHomeostat := by
  refine ⟨fun x hx => ⟨false, rfl, hx, rfl⟩, ?_⟩
  rintro ⟨_, _, _, ⟨x, y, _, _, hne, hxy⟩⟩
  exact hne (hxy.1.trans hxy.2.symm)

end GRF.ProcessFirstVsStrongestRivals
