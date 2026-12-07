/-
  GRF/GRFWorldCore.lean

  Phase Q1 — Minimal Foundation of GRF World.

  Defines GRF World from ONE primitive ternary incidence relation `Fit : W → P → W → Prop`
  connecting an enabling relational configuration `w : W`, a participation `p : P`, and a
  resulting configuration `w' : W`, without presupposing fixed objects, clocks, metrics,
  probabilities, or numerical fitness scores.

  Demonstrates constructively (`0` `Classical.choice` throughout) that the following emerge
  from `Fit` alone:
    1. Relationally constituted operational identities (`RoleQuot G`) determining admissibility
       (`q1_role_quot_induces_well_defined_admissibility`, `['propext', 'Quot.sound']`);
    2. Context-dependent admissibility (`Admissible`) and consequential differentiation (`Differentiates`);
    3. Compositional coherence (`CompFit`) and indefinite continuation (`ViableKernel` / `ReachN`);
    4. Exact Aubin-style viability lattice union closure (`q1_viable_kernel_union_closed`, `0` axioms);
    5. Unbounded non-terminating continuation (`q1_viable_kernel_implies_indefinite_continuation`, `0` axioms);
    6. Enlargement, restriction, and viability-boundary reconditioning (`q1_reconditioning_enlarges_restricts_and_sustains`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.GRFWorldCore

/-- Minimal GRF World structure: one primitive relational-compatibility & transition incidence. -/
structure GRFSpace (W P : Type) where
  Fit : W → P → W → Prop

/-- Context-dependent admissibility: participation `p` is admissible at configuration `w`. -/
def Admissible {W P : Type} (G : GRFSpace W P) (w : W) (p : P) : Prop :=
  ∃ w', G.Fit w p w'

/-- Capacity for at least one further relational participation from `w`. -/
def HasFuture {W P : Type} (G : GRFSpace W P) (w : W) : Prop :=
  ∃ p, Admissible G w p

/-- Operational equivalence of configurations via identical admissible participations. -/
def ObsEquiv {W P : Type} (G : GRFSpace W P) (u v : W) : Prop :=
  ∀ p, Admissible G u p ↔ Admissible G v p

/-- Relationally constituted operational identities (`ObsEquiv`-quotient). -/
def RoleQuot {W P : Type} (G : GRFSpace W P) : Type :=
  Quot (ObsEquiv G)

/-- Consequential differentiation: `p` realizes a transition `w → w'` that `q` does not. -/
def Differentiates {W P : Type} (G : GRFSpace W P) (w : W) (p q : P) : Prop :=
  ∃ w', G.Fit w p w' ∧ ¬ G.Fit w q w'

/-- Two-step compositional coherence of participations `p` then `q`. -/
def CompFit {W P : Type} (G : GRFSpace W P) (w : W) (p q : P) (w'' : W) : Prop :=
  ∃ w', G.Fit w p w' ∧ G.Fit w' q w''

/-- Participation `p` reconditions possibilities whenever transition `w → w'` alters admissibility. -/
def Reconditions {W P : Type} (G : GRFSpace W P) (w : W) (p : P) (w' : W) : Prop :=
  G.Fit w p w' ∧ ∃ q, ¬ (Admissible G w q ↔ Admissible G w' q)

/-- Viability kernel invariant: every configuration in `S` admits a continuing transition inside `S`. -/
def ViableKernel {W P : Type} (G : GRFSpace W P) (S : W → Prop) : Prop :=
  ∀ w, S w → ∃ p w', G.Fit w p w' ∧ S w'

/-- `n`-step compositional continuation inside `G`. -/
inductive ReachN {W P : Type} (G : GRFSpace W P) : Nat → W → W → Prop where
  | zero (w : W) : ReachN G 0 w w
  | succ {n : Nat} {w w' w'' : W} {p : P} :
      G.Fit w p w' → ReachN G n w' w'' → ReachN G (n + 1) w w''

/-- Relational fitness step: coherent transition staying inside viable `S` while making
    a genuine consequential difference against at least one alternative `q`. -/
def RelFitStep {W P : Type} (G : GRFSpace W P) (S : W → Prop) (w : W) (p : P) : Prop :=
  ∃ w', G.Fit w p w' ∧ S w' ∧ (∃ q, Differentiates G w p q)

/-- Q1.1 (`[propext, Quot.sound]`, `0` `Classical.choice`):
    Relationally constituted operational roles (`RoleQuot G`) support well-defined
    role-level admissibility without presupposing pre-given object labels. -/
theorem q1_role_quot_induces_well_defined_admissibility {W P : Type} (G : GRFSpace W P) :
    ∃ admQ : RoleQuot G → P → Prop,
      ∀ w p, admQ (Quot.mk (ObsEquiv G) w) p = Admissible G w p := by
  refine ⟨Quot.lift (fun w p => Admissible G w p) ?_, fun _ _ => rfl⟩
  intro u v huv
  funext p
  exact propext (huv p)

/-- Q1.2 (`0` axioms): Viability kernels are closed under union, providing the
    lattice closure supporting a maximal invariant viability kernel. -/
theorem q1_viable_kernel_union_closed {W P : Type} (G : GRFSpace W P)
    (S1 S2 : W → Prop) (h1 : ViableKernel G S1) (h2 : ViableKernel G S2) :
    ViableKernel G (fun w => S1 w ∨ S2 w) := by
  intro w hw
  rcases hw with hw1 | hw2
  · obtain ⟨p, w', hfit, hs'⟩ := h1 w hw1
    exact ⟨p, w', hfit, Or.inl hs'⟩
  · obtain ⟨p, w', hfit, hs'⟩ := h2 w hw2
    exact ⟨p, w', hfit, Or.inr hs'⟩

/-- Q1.3 (`0` axioms): Every configuration inside a viability kernel `S` admits an
    unbounded `n`-step coherent continuation remaining inside `S` for all `n : Nat`. -/
theorem q1_viable_kernel_implies_indefinite_continuation {W P : Type} (G : GRFSpace W P)
    (S : W → Prop) (hS : ViableKernel G S) :
    ∀ w, S w → ∀ n : Nat, ∃ w', ReachN G n w w' ∧ S w' := by
  intro w hw n
  induction n generalizing w with
  | zero => exact ⟨w, ReachN.zero w, hw⟩
  | succ k ih =>
    obtain ⟨p, w1, hfit, hw1⟩ := hS w hw
    obtain ⟨w2, hreach, hw2⟩ := ih w1 hw1
    exact ⟨w2, ReachN.succ hfit hreach, hw2⟩

/-- Minimal 3-configuration witnessing enlargement (`w0 →[p0] w1`), restriction
    (`w1 →[p2] w2`), and viability separation (`{w0, w1}` vs sink `w2`). -/
def coreDemo : GRFSpace (Fin 3) (Fin 3) where
  Fit w p w' :=
    (w.val = 0 ∧ p.val = 0 ∧ w'.val = 1) ∨
    (w.val = 1 ∧ p.val = 1 ∧ w'.val = 0) ∨
    (w.val = 1 ∧ p.val = 2 ∧ w'.val = 2)

/-- Q1.4 (`0` `Classical.choice`): Reconditioning explicitly enlarges possibilities (`w0 → w1`
    unlocks `p2`), restricts possibilities (`w1 → w2` destroys `p1`), and separates the
    viable domain `{w0, w1}` from sink `w2`. -/
theorem q1_reconditioning_enlarges_restricts_and_sustains :
    (Reconditions coreDemo ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
      ¬ Admissible coreDemo ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
      Admissible coreDemo ⟨1, by decide⟩ ⟨2, by decide⟩) ∧
    (Reconditions coreDemo ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ ∧
      Admissible coreDemo ⟨1, by decide⟩ ⟨1, by decide⟩ ∧
      ¬ Admissible coreDemo ⟨2, by decide⟩ ⟨1, by decide⟩) ∧
    (ViableKernel coreDemo (fun w => w.val = 0 ∨ w.val = 1) ∧
      ¬ HasFuture coreDemo ⟨2, by decide⟩) := by
  have hfit01 : coreDemo.Fit ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    Or.inl ⟨rfl, rfl, rfl⟩
  have hnot02 : ¬ Admissible coreDemo ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    rintro ⟨_, h⟩
    rcases h with ⟨_, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  have hadm12 : Admissible coreDemo ⟨1, by decide⟩ ⟨2, by decide⟩ :=
    ⟨⟨2, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  have hfit12 : coreDemo.Fit ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ :=
    Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  have hadm11 : Admissible coreDemo ⟨1, by decide⟩ ⟨1, by decide⟩ :=
    ⟨⟨0, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have hnot21 : ¬ Admissible coreDemo ⟨2, by decide⟩ ⟨1, by decide⟩ := by
    rintro ⟨_, h⟩
    rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  refine ⟨⟨⟨hfit01, ⟨⟨2, by decide⟩, fun hiff => hnot02 (hiff.mpr hadm12)⟩⟩, hnot02, hadm12⟩,
          ⟨⟨hfit12, ⟨⟨1, by decide⟩, fun hiff => hnot21 (hiff.mp hadm11)⟩⟩, hadm11, hnot21⟩,
          ?_, ?_⟩
  · intro w hw
    rcases hw with h0 | h1
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl ⟨h0, rfl, rfl⟩, Or.inr rfl⟩
    · exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, Or.inr (Or.inl ⟨h1, rfl, rfl⟩), Or.inl rfl⟩
  · rintro ⟨_, _, h⟩
    rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)

end GRF.GRFWorldCore
