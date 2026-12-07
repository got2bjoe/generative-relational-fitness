/-
  GRF/CompositionalViability.lean

  Phase R1 — Constitutive Viability Under Composition & Robustness Hierarchy
  (Counterexamples CE24–CE25).

  Proves constructively (`0` `Classical.choice` throughout) general necessary and
  sufficient criteria for compositional viability and separates four progressively
  stronger invariance/differentiation notions:
    1. `r1_product_viability_iff` (`0` axioms): Independent parallel composition
       `ProdGRF G1 G2` preserves rectangular viability `S1 × S2` if and only if
       each component satisfies `ViableKernel` (for inhabited `S1, S2`).
    2. `r1_coupled_viability_iff_shared_witness` (`0` axioms): Necessary and
       sufficient condition for interface-coupled composition `CoupledGRF G1 G2 C`.
    3. Counterexample CE24 (`r1_ce24_individually_viable_fails_coupled_composition`, `0` axioms):
       Two individually viable systems (`G_onlyFalse`, `G_onlyTrue`) deadlock
       completely under equality coupling (`¬ HasFuture`).
    4. `r1_robust_viability_strict_hierarchy` & Counterexample CE25
       (`r1_ce25_weak_viability_fails_independent_intervention`, `0` axioms):
       Strict separation `RobustInv ⊂ DiscrimViable ⊂ WeakViable` across
       interactive disturbance-bearing systems `InterGRF W P D`.
    5. `r1_diff_viability_strictly_stronger_and_min_cardinality` (`0` axioms):
       Differentiated viability (`DiffViableKernel`) strictly strengthens bare
       `ViableKernel` and forces nontrivial cardinality (`|W| ≥ 2` and `|P| ≥ 2`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore

namespace GRF.CompositionalViability

open GRF.GRFWorldCore

/-- Independent parallel product of two `GRFSpace` systems. -/
def ProdGRF {W1 W2 P1 P2 : Type} (G1 : GRFSpace W1 P1) (G2 : GRFSpace W2 P2) :
    GRFSpace (W1 × W2) (P1 × P2) where
  Fit w p w' := G1.Fit w.1 p.1 w'.1 ∧ G2.Fit w.2 p.2 w'.2

/-- Interface-coupled composition restricting joint participations by `C : P1 → P2 → Prop`. -/
def CoupledGRF {W1 W2 P1 P2 : Type} (G1 : GRFSpace W1 P1) (G2 : GRFSpace W2 P2)
    (C : P1 → P2 → Prop) : GRFSpace (W1 × W2) (P1 × P2) where
  Fit w p w' := G1.Fit w.1 p.1 w'.1 ∧ G2.Fit w.2 p.2 w'.2 ∧ C p.1 p.2

/-- R1.1 (`0` axioms — Exact Iff Criterion for Independent Parallel Viability):
    For inhabited subsets `S1, S2`, rectangular product viability holds if and only if
    both constituent systems are individually viable. -/
theorem r1_product_viability_iff {W1 W2 P1 P2 : Type}
    (G1 : GRFSpace W1 P1) (G2 : GRFSpace W2 P2)
    (S1 : W1 → Prop) (S2 : W2 → Prop)
    (h1 : ∃ w1, S1 w1) (h2 : ∃ w2, S2 w2) :
    ViableKernel (ProdGRF G1 G2) (fun s => S1 s.1 ∧ S2 s.2) ↔
    ViableKernel G1 S1 ∧ ViableKernel G2 S2 := by
  constructor
  · intro hProd
    refine ⟨?_, ?_⟩
    · intro w1 hs1
      obtain ⟨w2, hs2⟩ := h2
      obtain ⟨⟨p1, _⟩, ⟨w1', _⟩, ⟨hf1, _⟩, hs1', _⟩ := hProd (w1, w2) ⟨hs1, hs2⟩
      exact ⟨p1, w1', hf1, hs1'⟩
    · intro w2 hs2
      obtain ⟨w1, hs1⟩ := h1
      obtain ⟨⟨_, p2⟩, ⟨_, w2'⟩, ⟨_, hf2⟩, _, hs2'⟩ := hProd (w1, w2) ⟨hs1, hs2⟩
      exact ⟨p2, w2', hf2, hs2'⟩
  · rintro ⟨hV1, hV2⟩ ⟨w1, w2⟩ ⟨hs1, hs2⟩
    obtain ⟨p1, w1', hf1, hs1'⟩ := hV1 w1 hs1
    obtain ⟨p2, w2', hf2, hs2'⟩ := hV2 w2 hs2
    exact ⟨(p1, p2), (w1', w2'), ⟨hf1, hf2⟩, ⟨hs1', hs2'⟩⟩

/-- R1.2 (`0` axioms — Exact Criterion for Coupled Composition Viability):
    Viability under coupling `C` holds if and only if every coupled state admits a
    mutually compatible joint participation staying inside `R`. -/
theorem r1_coupled_viability_iff_shared_witness {W1 W2 P1 P2 : Type}
    (G1 : GRFSpace W1 P1) (G2 : GRFSpace W2 P2) (C : P1 → P2 → Prop)
    (R : W1 × W2 → Prop) :
    ViableKernel (CoupledGRF G1 G2 C) R ↔
    ∀ w1 w2, R (w1, w2) →
      ∃ p1 p2 w1' w2', G1.Fit w1 p1 w1' ∧ G2.Fit w2 p2 w2' ∧ C p1 p2 ∧ R (w1', w2') := by
  constructor
  · intro hV w1 w2 hR
    obtain ⟨⟨p1, p2⟩, ⟨w1', w2'⟩, ⟨hf1, hf2, hC⟩, hR'⟩ := hV (w1, w2) hR
    exact ⟨p1, p2, w1', w2', hf1, hf2, hC, hR'⟩
  · intro hAll ⟨w1, w2⟩ hR
    obtain ⟨p1, p2, w1', w2', hf1, hf2, hC, hR'⟩ := hAll w1 w2 hR
    exact ⟨(p1, p2), (w1', w2'), ⟨hf1, hf2, hC⟩, hR'⟩

/-- Subsystem accepting only `false`. -/
def G_onlyFalse : GRFSpace Unit Bool where
  Fit _ p _ := p = false

/-- Subsystem accepting only `true`. -/
def G_onlyTrue : GRFSpace Unit Bool where
  Fit _ p _ := p = true

/-- Counterexample CE24 (`0` axioms — Individually Viable Fails Coupled Composition):
    Both `G_onlyFalse` and `G_onlyTrue` are universally viable in isolation, yet their
    equality-coupled composition has zero admissible futures anywhere. -/
theorem r1_ce24_individually_viable_fails_coupled_composition :
    ViableKernel G_onlyFalse (fun _ => True) ∧
    ViableKernel G_onlyTrue (fun _ => True) ∧
    (∀ s : Unit × Unit, ¬ HasFuture (CoupledGRF G_onlyFalse G_onlyTrue (· = ·)) s) ∧
    ¬ ViableKernel (CoupledGRF G_onlyFalse G_onlyTrue (· = ·)) (fun _ => True) := by
  refine ⟨fun _ _ => ⟨false, (), rfl, trivial⟩,
          fun _ _ => ⟨true, (), rfl, trivial⟩, ?_, ?_⟩
  · rintro _ ⟨⟨p1, p2⟩, _, hf1, hf2, hEq⟩
    have hcontra : false = true := hf1.symm.trans (hEq.trans hf2)
    exact Bool.noConfusion hcontra
  · intro hV
    obtain ⟨⟨p1, p2⟩, _, ⟨hf1, hf2, hEq⟩, _⟩ := hV ((), ()) trivial
    exact Bool.noConfusion (hf1.symm.trans (hEq.trans hf2))

/-- Interactive system subject to external interventions / disturbances `d : D`. -/
structure InterGRF (W P D : Type) where
  Fit : W → P → D → W → Prop

/-- Weak viability: some disturbance and some action permit staying inside `S`. -/
def WeakViable {W P D : Type} (I : InterGRF W P D) (S : W → Prop) : Prop :=
  ∀ w, S w → ∃ p d w', I.Fit w p d w' ∧ S w'

/-- Discriminating viability (Aubin–Cardaliaguet): for EVERY disturbance `d`, there exists
    an adaptive response `p` keeping the system inside `S`. -/
def DiscrimViable {W P D : Type} (I : InterGRF W P D) (S : W → Prop) : Prop :=
  ∀ w, S w → ∀ d, ∃ p w', I.Fit w p d w' ∧ S w'

/-- Robust invariance: every disturbance has a response AND every admissible move stays in `S`. -/
def RobustInv {W P D : Type} (I : InterGRF W P D) (S : W → Prop) : Prop :=
  (∀ w, S w → ∀ d, ∃ p w', I.Fit w p d w') ∧
  (∀ w, S w → ∀ p d w', I.Fit w p d w' → S w')

/-- R1.3 (`0` axioms — General Robustness Hierarchy):
    `RobustInv → DiscrimViable` unconditionally, and `DiscrimViable → WeakViable`
    for every inhabited disturbance type `D`. -/
theorem r1_robust_viability_strict_hierarchy {W P D : Type}
    (I : InterGRF W P D) (S : W → Prop) :
    (RobustInv I S → DiscrimViable I S) ∧
    ((∃ _ : D, True) → DiscrimViable I S → WeakViable I S) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hEx, hInv⟩ w hw d
    obtain ⟨p, w', hfit⟩ := hEx w hw d
    exact ⟨p, w', hfit, hInv w hw p d w' hfit⟩
  · rintro ⟨d, _⟩ hDisc w hw
    obtain ⟨p, w', hfit, hw'⟩ := hDisc w hw d
    exact ⟨p, d, w', hfit, hw'⟩

/-- Fragile interactive system: survives only when disturbance `d = false`. -/
def I_fragile : InterGRF Bool Bool Bool where
  Fit w _ d w' := w = false ∧ d = false ∧ w' = false

/-- Adaptive interactive system: survives every disturbance `d` by matching `p = d`. -/
def I_adaptive : InterGRF Bool Bool Bool where
  Fit w p d w' := w = false ∧ ((p = d ∧ w' = false) ∨ (p ≠ d ∧ w' = true))

/-- Counterexample CE25 (`0` axioms — Strict Hierarchy `RobustInv ⊂ DiscrimViable ⊂ WeakViable`):
    `I_fragile` satisfies `WeakViable` yet fails `DiscrimViable`; `I_adaptive` satisfies
    `DiscrimViable` yet fails `RobustInv` on `S := (· = false)`. -/
theorem r1_ce25_weak_viability_fails_independent_intervention :
    (WeakViable I_fragile (· = false) ∧ ¬ DiscrimViable I_fragile (· = false)) ∧
    (DiscrimViable I_adaptive (· = false) ∧ ¬ RobustInv I_adaptive (· = false)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro _ hw
    exact ⟨false, false, false, ⟨hw, rfl, rfl⟩, rfl⟩
  · intro hDisc
    obtain ⟨_, _, ⟨_, hcontra, _⟩, _⟩ := hDisc false rfl true
    exact Bool.noConfusion hcontra
  · intro w hw d
    exact ⟨d, false, ⟨hw, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
  · rintro ⟨_, hInv⟩
    have hstep : I_adaptive.Fit false true false true :=
      ⟨rfl, Or.inr ⟨Bool.noConfusion, rfl⟩⟩
    exact Bool.noConfusion (hInv false rfl true false true hstep)

/-- Differentiated viability kernel: indefinitely viable, locally differentiating at every
    viable configuration, and instantiating at least two non-equivalent operational roles. -/
def DiffViableKernel {W P : Type} (G : GRFSpace W P) (S : W → Prop) : Prop :=
  ViableKernel G S ∧
  (∀ w, S w → ∃ p q, Differentiates G w p q) ∧
  (∃ u v, S u ∧ S v ∧ ¬ ObsEquiv G u v)

/-- Single-state, single-participation trivial loop. -/
def G_unit : GRFSpace Unit Unit where
  Fit _ _ _ := True

/-- R1.4 (`0` axioms — Differentiated Viability Forces Nontrivial Cardinality):
    1. Any `DiffViableKernel G S` entails `ViableKernel G S`, `∃ u v, u ≠ v`, and `∃ p q, p ≠ q`.
    2. Trivial `G_unit` satisfies `ViableKernel` everywhere yet admits zero `DiffViableKernel`. -/
theorem r1_diff_viability_strictly_stronger_and_min_cardinality :
    (∀ {W P : Type} (G : GRFSpace W P) (S : W → Prop),
      DiffViableKernel G S →
      ViableKernel G S ∧ (∃ u v : W, u ≠ v) ∧ (∃ p q : P, p ≠ q)) ∧
    (ViableKernel G_unit (fun _ => True) ∧ ∀ S : Unit → Prop, ¬ DiffViableKernel G_unit S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ G S ⟨hV, hDiff, u, v, hu, _, hnObs⟩
    refine ⟨hV, ⟨u, v, ?_⟩, ?_⟩
    · intro hEq
      subst hEq
      exact hnObs (fun _ => Iff.rfl)
    · obtain ⟨p, q, w', hf, hnf⟩ := hDiff u hu
      refine ⟨p, q, ?_⟩
      intro hEq
      subst hEq
      exact hnf hf
  · intro _ _
    exact ⟨(), (), trivial, trivial⟩
  · rintro S ⟨_, _, u, v, _, _, hnObs⟩
    have huv : u = v := rfl
    subst huv
    exact hnObs (fun _ => Iff.rfl)

end GRF.CompositionalViability
