/-
  GRF/StructuralViabilityTheory.lean

  Phase S2 & S4 — General Structural Graph Viability & Operational Equivalence
  Hierarchy (Counterexample CE29).

  Proves constructively (`0` `Classical.choice` throughout):
    1. `s2_symmetric_inverse_hub_mutual_reachability` (`0` axioms):
       ANY system with reversible transitions (`Fit u p v → ∃ q, Fit v q u`) and
       universal reachability to a hub forms ONE strongly connected component and
       satisfies `ViableKernel G (fun _ => True)` everywhere (explaining why fixed-size
       connected graph space under `close_bridge`/`prune_chord` is 1 SCC and universally viable).
    2. `s2_non_regular_implies_multi_orbit` (`0` axioms):
       Vertices of unequal degree never share an automorphism orbit, guaranteeing
       `≥ 2` operational roles (`NonVT(k)`) for every non-regular connected graph.
    3. Counterexample CE29 (`s4_ce29_multi_role_viable_region_need_not_preserve_differentiation`):
       A `ViableKernel` containing `≥ 2` distinct `ObsEquiv` roles can funnel into a
       differentiation-dead loop (`∀ p q, ¬ Differentiates G 2 p q`).
    4. `s4_full_bisim_preserves_guar_viable_and_coupled_congruence`:
       Full bisimulation (`FullBisim`) preserves guaranteed viability (`GuarViable`),
       strictly beats forward simulation (`fwdOnly` countermodel), and lifts cleanly
       to compositional congruence under arbitrary `CoupledGRF G1 G2 C`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.CompositionalViability

namespace GRF.StructuralViabilityTheory

open GRF.GRFWorldCore
open GRF.CompositionalViability

/-- Transitivity of finite-step continuation `ReachN`. -/
theorem reachN_trans {W P : Type} {G : GRFSpace W P} {m n : Nat} {u v w : W}
    (h1 : ReachN G m u v) (h2 : ReachN G n v w) :
    ∃ k, ReachN G k u w := by
  induction h1 with
  | zero => exact ⟨n, h2⟩
  | succ hf _ ih =>
    obtain ⟨k, hk⟩ := ih h2
    exact ⟨k + 1, ReachN.succ hf hk⟩

/-- Symmetry of `ReachN` whenever every transition has a relational inverse (`Fit u p v → ∃ q, Fit v q u`). -/
theorem reachN_symm {W P : Type} {G : GRFSpace W P}
    (hSym : ∀ u p v, G.Fit u p v → ∃ q, G.Fit v q u)
    {m : Nat} {u v : W} (h : ReachN G m u v) :
    ∃ k, ReachN G k v u := by
  induction h with
  | zero w => exact ⟨0, ReachN.zero w⟩
  | @succ _ x y z p hf _ ih =>
    obtain ⟨q, hq⟩ := hSym x p y hf
    obtain ⟨k, hk⟩ := ih
    exact reachN_trans hk (ReachN.succ hq (ReachN.zero x))

/-- S2.1 (`0` axioms — Single SCC & Global Viability From Symmetric Inverses + Hub):
    Explains unconditionally why any connected-graph space under `close_bridge`/`prune_chord`
    forms one mutually reachable strongly connected component and is globally viable. -/
theorem s2_symmetric_inverse_hub_mutual_reachability {W P : Type}
    (G : GRFSpace W P) (hub : W)
    (hSym : ∀ u p v, G.Fit u p v → ∃ q, G.Fit v q u)
    (hHub : ∀ w, ∃ n, ReachN G n w hub)
    (hEdge : ∃ u v : W, ∃ p : P, G.Fit u p v) :
    (∀ u v : W, ∃ m, ReachN G m u v) ∧
    ViableKernel G (fun _ => True) := by
  have hConn : ∀ u v : W, ∃ m, ReachN G m u v := by
    intro u v
    obtain ⟨nu, hu⟩ := hHub u
    obtain ⟨nv, hv⟩ := hHub v
    obtain ⟨kv, hvr⟩ := reachN_symm hSym hv
    exact reachN_trans hu hvr
  refine ⟨hConn, ?_⟩
  intro w _
  obtain ⟨u0, v0, p0, hf0⟩ := hEdge
  obtain ⟨m, hm⟩ := hConn w u0
  cases hm with
  | zero => exact ⟨p0, v0, hf0, trivial⟩
  | succ hf _ => exact ⟨_, _, hf, trivial⟩

/-- Degree-preserving graph automorphism predicate over an arbitrary vertex type `V`. -/
def IsGraphAut {V : Type} (adj : V → V → Prop) (deg : V → Nat) (σ : V → V) : Prop :=
  (∀ u v, adj (σ u) (σ v) ↔ adj u v) ∧ (∀ v, deg (σ v) = deg v)

/-- S2.2 (`0` axioms — Non-Regularity Forces Multi-Orbit Differentiation):
    Any two vertices of distinct degree occupy distinct automorphism orbits. -/
theorem s2_non_regular_implies_multi_orbit {V : Type}
    (adj : V → V → Prop) (deg : V → Nat) (u v : V) (hNe : deg u ≠ deg v) :
    ¬ ∃ σ : V → V, IsGraphAut adj deg σ ∧ σ u = v := by
  rintro ⟨σ, ⟨_, hDeg⟩, hMap⟩
  apply hNe
  calc deg u = deg (σ u) := (hDeg u).symm
    _ = deg v := congrArg deg hMap

/-- Forward simulation between configurations in `G`. -/
def ForwardSim {W P : Type} (G : GRFSpace W P) (R : W → W → Prop) : Prop :=
  ∀ u v p u', R u v → G.Fit u p u' → ∃ v', G.Fit v p v' ∧ R u' v'

/-- Full bidirectional relational bisimulation. -/
def FullBisim {W P : Type} (G : GRFSpace W P) (R : W → W → Prop) : Prop :=
  ForwardSim G R ∧ ForwardSim G (fun u v => R v u)

/-- Guaranteed invariance: every configuration in `S` has a future AND ALL transitions keep it in `S`. -/
def GuarViable {W P : Type} (G : GRFSpace W P) (S : W → Prop) : Prop :=
  ViableKernel G S ∧ (∀ w p w', S w → G.Fit w p w' → S w')

/-- Saturation of `S` under relation `R`. -/
def SatR {W : Type} (R : W → W → Prop) (S : W → Prop) (v : W) : Prop :=
  ∃ u, S u ∧ R u v

/-- Concrete system with 2 distinct `ObsEquiv` roles inside a universally viable region
    whose transitions both collapse into dead differentiation trap `2`. -/
def ce29Graph : GRFSpace (Fin 3) Bool where
  Fit w p w' :=
    (w.val = 0 ∧ p = false ∧ w'.val = 2) ∨
    (w.val = 1 ∧ p = true ∧ w'.val = 2) ∨
    (w.val = 2 ∧ w'.val = 2)

/-- Counterexample CE29 (`0` axioms — Multi-Role Viable Region Need Not Preserve Differentiation):
    `ce29Graph` is universally viable (`ViableKernel` on all `Fin 3`) and distinguishes `0`
    from `1` (`¬ ObsEquiv`), yet configuration `2` admits zero differentiating transitions. -/
theorem s4_ce29_multi_role_viable_region_need_not_preserve_differentiation :
    ViableKernel ce29Graph (fun _ => True) ∧
    ¬ ObsEquiv ce29Graph ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    (∀ p q : Bool, ¬ Differentiates ce29Graph ⟨2, by decide⟩ p q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w _
    rcases (by omega : w.val = 0 ∨ w.val = 1 ∨ w.val = 2) with h | h | h
    · exact ⟨false, ⟨2, by decide⟩, Or.inl ⟨h, rfl, rfl⟩, trivial⟩
    · exact ⟨true, ⟨2, by decide⟩, Or.inr (Or.inl ⟨h, rfl, rfl⟩), trivial⟩
    · exact ⟨false, ⟨2, by decide⟩, Or.inr (Or.inr ⟨h, rfl⟩), trivial⟩
  · intro hObs
    have h0 : Admissible ce29Graph ⟨0, by decide⟩ false :=
      ⟨⟨2, by decide⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨_, h⟩ := (hObs false).mp h0
    rcases h with ⟨hcontra, _⟩ | ⟨_, hcontra, _⟩ | ⟨hcontra, _⟩
    · exact absurd hcontra (by decide)
    · exact Bool.noConfusion hcontra
    · exact absurd hcontra (by decide)
  · intro _ q ⟨w', hf, hnf⟩
    apply hnf
    rcases hf with ⟨hcontra, _⟩ | ⟨hcontra, _⟩ | ⟨h2, hw'⟩
    · exact False.elim ((by decide : (2 : Nat) ≠ 0) hcontra)
    · exact False.elim ((by decide : (2 : Nat) ≠ 1) hcontra)
    · exact Or.inr (Or.inr ⟨h2, hw'⟩)

/-- Forward-only simulation countermodel: `0` loops inside `{0}`, `1` maps to `{0}` (good) AND `{2}` (dead sink). -/
def fwdOnlyGraph : GRFSpace (Fin 3) Unit where
  Fit w _ w' := (w.val = 0 ∧ w'.val = 0) ∨ (w.val = 1 ∧ (w'.val = 0 ∨ w'.val = 2))

/-- Relation equating only `(0, 0)` and `(0, 1)`: forward simulation holds while guaranteeing viability fails at `1`. -/
def fwdRel (u v : Fin 3) : Prop :=
  u.val = 0 ∧ (v.val = 0 ∨ v.val = 1)

/-- S4.1 (`0` axioms — Full Bisimulation Preservation & Compositional Congruence):
    1. `FullBisim` preserves `GuarViable` universally (`GuarViable G (SatR R S)`);
    2. `ForwardSim` alone fails `GuarViable` on `fwdOnlyGraph` (`1 → 2` leaves viable `{0, 1}`);
    3. `FullBisim` is a compositional congruence under arbitrary `CoupledGRF G1 G2 C`. -/
theorem s4_full_bisim_preserves_guar_viable_and_coupled_congruence :
    (∀ {W P : Type} (G : GRFSpace W P) (R : W → W → Prop) (S : W → Prop),
      FullBisim G R → GuarViable G S → GuarViable G (SatR R S)) ∧
    (ForwardSim fwdOnlyGraph fwdRel ∧
      GuarViable fwdOnlyGraph (fun w => w.val = 0) ∧
      ¬ GuarViable fwdOnlyGraph (SatR fwdRel (fun w => w.val = 0))) ∧
    (∀ {W1 W2 P1 P2 : Type}
      (G1 : GRFSpace W1 P1) (G2 : GRFSpace W2 P2) (C : P1 → P2 → Prop)
      (R1 : W1 → W1 → Prop) (R2 : W2 → W2 → Prop),
      FullBisim G1 R1 → FullBisim G2 R2 →
      FullBisim (CoupledGRF G1 G2 C) (fun a b => R1 a.1 b.1 ∧ R2 a.2 b.2)) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro _ _ G R S ⟨hFwd, hBwd⟩ ⟨hV, hAll⟩
    refine ⟨?_, ?_⟩
    · intro v ⟨u, huS, huv⟩
      obtain ⟨p, u', hf, hu'S⟩ := hV u huS
      obtain ⟨v', hvf, huv'⟩ := hFwd u v p u' huv hf
      exact ⟨p, v', hvf, ⟨u', hu'S, huv'⟩⟩
    · intro v p v' ⟨u, huS, huv⟩ hvf
      obtain ⟨u', huf, hu'v'⟩ := hBwd v u p v' huv hvf
      exact ⟨u', hAll u p u' huS huf, hu'v'⟩
  · intro u v _ u' ⟨hu0, hv01⟩ hf
    have hu'0 : u'.val = 0 := by
      rcases hf with ⟨_, h⟩ | ⟨hcontra, _⟩
      · exact h
      · rw [hu0] at hcontra; exact False.elim ((by decide : (0 : Nat) ≠ 1) hcontra)
    rcases hv01 with hv0 | hv1
    · exact ⟨⟨0, by decide⟩, Or.inl ⟨hv0, rfl⟩, ⟨hu'0, Or.inl rfl⟩⟩
    · exact ⟨⟨0, by decide⟩, Or.inr ⟨hv1, Or.inl rfl⟩, ⟨hu'0, Or.inl rfl⟩⟩
  · refine ⟨?_, ?_⟩
    · intro _ hw
      exact ⟨(), ⟨0, by decide⟩, Or.inl ⟨hw, rfl⟩, rfl⟩
    · intro w _ w' hw hf
      rcases hf with ⟨_, hw'⟩ | ⟨hcontra, _⟩
      · exact hw'
      · rw [hw] at hcontra; exact False.elim ((by decide : (0 : Nat) ≠ 1) hcontra)
  · rintro ⟨_, hInv⟩
    have hSat1 : SatR fwdRel (fun w => w.val = 0) ⟨1, by decide⟩ :=
      ⟨⟨0, by decide⟩, rfl, ⟨rfl, Or.inr rfl⟩⟩
    have hf12 : fwdOnlyGraph.Fit ⟨1, by decide⟩ () ⟨2, by decide⟩ :=
      Or.inr ⟨rfl, Or.inr rfl⟩
    obtain ⟨_, _, _, h01⟩ := hInv ⟨1, by decide⟩ () ⟨2, by decide⟩ hSat1 hf12
    rcases h01 with h | h <;> exact absurd h (by decide)
  · intro _ _ _ _ G1 G2 C R1 R2 ⟨hF1, hB1⟩ ⟨hF2, hB2⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨p1, p2⟩ ⟨u1', u2'⟩ ⟨h1, h2⟩ ⟨hf1, hf2, hC⟩
      obtain ⟨v1', hv1, h1'⟩ := hF1 u1 v1 p1 u1' h1 hf1
      obtain ⟨v2', hv2, h2'⟩ := hF2 u2 v2 p2 u2' h2 hf2
      exact ⟨(v1', v2'), ⟨hv1, hv2, hC⟩, ⟨h1', h2'⟩⟩
    · rintro ⟨v1, v2⟩ ⟨u1, u2⟩ ⟨p1, p2⟩ ⟨v1', v2'⟩ ⟨h1, h2⟩ ⟨hf1, hf2, hC⟩
      obtain ⟨u1', hu1, h1'⟩ := hB1 v1 u1 p1 v1' h1 hf1
      obtain ⟨u2', hu2, h2'⟩ := hB2 v2 u2 p2 v2' h2 hf2
      exact ⟨(u1', u2'), ⟨hu1, hu2, hC⟩, ⟨h1', h2'⟩⟩

end GRF.StructuralViabilityTheory
