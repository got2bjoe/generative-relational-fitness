/-
  GRF/GrammarAndReification.lean

  Phase T1, T3 & T4 — Grammar-Constrained Epistemology, Re-Description vs.
  Genuine Structural Expansion, and Phase U Assumption Archaeology
  (Counterexample CE37).

  Notice: Phase T fills the S -> U designation gap while executed chronologically
  after Phase U so it audits Phases A–S + U together.

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. Counterexample CE37 (`t4_ce37_svo_signature_forces_auxiliary_reification`, `0` axioms):
       Any binary (subject–object / pairwise) relational signature `R : Fin 3 → Fin 3 → Prop`
       strictly fails to express BOTH `borromeanTri` (all pairs admissible, full triple
       forbidden) AND `synergyTri` (triple admissible only jointly, pairs insufficient)—
       mathematically proving how pairwise grammatical signatures force auxiliary
       reification (e.g. inventing a "hidden state node" or "fourth binder").
    2. `t1_phase_u_assumption_archaeology_separations` (`0` axioms):
       Exposes the exact hidden epistemological premises of Phase U:
       (a) Removing dissipative decay (`abundantSys`) restores active organizations even
           under strict acyclic rank (`U1.1` requires dissipation/scarcity);
       (b) Replacing linear `Nat` clock ticks `n + 1` in `U2` by ANY arbitrary
           irreflexive transitive relation `Lt : I → I → Prop` still forbids cycles—
           separating structural becoming from temporal clock primitives.
    3. `t3_re_description_vs_genuine_expansion_criterion` (`0` axioms):
       Establishes the exact semantic invariance boundary between pure re-description
       (bijective relabeling preserves `Hereditary`) and genuine epistemological expansion
       (no bijection can bridge a hereditary world to a non-hereditary world).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.DissipativeCatalysis
import GRF.CompetingEpistemologies

namespace GRF.GrammarAndReification

open GRF.GRFWorldCore
open GRF.DissipativeCatalysis
open GRF.CompetingEpistemologies

/-- Pairwise admissibility induced by a binary (2-place / subject–object) signature `R`. -/
def PairwiseAdmits {X : Type} (R : X → X → Prop) (S : X → Prop) : Prop :=
  ∀ x y : X, S x → S y → x ≠ y → R x y

/-- Borromean 3-way incompatibility: every proper pair `{0,1}`, `{1,2}`, `{0,2}`
    is compatible while all three together are incompatible. -/
def borromeanTri (S : Fin 3 → Prop) : Prop :=
  ¬ (S ⟨0, by decide⟩ ∧ S ⟨1, by decide⟩ ∧ S ⟨2, by decide⟩)

/-- Co-catalytic 3-way triple requirement: only `{0, 1, 2}` together succeeds. -/
def synergyTri (S : Fin 3 → Prop) : Prop :=
  S ⟨0, by decide⟩ ∧ S ⟨1, by decide⟩ ∧ S ⟨2, by decide⟩

/-- Counterexample CE37 (`0` axioms — Pairwise Subject–Object Signature Impossibility):
    NO binary relation `R : Fin 3 → Fin 3 → Prop` can characterize either `borromeanTri`
    OR `synergyTri` under pairwise admission `PairwiseAdmits R`. Expressing multi-way
    irreducible exclusion or synergy in a binary grammar forces auxiliary reification. -/
theorem t4_ce37_svo_signature_forces_auxiliary_reification :
    (¬ ∃ R : Fin 3 → Fin 3 → Prop, ∀ S, PairwiseAdmits R S ↔ borromeanTri S) ∧
    (¬ ∃ R : Fin 3 → Fin 3 → Prop, ∀ S, PairwiseAdmits R S ↔ synergyTri S) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨R, hEq⟩
    have h01 : borromeanTri (fun x => x.val = 0 ∨ x.val = 1) := by
      rintro ⟨_, _, h2⟩
      exact absurd h2 (by decide)
    have h12 : borromeanTri (fun x => x.val = 1 ∨ x.val = 2) := by
      rintro ⟨h0, _, _⟩
      exact absurd h0 (by decide)
    have h02 : borromeanTri (fun x => x.val = 0 ∨ x.val = 2) := by
      rintro ⟨_, h1, _⟩
      exact absurd h1 (by decide)
    have p01 := (hEq _).mpr h01
    have p12 := (hEq _).mpr h12
    have p02 := (hEq _).mpr h02
    have r01 : R ⟨0, by decide⟩ ⟨1, by decide⟩ :=
      p01 ⟨0, by decide⟩ ⟨1, by decide⟩ (Or.inl rfl) (Or.inr rfl) (fun h => absurd (congrArg Fin.val h) (by decide))
    have r10 : R ⟨1, by decide⟩ ⟨0, by decide⟩ :=
      p01 ⟨1, by decide⟩ ⟨0, by decide⟩ (Or.inr rfl) (Or.inl rfl) (fun h => absurd (congrArg Fin.val h) (by decide))
    have r12 : R ⟨1, by decide⟩ ⟨2, by decide⟩ :=
      p12 ⟨1, by decide⟩ ⟨2, by decide⟩ (Or.inl rfl) (Or.inr rfl) (fun h => absurd (congrArg Fin.val h) (by decide))
    have r21 : R ⟨2, by decide⟩ ⟨1, by decide⟩ :=
      p12 ⟨2, by decide⟩ ⟨1, by decide⟩ (Or.inr rfl) (Or.inl rfl) (fun h => absurd (congrArg Fin.val h) (by decide))
    have r02 : R ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      p02 ⟨0, by decide⟩ ⟨2, by decide⟩ (Or.inl rfl) (Or.inr rfl) (fun h => absurd (congrArg Fin.val h) (by decide))
    have r20 : R ⟨2, by decide⟩ ⟨0, by decide⟩ :=
      p02 ⟨2, by decide⟩ ⟨0, by decide⟩ (Or.inr rfl) (Or.inl rfl) (fun h => absurd (congrArg Fin.val h) (by decide))
    have hAllPair : PairwiseAdmits R (fun _ => True) := by
      intro x y _ _ hNe
      rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with hx | hx | hx <;>
        rcases (by omega : y.val = 0 ∨ y.val = 1 ∨ y.val = 2) with hy | hy | hy
      · exact absurd (Fin.ext (hx.trans hy.symm)) hNe
      · have hx' : x = ⟨0, by decide⟩ := Fin.ext hx
        have hy' : y = ⟨1, by decide⟩ := Fin.ext hy
        rw [hx', hy']; exact r01
      · have hx' : x = ⟨0, by decide⟩ := Fin.ext hx
        have hy' : y = ⟨2, by decide⟩ := Fin.ext hy
        rw [hx', hy']; exact r02
      · have hx' : x = ⟨1, by decide⟩ := Fin.ext hx
        have hy' : y = ⟨0, by decide⟩ := Fin.ext hy
        rw [hx', hy']; exact r10
      · exact absurd (Fin.ext (hx.trans hy.symm)) hNe
      · have hx' : x = ⟨1, by decide⟩ := Fin.ext hx
        have hy' : y = ⟨2, by decide⟩ := Fin.ext hy
        rw [hx', hy']; exact r12
      · have hx' : x = ⟨2, by decide⟩ := Fin.ext hx
        have hy' : y = ⟨0, by decide⟩ := Fin.ext hy
        rw [hx', hy']; exact r20
      · have hx' : x = ⟨2, by decide⟩ := Fin.ext hx
        have hy' : y = ⟨1, by decide⟩ := Fin.ext hy
        rw [hx', hy']; exact r21
      · exact absurd (Fin.ext (hx.trans hy.symm)) hNe
    have hBad : borromeanTri (fun _ => True) := (hEq _).mp hAllPair
    exact hBad ⟨trivial, trivial, trivial⟩
  · rintro ⟨R, hEq⟩
    have hEmptyPair : PairwiseAdmits R (fun _ => False) := fun _ _ hF => False.elim hF
    have hSyn : synergyTri (fun _ => False) := (hEq _).mp hEmptyPair
    exact hSyn.1

/-- Abundant non-dissipative enabling system on `Fin 2`: roles survive unconditionally
    without requiring upstream catalysis (exposing Phase U's dissipation assumption). -/
def abundantSys : AsymEnabling (Fin 2) where
  Support _ _ := True
  Inhib _ _ := False

/-- Helper: any strict irreflexive transitive partial order prevents all cyclic `ReachN` paths. -/
private theorem strict_order_reachN {I : Type} (Lt : I → I → Prop)
    (hTrans : ∀ x y z, Lt x y → Lt y z → Lt x z)
    (G : GRFSpace I Unit) (hAdv : ∀ u p v, G.Fit u p v → Lt u v) :
    ∀ (n : Nat) (u v : I), ReachN G (n + 1) u v → Lt u v := by
  intro n
  induction n with
  | zero =>
    intro u v hR
    cases hR with
    | succ hf h0 => cases h0; exact hAdv u _ v hf
  | succ k ih =>
    intro u v hR
    cases hR with
    | @succ _ _ y _ p hf hRest =>
      exact hTrans u y v (hAdv u p y hf) (ih y v hRest)

/-- T1.1 (`0` axioms — Phase U Assumption Archaeology):
    Exposes two hidden epistemological assumptions inside Phase U:
    1. Acyclic collapse (`U1.1`) relies strictly on dissipation/scarcity—without decay
       (`abundantSys`), the full carrier persists (`IsActiveOrg abundantSys (fun _ => True)`);
    2. Turnover non-cycling (`U2`) does NOT require linear temporal clock indices `n + 1`:
       any arbitrary atemporal irreflexive transitive partial order `Lt` forbids return cycles. -/
theorem t1_phase_u_assumption_archaeology_separations :
    IsActiveOrg abundantSys (fun _ => True) ∧
    (∀ {I : Type} (Lt : I → I → Prop),
      (∀ x, ¬ Lt x x) → (∀ x y z, Lt x y → Lt y z → Lt x z) →
      ∀ (G : GRFSpace I Unit), (∀ u p v, G.Fit u p v → Lt u v) →
      ∀ (n : Nat) (u : I), ¬ ReachN G (n + 1) u u) := by
  refine ⟨⟨fun _ _ => trivial, fun _ _ _ _ hF => hF⟩, ?_⟩
  intro I Lt hIrrefl hTrans G hAdv n u hLoop
  exact hIrrefl u (strict_order_reachN Lt hTrans G hAdv n u u hLoop)

/-- T3.1 (`0` axioms — Re-Description vs. Genuine Epistemological Expansion):
    1. Every invertible bijection preserving survival preserves `Hereditary` identically
       (mere re-description leaves structural invariants unchanged);
    2. Whenever `Hereditary P1` and `¬ Hereditary P2`, NO bijection `(f, g)` can bridge
       `P1` to `P2` (marking genuine structural expansion rather than coordinate renaming). -/
theorem t3_re_description_vs_genuine_expansion_criterion {X Y : Type}
    (P1 : (X → Prop) → Prop) (P2 : (Y → Prop) → Prop) :
    (∀ (g : Y → X), (∀ S, P1 S ↔ P2 (fun y => S (g y))) →
      Hereditary P2 → Hereditary P1) ∧
    (Hereditary P1 → ¬ Hereditary P2 →
      ¬ ∃ (f : X → Y) (g : Y → X), (∀ y, f (g y) = y) ∧ (∀ x, g (f x) = x) ∧
        (∀ S, P1 S ↔ P2 (fun y => S (g y)))) := by
  refine ⟨?_, ?_⟩
  · intro g hEq hH2 S T hSub hPS
    have hP2S : P2 (fun y => S (g y)) := (hEq S).mp hPS
    have hSubY : ∀ y, T (g y) → S (g y) := fun y hy => hSub (g y) hy
    exact (hEq T).mpr (hH2 (fun y => S (g y)) (fun y => T (g y)) hSubY hP2S)
  · intro hH1 hNH2 ⟨f, g, hfg, hgf, hEq⟩
    apply hNH2
    intro S2 T2 hSub2 hP2S
    let S1 : X → Prop := fun x => S2 (f x)
    let T1 : X → Prop := fun x => T2 (f x)
    have hS2Eq : ∀ y, S1 (g y) = S2 y := fun y => by simp [S1, hfg y]
    have hT2Eq : ∀ y, T1 (g y) = T2 y := fun y => by simp [T1, hfg y]
    have hEqS : P2 (fun y => S1 (g y)) ↔ P2 S2 := by
      have hfEq : (fun y => S1 (g y)) = S2 := funext (fun y => by simp [S1, hfg y])
      rw [hfEq]
    have hEqT : P2 (fun y => T1 (g y)) ↔ P2 T2 := by
      have hfEq : (fun y => T1 (g y)) = T2 := funext (fun y => by simp [T1, hfg y])
      rw [hfEq]
    have hP1S : P1 S1 := (hEq S1).mpr (hEqS.mpr hP2S)
    have hSub1 : ∀ x, T1 x → S1 x := fun x hx => hSub2 (f x) hx
    exact hEqT.mp ((hEq T1).mp (hH1 S1 T1 hSub1 hP1S))

end GRF.GrammarAndReification
