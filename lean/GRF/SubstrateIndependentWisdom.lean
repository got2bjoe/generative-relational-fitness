/-
  GRF/SubstrateIndependentWisdom.lean

  Phase W8 — Substrate-Independent Wisdom vs. Contextual Dependence (CE52).

  Investigates whether wisdom (`IsSIW`) expresses a genuine substrate-independent principle
  analogous in generality to substrate-independent intelligence (`InfoOrg`), WITHOUT:
    - restricting it to biology, cognition, or computation;
    - stipulating pre-arranged bijections between disparate substrates; or
    - confusing substrate independence with contextual independence (CE52).

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. `w8_independent_substrate_realizations_of_wisdom`:
       Constructs three non-isomorphic realizations independently:
       - `Cycle3Rel` (finite 3-element cyclic algebra `Mode3`),
       - `ChemExch` (conserved stoichiometric token pair `(Nat × Nat)`),
       - `TreeStep` (infinite acyclic clock-free `TreeNode`);
       proving ALL THREE satisfy `IsSIW` AND proving constructively (`0` axioms) that NO
       injection `TreeNode → Mode3` can exist (distinct cardinalities/topologies).
    2. Counterexample CE52 (`w8_ce52_substrate_independence_does_not_imply_contextual_independence`):
       Proves `IsSIW` is universally invariant under substrate bijections while `AmbivSys`
       (`.p` in `{.a}` vs `{.b}`) demonstrates strict contextual dependence within a single
       fixed substrate.
    3. `w8_substrate_independent_wisdom_vs_intelligence_priority`:
       Synthesizes `SIW` vs `InfoOrg` across substrates: enduring `InfoOrg` realizations satisfy
       `IsSIW` (constitutive priority over enduring organization), while `destructiveIntel` satisfies
       `IsGenuineIntel` without `IsSIW` (evaluative priority over bare organization).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.AtemporalRenewal
import GRF.CompositionalCatalysisTheory
import GRF.WisdomAndIntelligence

namespace GRF.SubstrateIndependentWisdom

open GRF.Foundations
open GRF.GRFWorldCore
open GRF.DissipativeCatalysis
open GRF.AtemporalRenewal
open GRF.CompositionalCatalysisTheory
open GRF.WisdomAndIntelligence

/-- Purely relational, substrate-independent characterization of ongoing generative fitness (`IsSIW`):
    1. Coherent participation exists (`∃ x y, R x y`);
    2. Further becoming persists: any realized transition lands where another transition continues;
    3. Consequential differentiation holds (`∃ x1 x2 y, R x1 y ∧ ¬ R x2 y`).
    Uses ZERO biological, cognitive, goal, resource, or temporal primitives. -/
def IsSIW {X : Type} (R : X → X → Prop) : Prop :=
  (∃ x y, R x y) ∧
  (∀ x, (∃ y, R x y) → ∃ y, R x y ∧ ∃ z, R y z) ∧
  (∃ x1 x2 y, R x1 y ∧ ¬ R x2 y)

/-- Stoichiometric token-conserving exchange substrate over `Nat × Nat`:
    moves one unit cleanly between two pools (`(a+1, b) ↔ (a, b+1)`). -/
inductive ChemExch : (Nat × Nat) → (Nat × Nat) → Prop
  | l2r (a b : Nat) : ChemExch (a + 1, b) (a, b + 1)
  | r2l (a b : Nat) : ChemExch (a, b + 1) (a + 1, b)

/-- W8.1 (`0` axioms — Independent Realizations Across Non-Isomorphic Substrates):
    1. `Cycle3Rel` (finite 3-element cyclic algebra), `ChemExch` (conserved stoichiometric pairs),
       and `TreeStep` (infinite acyclic clock-free branching) ALL independently satisfy `IsSIW`;
    2. NO injection exists from `TreeNode` into `Mode3` (constructive 4-into-3 pigeonhole witness
       `.root`, `.left .root`, `.right .root`, `.left (.left .root)` — proving the substrates
       are genuinely non-isomorphic without any pre-stipulated correspondence!). -/
theorem w8_independent_substrate_realizations_of_wisdom :
    IsSIW Cycle3Rel ∧
    IsSIW ChemExch ∧
    IsSIW TreeStep ∧
    ¬ ∃ f : TreeNode → Mode3, ∀ u v : TreeNode, f u = f v → u = v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨.m0, .m1, .c01⟩, ?_, ⟨.m0, .m1, .m1, .c01, fun h => by cases h⟩⟩
    intro x ⟨y, hxy⟩
    cases hxy
    · exact ⟨.m1, .c01, .m2, .c12⟩
    · exact ⟨.m2, .c12, .m0, .c20⟩
    · exact ⟨.m0, .c20, .m1, .c01⟩
  · refine ⟨⟨(1, 0), (0, 1), .l2r 0 0⟩, ?_, ⟨(1, 0), (0, 0), (0, 1), .l2r 0 0, fun h => by cases h⟩⟩
    intro x ⟨y, hxy⟩
    cases hxy with
    | l2r a b => exact ⟨(a, b + 1), .l2r a b, (a + 1, b), .r2l a b⟩
    | r2l a b => exact ⟨(a + 1, b), .r2l a b, (a, b + 1), .l2r a b⟩
  · refine ⟨⟨.root, .left .root, .goL .root⟩, ?_, ⟨.root, .left .root, .left .root, .goL .root, fun h => by cases h⟩⟩
    intro x _
    exact ⟨.left x, .goL x, .left (.left x), .goL (.left x)⟩
  · rintro ⟨f, hInj⟩
    cases h0 : f .root <;> cases h1 : f (.left .root) <;>
      cases h2 : f (.right .root) <;> cases h3 : f (.left (.left .root)) <;>
      first
        | exact absurd (hInj .root (.left .root) (h0.trans h1.symm)) TreeNode.noConfusion
        | exact absurd (hInj .root (.right .root) (h0.trans h2.symm)) TreeNode.noConfusion
        | exact absurd (hInj .root (.left (.left .root)) (h0.trans h3.symm)) TreeNode.noConfusion
        | exact absurd (hInj (.left .root) (.right .root) (h1.trans h2.symm)) TreeNode.noConfusion
        | exact absurd (hInj (.left .root) (.left (.left .root)) (h1.trans h3.symm)) (fun h => TreeNode.noConfusion (TreeNode.left.inj h))
        | exact absurd (hInj (.right .root) (.left (.left .root)) (h2.trans h3.symm)) TreeNode.noConfusion

/-- Counterexample CE52 (`0` axioms — Substrate Independence Does NOT Imply Contextual Independence):
    1. Any relation-preserving bijection `(σ, σInv)` unconditionally preserves `IsSIW`;
    2. Yet within ONE fixed substrate `AmbivRole`, participant `.p` is relationally fit inside
       context `{.a}` (`IsActiveOrg AmbivSys {p, a}`) and unfit inside context `{.b}`
       (`¬ IsActiveOrg AmbivSys {p, b}`), proving substrate invariance ≠ contextual invariance. -/
theorem w8_ce52_substrate_independence_does_not_imply_contextual_independence :
    (∀ {X Y : Type} (R1 : X → X → Prop) (R2 : Y → Y → Prop)
      (σ : X → Y) (σInv : Y → X),
      (∀ x, σInv (σ x) = x) →
      (∀ y, σ (σInv y) = y) →
      (∀ x y, R2 (σ x) (σ y) ↔ R1 x y) →
      (IsSIW R1 → IsSIW R2)) ∧
    (IsActiveOrg AmbivSys (fun x => x = .p ∨ x = .a) ∧
      ¬ IsActiveOrg AmbivSys (fun x => x = .p ∨ x = .b)) := by
  refine ⟨?_, ?_⟩
  · intro X Y R1 R2 σ σInv hL hR hPres ⟨⟨x0, y0, h0⟩, hCont, ⟨x1, x2, y1, h1, hn1⟩⟩
    refine ⟨⟨σ x0, σ y0, (hPres x0 y0).mpr h0⟩, ?_, ⟨σ x1, σ x2, σ y1, (hPres x1 y1).mpr h1, ?_⟩⟩
    · intro y ⟨yNext, hy⟩
      have hx : R1 (σInv y) (σInv yNext) := by
        apply (hPres (σInv y) (σInv yNext)).mp
        rw [hR y, hR yNext]
        exact hy
      obtain ⟨xMid, hxMid, xNext2, hxNext2⟩ := hCont (σInv y) ⟨σInv yNext, hx⟩
      refine ⟨σ xMid, ?_, σ xNext2, (hPres xMid xNext2).mpr hxNext2⟩
      have hBack := (hPres (σInv y) xMid).mpr hxMid
      rw [hR y] at hBack
      exact hBack
    · intro h2
      exact hn1 ((hPres x2 y1).mp h2)
  · exact ⟨v3_ce44_contextual_ambivalence_refutes_intrinsic_labels.1.2,
      v3_ce44_contextual_ambivalence_refutes_intrinsic_labels.2.1.2⟩

/-- Helper relation induced by `transformativeIntel.op`. -/
def transOpRel (u v : TreeNode) : Prop := ∃ p, transformativeIntel.op u p = some v

/-- Helper relation induced by `destructiveIntel.op`. -/
def destOpRel (u v : DestNode) : Prop := ∃ p, destructiveIntel.op u p = some v

/-- W8.2 (`0` axioms — Substrate-Independent Wisdom Evaluative vs. Constitutive Priority Over Intelligence):
    1. Across substrates, `transformativeIntel` realizes `IsSIW transOpRel` while `destructiveIntel`
       realizes `IsGenuineIntel destructiveIntel` WITHOUT `IsSIW destOpRel` (no continuation from `.sink`),
       showing `IsSIW` separates enduring generative intelligence from self-terminating intelligence
       without restricting the invariant definition `InfoOrg`. -/
theorem w8_substrate_independent_wisdom_vs_intelligence_priority :
    (IsGenuineIntel transformativeIntel ∧ IsSIW transOpRel) ∧
    (IsGenuineIntel destructiveIntel ∧ ¬ IsSIW destOpRel) := by
  refine ⟨⟨⟨⟨.root, .right .root, Bool.noConfusion⟩, ⟨.root, .root, .left .root, rfl⟩⟩, ?_⟩,
          ⟨⟨⟨.a, .b, Bool.noConfusion⟩, ⟨.a, .b, .sink, rfl⟩⟩, ?_⟩⟩
  · refine ⟨⟨.root, .left .root, .root, rfl⟩, ?_, ⟨.root, .left .root, .left .root, ⟨.root, rfl⟩, ?_⟩⟩
    · intro x _
      exact ⟨.left x, ⟨.root, rfl⟩, .left (.left x), ⟨.root, rfl⟩⟩
    · rintro ⟨p, hOp⟩
      cases hOp
  · intro ⟨_, hCont, _⟩
    obtain ⟨y, ⟨p, hy⟩, z, ⟨p2, hz⟩⟩ := hCont .a ⟨.sink, .b, rfl⟩
    have hySink : y = .sink := (Option.some.inj hy).symm
    subst hySink
    cases hz

end GRF.SubstrateIndependentWisdom
