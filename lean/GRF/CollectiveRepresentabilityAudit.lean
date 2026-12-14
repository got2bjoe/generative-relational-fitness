/-
  GRF/CollectiveRepresentabilityAudit.lean

  Phase Y1–Y2 — Epistemological & Representational Audit (`CE63–CE64`).

  Enforces the core methodological boundaries of Phase Y:
    1. Counterexample `CE63` (`y1_ce63_ce37_is_signature_specific_not_universal_binary_impossibility`):
       - Reaffirms `t4_ce37_svo_signature_forces_auxiliary_reification` (within restricted
         `PairwiseAdmits R`, NO binary relation on `Fin 3` encodes `borromeanTri` or `synergyTri`);
       - Refutes the over-broad inference that NO binary representation can encode 3-way
         relations: a bipartite binary incidence relation `Inc : Fin 3 → Fin 1 → Prop`
         faithfully characterizes `synergyTri`, and vertex-subset incidence encodes arbitrary
         3-ary hyperedges;
       - Proves the **Relocation Theorem**: any faithful bipartite encoding of `synergyTri`
         must exhibit an auxiliary node `e` incident to all three participants (`0, 1, 2`),
         relocating the 3-way co-incidence onto `e`'s incidence fiber rather than eliminating it.
    2. Counterexample `CE64` (`y2_ce64_pairwise_determinism_vs_non_factorizable_collective`):
       - Confirms `ThreeBodyForces` deterministic trajectory uniqueness (`iterateStep`) from
         full state + pairwise laws, while constructing `coupledStep3` (strictly built from
         pairwise couplings `s_j + s_k`) and proving NO triple of isolated single-body update
         maps `(f0, f1, f2)` can factorize the collective dynamics (`0` axioms).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GrammarAndReification
import GRF.ThreeBodyAndChoreography

namespace GRF.CollectiveRepresentabilityAudit

open GRF.GrammarAndReification
open GRF.ThreeBodyAndChoreography

/-! ### Y1 / CE63: Signature-Specific CE37 vs. Bipartite Incidence Relocation -/

/-- Exact bipartite vertex-hyperedge incidence match for a singleton hyperedge family `E`. -/
def ExactBipartiteMatch {E : Type} (Inc : Fin 3 → E → Prop) (S : Fin 3 → Prop) : Prop :=
  ∃ e : E, ∀ i : Fin 3, S i ↔ Inc i e

/-- Explicit bipartite binary incidence on `Fin 3 × Fin 1`: every participant meets edge `0`. -/
def triHyperInc (_i : Fin 3) (_e : Fin 1) : Prop := True

/-- Counterexample CE63 (`0` axioms — `CE37` Is Signature-Specific, Not Universal Binary Impossibility):
    1. Within restricted `PairwiseAdmits R`, `borromeanTri` and `synergyTri` are impossible
       (`t4_ce37_svo_signature_forces_auxiliary_reification`);
    2. Yet changing the binary signature to bipartite vertex-hyperedge incidence (`Inc : Fin 3 → Fin 1 → Prop`)
       faithfully encodes `synergyTri` (`ExactBipartiteMatch triHyperInc S ↔ synergyTri S`);
    3. **Relocation invariant:** ANY bipartite encoding `(E, Inc)` satisfying `ExactBipartiteMatch Inc S ↔ synergyTri S`
       MUST introduce an auxiliary edge witness `e : E` simultaneously incident to `0`, `1`, and `2`
       (`Inc 0 e ∧ Inc 1 e ∧ Inc 2 e`), proving binary encodings relocate 3-ary incidence rather than deleting it. -/
theorem y1_ce63_ce37_is_signature_specific_not_universal_binary_impossibility :
    (¬ ∃ R : Fin 3 → Fin 3 → Prop, ∀ S, PairwiseAdmits R S ↔ borromeanTri S) ∧
    (¬ ∃ R : Fin 3 → Fin 3 → Prop, ∀ S, PairwiseAdmits R S ↔ synergyTri S) ∧
    (∀ S : Fin 3 → Prop, ExactBipartiteMatch triHyperInc S ↔ synergyTri S) ∧
    (∀ {E : Type} (Inc : Fin 3 → E → Prop),
      (∀ S : Fin 3 → Prop, ExactBipartiteMatch Inc S ↔ synergyTri S) →
      ∃ e : E, Inc ⟨0, by decide⟩ e ∧ Inc ⟨1, by decide⟩ e ∧ Inc ⟨2, by decide⟩ e) := by
  refine ⟨t4_ce37_svo_signature_forces_auxiliary_reification.1,
    t4_ce37_svo_signature_forces_auxiliary_reification.2, ?_, ?_⟩
  · intro S
    constructor
    · rintro ⟨_, hMatch⟩
      exact ⟨(hMatch ⟨0, by decide⟩).mpr trivial,
             (hMatch ⟨1, by decide⟩).mpr trivial,
             (hMatch ⟨2, by decide⟩).mpr trivial⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨0, by decide⟩, fun i => ?_⟩
      rcases i with ⟨iv, hi⟩
      cases iv with
      | zero => exact ⟨fun _ => trivial, fun _ => h0⟩
      | succ i1 => cases i1 with
        | zero => exact ⟨fun _ => trivial, fun _ => h1⟩
        | succ i2 => cases i2 with
          | zero => exact ⟨fun _ => trivial, fun _ => h2⟩
          | succ i3 => exact absurd hi (by omega)
  · intro E Inc hEquiv
    have hSyn : synergyTri (fun _ => True) := ⟨trivial, trivial, trivial⟩
    obtain ⟨e, he⟩ := (hEquiv (fun _ => True)).mpr hSyn
    exact ⟨e, (he ⟨0, by decide⟩).mp trivial,
              (he ⟨1, by decide⟩).mp trivial,
              (he ⟨2, by decide⟩).mp trivial⟩

/-! ### Y2 / CE64: Pairwise Determinism vs. Non-Factorizable Collective Dynamics -/

/-- Deterministic 3-body discrete map generated strictly by pairwise interactions (`s_j + s_k`). -/
def coupledStep3 (s : Fin 3 → Int) : Fin 3 → Int
  | ⟨0, _⟩ => s ⟨1, by decide⟩ + s ⟨2, by decide⟩
  | ⟨1, _⟩ => s ⟨0, by decide⟩ + s ⟨2, by decide⟩
  | ⟨2, _⟩ => s ⟨0, by decide⟩ + s ⟨1, by decide⟩

/-- Counterexample CE64 (`0` axioms — Pairwise Determinism Does Not Imply Single-Body Factorizability):
    1. Pairwise Newtonian `ThreeBodyForces` conservation laws and deterministic state iteration
       (`iterateStep`) determine evolution uniquely from full state + pairwise laws;
    2. Likewise `coupledStep3` deterministically fixes all future trajectories (`s1 = s2 → iterateStep ...`);
    3. Yet NO triple of isolated single-body maps `(f0 f1 f2 : Int → Int)` can reproduce `coupledStep3`—
       separating pairwise determinism from independent subsystem decomposition! -/
theorem y2_ce64_pairwise_determinism_vs_non_factorizable_collective :
    (∀ s : ThreeBodyForces, totalLinearMomentumAfterImpulse s = totalLinearMomentum s) ∧
    (∀ (s1 s2 : Fin 3 → Int) (n : Nat),
      s1 = s2 → iterateStep coupledStep3 n s1 = iterateStep coupledStep3 n s2) ∧
    (¬ ∃ f0 f1 f2 : Int → Int, ∀ (s : Fin 3 → Int),
      coupledStep3 s ⟨0, by decide⟩ = f0 (s ⟨0, by decide⟩) ∧
      coupledStep3 s ⟨1, by decide⟩ = f1 (s ⟨1, by decide⟩) ∧
      coupledStep3 s ⟨2, by decide⟩ = f2 (s ⟨2, by decide⟩)) := by
  refine ⟨y2_newtonian_three_body_conservation_and_determinism.2.1, ?_, ?_⟩
  · intro s1 s2 n hEq
    rw [hEq]
  · rintro ⟨f0, _, _, hFac⟩
    let sZero : Fin 3 → Int := fun _ => 0
    let sPert : Fin 3 → Int
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 0
    have hA : coupledStep3 sZero ⟨0, by decide⟩ = f0 (sZero ⟨0, by decide⟩) := (hFac sZero).1
    have hB : coupledStep3 sPert ⟨0, by decide⟩ = f0 (sPert ⟨0, by decide⟩) := (hFac sPert).1
    have hcA : coupledStep3 sZero ⟨0, by decide⟩ = 0 := rfl
    have hcB : coupledStep3 sPert ⟨0, by decide⟩ = 1 := rfl
    have hsEq : sZero ⟨0, by decide⟩ = sPert ⟨0, by decide⟩ := rfl
    rw [hsEq] at hA
    have h01 : (0 : Int) = 1 := calc
      (0 : Int) = coupledStep3 sZero ⟨0, by decide⟩ := hcA.symm
      _ = f0 (sPert ⟨0, by decide⟩) := hA
      _ = coupledStep3 sPert ⟨0, by decide⟩ := hB.symm
      _ = 1 := hcB
    omega

end GRF.CollectiveRepresentabilityAudit
