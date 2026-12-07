/-
  GRF/ConstitutiveDependence.lean

  Phase N3 — Constitutive Dependence & Honest Priority Boundaries.

  Investigates exact mathematical dependencies among relational fitness
  analogues, consequential differentiation, and informational organization
  without assuming equivalence, hierarchy, or chronological priority:
    1. `n3_nonseparable_entails_mutual_differentiation` (`0` axioms):
       Any rectangularity failure (relational nonseparability witness) strictly
       forces simultaneous consequential differentiation in BOTH participants.
    2. `n3_differentiation_does_not_entail_nonseparability` (`0` axioms):
       Consequential differentiation does NOT force relational nonseparability
       (separable `R_sep` already differentiates `false` from `true`).
    3. `n3_diff_without_nontrivial_organization` (`0` axioms):
       Constructive witness of consequential differentiation without any
       non-empty organizing composition (`op := none`).
    4. Counterexample CE12 (`0` axioms):
       Over the closed compatible system `(G_id, opId)`, admissibility-first
       presentation `G_id` and composition-with-domain presentation `G_from_org`
       are mutually equivalent (`G_from_org ↔ G_id`). Thus formal structure
       on a closed system underdetermines explanatory priority between relational
       fitness and informational organization!

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.Foundations
import GRF.RelationalNonseparability
import GRF.WisdomLogosPolarity

namespace GRF.ConstitutiveDependence

open GRF.Foundations
open GRF.RelationalNonseparability
open GRF.WisdomLogosPolarity

/-- N3.1 (Nonseparability Forces Mutual Differentiation, 0 axioms):
    Any witness breaking rectangularity (`R x₁ y₁ ∧ R x₂ y₂ ∧ ¬ R x₁ y₂`)
    simultaneously forces both `X`-differentiation (`x₁` vs `x₂` at `y₂`)
    and `Y`-differentiation (`y₁` vs `y₂` at `x₁`). -/
theorem n3_nonseparable_entails_mutual_differentiation {X : Type u} {Y : Type v}
    (R : X → Y → Prop) (x₁ x₂ : X) (y₁ y₂ : Y)
    (h11 : R x₁ y₁) (h22 : R x₂ y₂) (hn12 : ¬ R x₁ y₂) :
    ¬ (R x₁ y₂ ↔ R x₂ y₂) ∧ ¬ (R x₁ y₁ ↔ R x₁ y₂) := by
  refine ⟨?_, ?_⟩
  · intro hiff
    exact hn12 (hiff.mpr h22)
  · intro hiff
    exact hn12 (hiff.mp h11)

/-- Simple separable predicate differentiating `(false, false)` from `(true, false)`. -/
def R_sep : Bool → Bool → Prop :=
  fun a b => a = false ∧ b = false

/-- N3.2 (Differentiation Does Not Entail Nonseparability, 0 axioms):
    Product-separable `R_sep` satisfies `IsProductSeparable R_sep` yet still
    supports sharp consequential differentiation (`false` vs `true`). -/
theorem n3_differentiation_does_not_entail_nonseparability :
    IsProductSeparable R_sep ∧ ¬ (R_sep false false ↔ R_sep true false) := by
  refine ⟨⟨fun a => a = false, fun b => b = false, fun _ _ => Iff.rfl⟩, ?_⟩
  intro hiff
  have htrue : R_sep true false := hiff.mp ⟨rfl, rfl⟩
  exact Bool.noConfusion htrue.1

/-- Minimal probe carrier possessing consequential differentiation with everywhere-`none`
    organizing composition. -/
def inertOrg : InfoOrg Bool Bool where
  probe := id
  op := fun _ _ => none

/-- N3.3 (Differentiation Without Compositional Operation, 0 axioms):
    Consequential differentiation does not require a defined organizing binary
    composition `op x y = some z`. -/
theorem n3_diff_without_nontrivial_organization :
    inertOrg.probe false ≠ inertOrg.probe true ∧ ∀ x y : Bool, inertOrg.op x y = none := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro h
  exact Bool.noConfusion h

/-- Generating ternary transition relation directly from compatible organizing law `opId`. -/
def G_from_org : GenRel (Fin 2) (Fin 2) :=
  fun c e c' => c = e ∧ c' = e ∧ opId e e = some e

/-- Counterexample CE12 (0 axioms — Refutes the claim that formal structure on
    a closed compatible system uniquely settles explanatory priority between
    admissibility-first `G_id` and law-with-domain `opId`):
    `G_from_org` (derived from `opId` + domain diagonal `c = e = c'`) is
    extensionally identical (`↔`) to `G_id`. Thus formal compatibility on closed
    systems exhibits mutual inter-definability without deducing asymmetric priority. -/
theorem n3_ce12_fitness_vs_organization_underdetermined_on_closed_system :
    ∀ c e c' : Fin 2, G_from_org c e c' ↔ G_id c e c' := by
  intro ⟨nc, hnc⟩ ⟨ne, hne⟩ ⟨nc', hnc'⟩
  match nc, ne, nc' with
  | 0, 0, 0 =>
    constructor <;> intro _
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  | 1, 1, 1 =>
    constructor <;> intro _
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  | 0, 0, 1 | 1, 1, 0 =>
    constructor
    · rintro ⟨_, h2, _⟩
      exact False.elim (Nat.noConfusion (congrArg Fin.val h2))
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        first
        | exact False.elim (Nat.noConfusion h1)
        | exact False.elim (Nat.noConfusion h2)
        | exact False.elim (Nat.noConfusion h3)
  | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 =>
    constructor
    · rintro ⟨h1, _, _⟩
      exact False.elim (Nat.noConfusion (congrArg Fin.val h1))
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;>
        first | exact False.elim (Nat.noConfusion h1) | exact False.elim (Nat.noConfusion h2)
  | k + 2, _, _ => exact False.elim (Nat.not_le_of_gt hnc (Nat.le_add_left 2 k))
  | _, k + 2, _ => exact False.elim (Nat.not_le_of_gt hne (Nat.le_add_left 2 k))
  | _, _, k + 2 => exact False.elim (Nat.not_le_of_gt hnc' (Nat.le_add_left 2 k))

end GRF.ConstitutiveDependence
