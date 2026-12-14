/-
  GRF/CollectiveInformationAndObstruction.lean

  Phase Y6–Y7 — Collective Information Constitution (`CE65`) and Local-to-Global Obstruction
  Interface vs. Structural Class Separation (`CE66`).

  Addresses Phase Y6 and Y7 rigorously (`0` `Classical.choice`):
    1. Counterexample `CE65` (`y6_ce65_projection_loss_vs_constitutive_differentiation`):
       Separates two distinct phenomena often conflated in information discussions:
       - **Projection loss (`XOR`):** Marginal single-source descriptions yield `1 = 1` uniform
         counts (`0` mutual information) by discarding joint synergy already encoded in `xorTarget`
         (projection loss ≠ ontological creation);
       - **Constitutive admissibility difference:** Holding the exact same carrier `Bool` and
         participation set `Bool` fixed, switching relational admissibility from totally permissive
         `flatUniformGRF` (`0` differentiating pairs) to selective `xorConstitutedGRF` creates
         differentiation (`Differentiates`) absent before relational fitting!
    2. Theorem `y7_local_to_global_obstruction_common_interface`:
       Defines a shared obstruction interface `HasLocalGlobalGap` and proves it unifies
       Abramsky–Brandenburger Specker sheaf contextuality AND Borromean binding inversion.
    3. Counterexample `CE66` (`y7_ce66_obstruction_classes_are_structurally_distinct`):
       Proves that downward-hereditary sheaf obstructions (all pairs admissible, full triple
       forbidden) and upward-emergent Borromean obstructions (no proper pair bound, full triple
       bound) CANNOT be bridged by ANY inclusion-preserving bijection on `Sub3`—refuting the
       claim that all local-to-global obstructions collapse into a single uniform mechanism!

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.HigherOrderAndSheafContextuality
import GRF.ThreeBodyAndChoreography

namespace GRF.CollectiveInformationAndObstruction

open GRF.GRFWorldCore
open GRF.HigherOrderAndSheafContextuality
open GRF.ThreeBodyAndChoreography

/-! ### Y6 / CE65: Projection Loss vs. Constitutive Relational Differentiation -/

/-- `xorConstitutedGRF`: state `s : Bool` transitions to `xor s p` under participation `p : Bool`. -/
def xorConstitutedGRF : GRFSpace Bool Bool where
  Fit s p s' := xor s p = s'

/-- `flatUniformGRF`: completely permissive incidence on the identical carrier/participation types. -/
def flatUniformGRF : GRFSpace Bool Bool where
  Fit _ _ _ := True

/-- Counterexample CE65 (`0` axioms — Projection Loss ≠ Ontological Creation, vs. Constitutive Context):
    1. On `xorTarget`, single-variable marginals have uniform count `1 = 1` (loss under projection),
       while joint `(x1, x2)` uniquely fixes `y` (the information already exists in the joint map);
    2. On identical `(Bool, Bool)` spaces, `xorConstitutedGRF` constitutes genuine consequential
       differentiation (`Differentiates xorConstitutedGRF false false true`), whereas permissive
       `flatUniformGRF` eliminates ALL differentiation (`∀ s p q, ¬ Differentiates flatUniformGRF s p q`). -/
theorem y6_ce65_projection_loss_vs_constitutive_differentiation :
    ((∀ x1 y : Bool, countMarginalX1 x1 y = 1) ∧
     (∀ x1 x2 : Bool, ∃ y : Bool, xorTarget x1 x2 = y ∧ ∀ y', xorTarget x1 x2 = y' → y' = y)) ∧
    Differentiates xorConstitutedGRF false false true ∧
    (∀ s p q : Bool, ¬ Differentiates flatUniformGRF s p q) := by
  refine ⟨⟨y6_xor_pure_informational_synergy.1, y6_xor_pure_informational_synergy.2.2⟩,
    ⟨false, rfl, fun h => Bool.noConfusion h⟩, ?_⟩
  intro s p q ⟨w', _, hNot⟩
  exact hNot trivial

/-! ### Y7: Local-to-Global Obstruction Interface & Obstruction-Class Separation (`CE66`) -/

/-- Abstract local-to-global gap interface: every local unit admits realization, while no
    global entity reconciles or avoids the complementary threshold. -/
def HasLocalGlobalGap {L G : Type} (LocalOK : L → Prop) (GlobalOK : G → Prop) : Prop :=
  (∀ l : L, LocalOK l) ∧ (∀ g : G, ¬ GlobalOK g)

/-- Two-body non-binding descriptor for `Fin 3` pairs of configurations `(a, b : Int)`. -/
def TwoBodyUnbound (idx : Fin 3) (ab : Int × Int) : Prop :=
  match idx with
  | ⟨0, _⟩ => 0 ≤ borromeanEnergy ab.1 ab.2 0
  | ⟨1, _⟩ => 0 ≤ borromeanEnergy ab.1 0 ab.2
  | ⟨2, _⟩ => 0 ≤ borromeanEnergy 0 ab.1 ab.2

/-- Witness that the triple `(1, 1, 1)` fails the universal unbound invariant (`E < 0`). -/
def FailsTripleUnbound (t : Int × Int × Int) : Prop :=
  t = (1, 1, 1) ∧ 0 ≤ borromeanEnergy t.1 t.2.1 t.2.2

/-- Y7 (`0` axioms — Shared Local-to-Global Obstruction Interface):
    Both Abramsky–Brandenburger Specker sheaf contextuality (pairwise local sections exist across
    all `3` contexts, zero global assignments) AND Borromean binding inversion (all 2-body pairs
    stay unbound `0 ≤ E`, yet collective `(1, 1, 1)` violates `0 ≤ E`) instantiate `HasLocalGlobalGap`. -/
theorem y7_local_to_global_obstruction_common_interface :
    HasLocalGlobalGap (fun c : SpeckerCtx => ∃ a b : Bool, LocalSectionValid c a b) GlobalSpeckerSection ∧
    HasLocalGlobalGap (fun p : Fin 3 × Int × Int => TwoBodyUnbound p.1 p.2) FailsTripleUnbound := by
  refine ⟨y7_abramsky_brandenburger_specker_sheaf_obstruction, ⟨?_, ?_⟩⟩
  · intro ⟨idx, a, b⟩
    rcases idx with ⟨iv, hi⟩
    cases iv with
    | zero => exact y4_borromean_binding_and_discrete_scaling.1 a b
    | succ i1 => cases i1 with
      | zero => exact y4_borromean_binding_and_discrete_scaling.2.1 a b
      | succ i2 => cases i2 with
        | zero => exact y4_borromean_binding_and_discrete_scaling.2.2.1 a b
        | succ i3 => exact absurd hi (by omega)
  · rintro t ⟨rfl, hGe⟩
    dsimp at hGe
    have hLt : borromeanEnergy 1 1 1 < 0 := y4_borromean_binding_and_discrete_scaling.2.2.2.1.2
    omega

/-- Downward-hereditary Specker sheaf admissibility on `Sub3`: every subset EXCEPT `{true, true, true}`. -/
def SpeckerFamily (s : Sub3) : Prop :=
  s ≠ ⟨true, true, true⟩

/-- Upward-emergent Borromean bound family on `Sub3`: ONLY the full triple `{true, true, true}`. -/
def BorromeanFamily (s : Sub3) : Prop :=
  s = ⟨true, true, true⟩

/-- Inclusion relation `s1 ⊆ s2` on subsets `Sub3`. -/
def sub3Le (s1 s2 : Sub3) : Prop :=
  (s1.m0 = true → s2.m0 = true) ∧
  (s1.m1 = true → s2.m1 = true) ∧
  (s1.m2 = true → s2.m2 = true)

/-- Counterexample CE66 (`0` axioms — Local-to-Global Obstruction Classes Are Structurally Distinct):
    Downward-hereditary sheaf contextuality (`SpeckerFamily`) and upward-emergent Borromean binding
    (`BorromeanFamily`) are strictly non-equivalent under ANY order-preserving bijection `σ : Sub3 → Sub3`
    (in fact `SpeckerFamily` holds on `7` subsets including empty `{false, false, false}`, whereas
    `BorromeanFamily` holds ONLY on the maximal element `{true, true, true}`, preserving no order map!). -/
theorem y7_ce66_obstruction_classes_are_structurally_distinct :
    (SpeckerFamily ⟨false, false, false⟩ ∧ SpeckerFamily ⟨true, true, false⟩ ∧ ¬ SpeckerFamily ⟨true, true, true⟩) ∧
    (¬ BorromeanFamily ⟨false, false, false⟩ ∧ ¬ BorromeanFamily ⟨true, true, false⟩ ∧ BorromeanFamily ⟨true, true, true⟩) ∧
    (¬ ∃ (σ : Sub3 → Sub3) (σInv : Sub3 → Sub3),
      (∀ x, σInv (σ x) = x) ∧
      (∀ y, σ (σInv y) = y) ∧
      (∀ x, SpeckerFamily x ↔ BorromeanFamily (σ x))) := by
  refine ⟨⟨fun h => Bool.noConfusion (congrArg Sub3.m0 h),
    fun h => Bool.noConfusion (congrArg Sub3.m2 h), fun h => h rfl⟩,
    ⟨fun h => Bool.noConfusion (congrArg Sub3.m0 h),
     fun h => Bool.noConfusion (congrArg Sub3.m2 h), rfl⟩, ?_⟩
  rintro ⟨σ, σInv, hL, _, hEq⟩
  let empty3 : Sub3 := ⟨false, false, false⟩
  let pair01 : Sub3 := ⟨true, true, false⟩
  have h1 : σ empty3 = ⟨true, true, true⟩ := (hEq empty3).mp (fun h => Bool.noConfusion (congrArg Sub3.m0 h))
  have h2 : σ pair01 = ⟨true, true, true⟩ := (hEq pair01).mp (fun h => Bool.noConfusion (congrArg Sub3.m2 h))
  have hSame : σ empty3 = σ pair01 := h1.trans h2.symm
  have hOrig : empty3 = pair01 := calc
    empty3 = σInv (σ empty3) := (hL empty3).symm
    _ = σInv (σ pair01) := congrArg σInv hSame
    _ = pair01 := hL pair01
  exact Bool.noConfusion (congrArg Sub3.m0 hOrig)

end GRF.CollectiveInformationAndObstruction
