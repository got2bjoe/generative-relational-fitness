/-
  GRF/RelativeFundamentality.lean

  Phase W1 & W5 — Formalizing Relative Fundamentality & Fundamentality Without Absolutism.

  Distinguishes 7 foundational dependency concepts without presupposing substance,
  chronological precedence, single linear hierarchies, or an ultimate absolute bottom:
    - Logical dependency (`LogDep`)
    - Constitutive priority (`ConstPrior`)
    - Mutual constitution (`MutConst`)
    - Explanatory priority relative to equivalence (`ExplPrior`)
    - Temporal precedence (`TempPrec`)
    - Absolute ontological primacy (`AbsPrimary`)
    - Relative fundamentality without absolutism (`RelFundWithoutAbs`)

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. `w1_seven_way_fundamentality_separation`:
       Irreflexivity & transitivity of `ConstPrior`, strict separation of `MutConst` from
       `ConstPrior`, atemporal priority (`tA = tB = 0`), and `ExplPrior` without `ConstPrior`.
    2. `w5_relative_fundamentality_without_absolutism`:
       Infinite descending tower `DescendingLayer` proving `RelFundWithoutAbs 1 0` alongside
       total absence of any ultimate bottom (`∀ k, ¬ AbsPrimary DescendingLayer k`), universal
       bijection invariance of `ConstPrior`, and genuine non-linear incomparable branches.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.RelativeFundamentality

/-- Logical dependency: wherever phenomenon `B` obtains, `A` obtains (`B ⊆ A`). -/
def LogDep {M : Type} (A B : M → Prop) : Prop :=
  ∀ m, B m → A m

/-- Strict constitutive priority: `B` depends logically on `A`, and `A` strictly exceeds `B`. -/
def ConstPrior {M : Type} (A B : M → Prop) : Prop :=
  (∀ m, B m → A m) ∧ (∃ m, A m ∧ ¬ B m)

/-- Mutual constitution: `A` and `B` obtain co-extensively without one-way asymmetry. -/
def MutConst {M : Type} (A B : M → Prop) : Prop :=
  ∀ m, A m ↔ B m

/-- Explanatory priority relative to an observational equivalence `Eqv`:
    `A` explains a distinction between `m1, m2` that `Eqv` leaves indistinguishable. -/
def ExplPrior {M : Type} (A : M → Prop) (Eqv : M → M → Prop) : Prop :=
  ∃ m1 m2, Eqv m1 m2 ∧ A m1 ∧ ¬ A m2

/-- Temporal precedence between timestamps `tA` and `tB`. -/
def TempPrec (tA tB : Nat) : Prop :=
  tA < tB

/-- Absolute ontological primacy in an indexed family `Fam`: `i0` is constitutively prior
    to EVERY distinct index `j ≠ i0` (an ultimate foundational floor). -/
def AbsPrimary {I M : Type} (Fam : I → M → Prop) (i0 : I) : Prop :=
  ∀ j, j ≠ i0 → ConstPrior (Fam i0) (Fam j)

/-- Relative fundamentality without absolutism: `iA` is strictly prior to `iB`,
    while itself constitutively depending on a deeper condition `iD`. -/
def RelFundWithoutAbs {I M : Type} (Fam : I → M → Prop) (iA iB : I) : Prop :=
  ConstPrior (Fam iA) (Fam iB) ∧ ∃ iD, ConstPrior (Fam iD) (Fam iA)

/-- Witness carrier for W1 separation: two distinct configurations `.e0, .e1`. -/
inductive EvalNode
  | e0
  | e1

/-- Equivalency class collapsing `.e0` and `.e1` together (`EvalEqv` treats both symmetrically). -/
def EvalEqv (_ _ : EvalNode) : Prop := True

/-- Property `EvalA` selects `.e0` only; property `BaseB` selects `.e1` only (incomparable,
    yet `EvalA` explains `.e0` vs `.e1` across `EvalEqv` without `ConstPrior EvalA BaseB`). -/
def EvalA : EvalNode → Prop
  | .e0 => True
  | .e1 => False

def BaseB : EvalNode → Prop
  | .e0 => False
  | .e1 => True

/-- W1.1 (`0` axioms — Seven-Way Separation of Fundamentality & Dependency Relations):
    1. `ConstPrior` is strictly irreflexive and transitive;
    2. `MutConst A B` implies symmetric `LogDep` yet strictly excludes `ConstPrior`;
    3. Atemporal priority holds at identical timestamps `(0, 0)` where `¬ TempPrec 0 0`;
    4. `ExplPrior EvalA EvalEqv` holds even while `ConstPrior EvalA BaseB` fails (`BaseB .e1 ∧ ¬ EvalA .e1`). -/
theorem w1_seven_way_fundamentality_separation :
    (∀ {M : Type} (A : M → Prop), ¬ ConstPrior A A) ∧
    (∀ {M : Type} (A B C : M → Prop), ConstPrior A B → ConstPrior B C → ConstPrior A C) ∧
    (∀ {M : Type} (A B : M → Prop), MutConst A B → LogDep A B ∧ LogDep B A ∧ ¬ ConstPrior A B ∧ ¬ ConstPrior B A) ∧
    (ConstPrior EvalA (fun _ : EvalNode => False) ∧ ¬ TempPrec 0 0) ∧
    (ExplPrior EvalA EvalEqv ∧ ¬ ConstPrior EvalA BaseB) := by
  refine ⟨?_, ?_, ?_, ⟨⟨fun _ h => h.elim, .e0, trivial, id⟩, Nat.lt_irrefl 0⟩, ?_⟩
  · intro M A ⟨_, m, hm, hNot⟩
    exact hNot hm
  · intro M A B C ⟨hAB, x, hxA, hxNotB⟩ ⟨hBC, _⟩
    exact ⟨fun m hmC => hAB m (hBC m hmC), x, hxA, fun hxC => hxNotB (hBC x hxC)⟩
  · intro M A B hMut
    refine ⟨fun m hmB => (hMut m).mpr hmB, fun m hmA => (hMut m).mp hmA, ?_, ?_⟩
    · rintro ⟨_, m, hmA, hmNotB⟩
      exact hmNotB ((hMut m).mp hmA)
    · rintro ⟨_, m, hmB, hmNotA⟩
      exact hmNotA ((hMut m).mpr hmB)
  · refine ⟨⟨.e0, .e1, trivial, trivial, id⟩, ?_⟩
    rintro ⟨hDep, _⟩
    exact hDep .e1 trivial

/-- Non-well-founded descending chain of enabling scopes over `Nat`: `x ≤ k`. -/
def DescendingLayer (k x : Nat) : Prop :=
  x ≤ k

/-- Non-linear partial branching over `Node3` for W5 non-hierarchical fundamentality check. -/
inductive Node3
  | base
  | left
  | right

def BranchL : Node3 → Prop
  | .base => True
  | .left => True
  | .right => False

def BranchR : Node3 → Prop
  | .base => True
  | .left => False
  | .right => True

def BaseOnly : Node3 → Prop
  | .base => True
  | .left => False
  | .right => False

/-- W5.1 (`0` axioms — Relative Fundamentality Without Absolutism, Rep-Invariance & Branching):
    1. Every step `k + 1` in `DescendingLayer` is strictly constitutively prior to `k`;
    2. Level `1` stands in `RelFundWithoutAbs DescendingLayer 1 0` (more fundamental than `0`,
       yet constitutively dependent on `2`);
    3. NO absolute bottom exists (`∀ k, ¬ AbsPrimary DescendingLayer k`);
    4. Any bijection `(f, g)` preserves `ConstPrior` universally across representations;
    5. `BranchL` and `BranchR` both sit strictly below `BaseOnly` while being mutually incomparable
       (`¬ LogDep BranchL BranchR ∧ ¬ LogDep BranchR BranchL`), proving relative fundamentality
       need not form a single linear hierarchy. -/
theorem w5_relative_fundamentality_without_absolutism :
    (∀ k : Nat, ConstPrior (DescendingLayer (k + 1)) (DescendingLayer k)) ∧
    RelFundWithoutAbs DescendingLayer 1 0 ∧
    (∀ k : Nat, ¬ AbsPrimary DescendingLayer k) ∧
    (∀ {M1 M2 : Type} (f : M1 → M2) (g : M2 → M1),
      (∀ m1, g (f m1) = m1) →
      ∀ (A B : M1 → Prop), ConstPrior A B →
        ConstPrior (fun m2 => A (g m2)) (fun m2 => B (g m2))) ∧
    (ConstPrior BranchL BaseOnly ∧ ConstPrior BranchR BaseOnly ∧
      ¬ LogDep BranchL BranchR ∧ ¬ LogDep BranchR BranchL) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨fun x hx => Nat.le_succ_of_le hx, k + 1, Nat.le_refl (k + 1), ?_⟩
    exact Nat.not_succ_le_self k
  · refine ⟨⟨fun x hx => Nat.le_succ_of_le hx, 1, Nat.le_refl 1, Nat.not_succ_le_self 0⟩,
      2, ⟨fun x hx => Nat.le_succ_of_le hx, 2, Nat.le_refl 2, Nat.not_succ_le_self 1⟩⟩
  · intro k hAbs
    have hPrior := hAbs (k + 1) (fun hEq => Nat.not_succ_le_self k (Nat.le_of_eq hEq))
    exact Nat.not_succ_le_self k (hPrior.1 (k + 1) (Nat.le_refl (k + 1)))
  · intro M1 M2 f g hLeft A B ⟨hDep, m, hmA, hmNotB⟩
    refine ⟨fun m2 hm2 => hDep (g m2) hm2, f m, ?_, ?_⟩
    · dsimp
      rw [hLeft m]
      exact hmA
    · intro hmB
      rw [hLeft m] at hmB
      exact hmNotB hmB
  · refine ⟨⟨?_, .left, trivial, id⟩, ⟨?_, .right, trivial, id⟩, ?_, ?_⟩
    · intro x hx; cases x <;> first | exact trivial | exact False.elim hx
    · intro x hx; cases x <;> first | exact trivial | exact False.elim hx
    · intro hDep
      exact hDep .right trivial
    · intro hDep
      exact hDep .left trivial

end GRF.RelativeFundamentality
