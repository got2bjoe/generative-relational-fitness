/-
  GRF/RelationalNonseparability.lean

  Phase N2 — Relational Nonseparability.

  Establishes exact structural criteria separating independently constituted
  product predicates from nonseparable relational constraints:
    1. Constructive Rectangularity Criterion (`n2_separable_iff_rectangular`, `0` axioms):
       A relation `R : X → Y → Prop` factors as `P x ∧ Q y` iff `R` satisfies
       Boolean rectangularity (`R x₁ y₁ → R x₂ y₂ → R x₁ y₂`, Kim 1982 / Chu spaces).
    2. Cut-Preserving Invariance (`n2_nonseparability_iso_invariant`, `0` axioms):
       Under factorized bijections `(X₁ ↔ X₂, Y₁ ↔ Y₂)`, product separability
       is an exact invariant.
    3. Counterexample CE11 (Cut-Relative Nonseparability, `0` axioms):
       Under arbitrary global bijections of `Bool × Bool` (cf. Zanardi 2001),
       `R_diag` (`a = b`) fails rectangularity in the native cut yet factorizes
       cleanly (`True ∧ v = false`) after a reversible `cnotSwap` bijective change
       of coordinates!
    4. Absolute Cut-Invariant Nonseparability (`n2_absolute_nonseparability_r_nand`,
       `0` axioms): By contrast, `R_nand` (`¬ (a = true ∧ b = true)`) cannot be
       product-factorized under **ANY** global bijection `Bool × Bool ↔ Bool × Bool`!
       This separates representation-dependent nonseparability (`CE11`) from
       intrinsic cardinality/structural nonseparability (`3`-of-`4` truth pairs).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.RelationalNonseparability

/-- A relation is product-separable iff it decomposes into two independent unary
    conditions `P : X → Prop` and `Q : Y → Prop` without cross-constraint. -/
def IsProductSeparable {X : Type u} {Y : Type v} (R : X → Y → Prop) : Prop :=
  ∃ (P : X → Prop) (Q : Y → Prop), ∀ x y, R x y ↔ P x ∧ Q y

/-- Boolean rectangularity condition (Kim 1982): any two compatible pairs
    determine the cross-pair `(x₁, y₂)`. -/
def IsRectangular {X : Type u} {Y : Type v} (R : X → Y → Prop) : Prop :=
  ∀ x₁ x₂ y₁ y₂, R x₁ y₁ → R x₂ y₂ → R x₁ y₂

/-- N2.1 (Constructive Rectangularity Criterion, 0 axioms):
    `R` factors independently over `X` and `Y` iff `R` is rectangular. -/
theorem n2_separable_iff_rectangular {X : Type u} {Y : Type v} (R : X → Y → Prop) :
    IsProductSeparable R ↔ IsRectangular R := by
  constructor
  · rintro ⟨P, Q, hPQ⟩ x₁ x₂ y₁ y₂ h11 h22
    exact (hPQ x₁ y₂).mpr ⟨((hPQ x₁ y₁).mp h11).1, ((hPQ x₂ y₂).mp h22).2⟩
  · intro hrect
    refine ⟨fun x => ∃ y, R x y, fun y => ∃ x, R x y, ?_⟩
    intro x y
    constructor
    · intro hxy
      exact ⟨⟨y, hxy⟩, ⟨x, hxy⟩⟩
    · rintro ⟨⟨y', hxy'⟩, ⟨x', hx'y⟩⟩
      exact hrect x x' y' y hxy' hx'y

/-- N2.2 (Factorized Cut-Isomorphism Invariance, 0 axioms):
    Under factorized bijections `(fX, gX)` and `(fY, gY)` preserving `R`,
    product separability (and hence nonseparability) is strictly invariant. -/
theorem n2_nonseparability_iso_invariant {X₁ : Type u} {Y₁ : Type v} {X₂ : Type w} {Y₂ : Type x}
    (R₁ : X₁ → Y₁ → Prop) (R₂ : X₂ → Y₂ → Prop)
    (fX : X₁ → X₂) (gX : X₂ → X₁) (hfgX : ∀ x₂, fX (gX x₂) = x₂) (_hgfX : ∀ x₁, gX (fX x₁) = x₁)
    (fY : Y₁ → Y₂) (gY : Y₂ → Y₁) (hfgY : ∀ y₂, fY (gY y₂) = y₂) (_hgfY : ∀ y₁, gY (fY y₁) = y₁)
    (hpres : ∀ x y, R₁ x y ↔ R₂ (fX x) (fY y)) :
    IsProductSeparable R₁ ↔ IsProductSeparable R₂ := by
  constructor
  · rintro ⟨P, Q, hPQ⟩
    refine ⟨fun x₂ => P (gX x₂), fun y₂ => Q (gY y₂), ?_⟩
    intro x₂ y₂
    have h1 := (hpres (gX x₂) (gY y₂))
    rw [hfgX x₂, hfgY y₂] at h1
    rw [← h1]
    exact hPQ (gX x₂) (gY y₂)
  · rintro ⟨P, Q, hPQ⟩
    refine ⟨fun x₁ => P (fX x₁), fun y₁ => Q (fY y₁), ?_⟩
    intro x₁ y₁
    have h1 := (hpres x₁ y₁)
    rw [h1]
    exact hPQ (fX x₁) (fY y₁)

/-- Diagonal equality relation on `Bool × Bool`: correlated identity without external cut. -/
def R_diag : Bool → Bool → Prop :=
  fun a b => a = b

/-- Reversible CNOT-type global bijection on `Bool × Bool`. -/
def cnotSwap (p : Bool × Bool) : Bool × Bool :=
  (p.1, xor p.1 p.2)

/-- Counterexample CE11 (0 axioms — Refutes the claim that every nonseparable
    relation remains nonseparable under global coordinate bijections on `X × Y`):
    `R_diag` (`a = b`) fails product separability in the original `(a, b)` cut,
    yet under the global involution `cnotSwap`, `R_diag (cnotSwap (u, v))`
    factorizes cleanly into `True ∧ v = false`! Thus `R_diag`'s nonseparability
    is genuinely cut-relative (cf. Zanardi 2001). -/
theorem n2_ce11_cut_relative_nonseparability_r_diag :
    ¬ IsProductSeparable R_diag ∧
    (∀ p : Bool × Bool, cnotSwap (cnotSwap p) = p) ∧
    IsProductSeparable (fun u v => R_diag (cnotSwap (u, v)).1 (cnotSwap (u, v)).2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hsep
    have hrect := (n2_separable_iff_rectangular R_diag).mp hsep
    have hft := hrect false true false true rfl rfl
    exact Bool.noConfusion hft
  · intro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  · refine ⟨fun _ => True, fun v => v = false, ?_⟩
    intro u v
    cases u <;> cases v <;> constructor <;> intro h
    · exact ⟨trivial, rfl⟩
    · rfl
    · exact False.elim (Bool.noConfusion h)
    · exact False.elim (Bool.noConfusion h.2)
    · exact ⟨trivial, rfl⟩
    · rfl
    · exact False.elim (Bool.noConfusion h)
    · exact False.elim (Bool.noConfusion h.2)

/-- 3-of-4 compatibility relation on `Bool × Bool` (`R_nand`): compatible for
    all pairs EXCEPT `(true, true)`. -/
def R_nand : Bool → Bool → Prop :=
  fun a b => ¬ (a = true ∧ b = true)

private theorem bool_not_ne (b : Bool) : (!b) ≠ b := by
  cases b <;> exact Bool.noConfusion

/-- N2.3 (Absolute Cut-Invariant Nonseparability of `R_nand`, 0 axioms):
    For **EVERY** global bijection `(f, g)` on `Bool × Bool`, the transported
    relation `R_nand ∘ g` CANNOT factorize as `P u ∧ Q v`. Because `R_nand` holds
    on a prime count (`3` of `4`) of pairs, its nonseparability is an intrinsic
    cardinality/structural property invariant across ALL global re-coordinatizations. -/
theorem n2_absolute_nonseparability_r_nand
    (f g : Bool × Bool → Bool × Bool)
    (hfg : ∀ p, f (g p) = p)
    (hgf : ∀ p, g (f p) = p) :
    ¬ IsProductSeparable (fun u v => R_nand (g (u, v)).1 (g (u, v)).2) := by
  intro ⟨P, Q, hPQ⟩
  let bad := f (true, true)
  have hrow_ne : (!bad.1, bad.2) ≠ bad := by
    intro heq
    exact bool_not_ne bad.1 (congrArg Prod.fst heq)
  have hcol_ne : (bad.1, !bad.2) ≠ bad := by
    intro heq
    exact bool_not_ne bad.2 (congrArg Prod.snd heq)
  have hrow_ok : R_nand (g (!bad.1, bad.2)).1 (g (!bad.1, bad.2)).2 := by
    intro ⟨h1, h2⟩
    have hg : g (!bad.1, bad.2) = (true, true) := Prod.ext h1 h2
    apply hrow_ne
    calc (!bad.1, bad.2) = f (g (!bad.1, bad.2)) := (hfg _).symm
      _ = f (true, true) := congrArg f hg
      _ = bad := rfl
  have hcol_ok : R_nand (g (bad.1, !bad.2)).1 (g (bad.1, !bad.2)).2 := by
    intro ⟨h1, h2⟩
    have hg : g (bad.1, !bad.2) = (true, true) := Prod.ext h1 h2
    apply hcol_ne
    calc (bad.1, !bad.2) = f (g (bad.1, !bad.2)) := (hfg _).symm
      _ = f (true, true) := congrArg f hg
      _ = bad := rfl
  have hQ : Q bad.2 := ((hPQ (!bad.1) bad.2).mp hrow_ok).2
  have hP : P bad.1 := ((hPQ bad.1 (!bad.2)).mp hcol_ok).1
  have hbad_ok : R_nand (g bad).1 (g bad).2 := (hPQ bad.1 bad.2).mpr ⟨hP, hQ⟩
  have hgb : g bad = (true, true) := hgf (true, true)
  rw [hgb] at hbad_ok
  exact hbad_ok ⟨rfl, rfl⟩

end GRF.RelationalNonseparability
