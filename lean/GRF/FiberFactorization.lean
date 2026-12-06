/-
  GRF/FiberFactorization.lean

  Machine-checked proofs of Phases J1 & K1:
    - General Fiber Non-Factorization (constructive on `Quot`, ZERO Classical.choice)
    - Surjective Factorization (classical `Classical.choice` footprint exposed explicitly!)
    - Pure constructive refutation via a single split fiber (`0 axioms`)
    - Pure constructive atomic exhaustion via left inverse (`0 axioms`)
    - Exact finite witnesses (`Fin 4` split fiber vs. `4x4` separating Chu dual)

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.FiberFactorization

/-- Equivalence kernel induced by an observational projection `q : X → Q`. -/
def KernelRel {X : Type u} {Q : Type v} (q : X → Q) (x y : X) : Prop :=
  q x = q y

/-- Constructive surjectivity predicate (without importing `Function.Surjective`). -/
def IsSurjective {X : Type u} {Q : Type v} (q : X → Q) : Prop :=
  ∀ c : Q, ∃ x : X, q x = c

/-- Theorem K1.1 (Constructive Quot Form — ZERO `Classical.choice`):
    A target predicate/map `w : X → V` factors through the canonical kernel quotient
    `Quot (KernelRel q)` if and only if `w` is constant on every `q`-fiber. -/
theorem fiber_factorization_quot {X : Type u} {Q : Type v} {V : Type w}
    (q : X → Q) (w : X → V) :
    (∃ wHat : Quot (KernelRel q) → V, ∀ x : X, w x = wHat (Quot.mk (KernelRel q) x)) ↔
      (∀ x y : X, q x = q y → w x = w y) := by
  constructor
  · intro ⟨wHat, hw⟩ x y hq
    have hmk : Quot.mk (KernelRel q) x = Quot.mk (KernelRel q) y := Quot.sound hq
    rw [hw x, hw y, hmk]
  · intro hconst
    refine ⟨Quot.lift w hconst, ?_⟩
    intro _x
    rfl

/-- Theorem K1.1 (Classical Surjection Form — explicitly exposes `Classical.choice`):
    Extracting a raw map `Q → V` from a surjective projection `q : X → Q` uses
    `Classical.choose` to pick a representative in each fiber. -/
theorem fiber_factorization_surjective {X : Type u} {Q : Type v} {V : Type w}
    (q : X → Q) (hq : IsSurjective q) (w : X → V) :
    (∃ wHat : Q → V, ∀ x : X, w x = wHat (q x)) ↔
      (∀ x y : X, q x = q y → w x = w y) := by
  constructor
  · intro ⟨wHat, hw⟩ x y heq
    rw [hw x, hw y, heq]
  · intro hconst
    refine ⟨fun c => w (Classical.choose (hq c)), ?_⟩
    intro x
    exact hconst x (Classical.choose (hq (q x))) (Classical.choose_spec (hq (q x))).symm

/-- Constructive Split-Fiber Impossibility (**0 axioms**):
    Whenever two configurations share `q x = q y` while differing on `w x ≠ w y`,
    NO function of the observable quotient alone can recover `w`. -/
theorem split_fiber_no_factor {X : Type u} {Q : Type v} {V : Type w}
    (q : X → Q) (w : X → V) (x y : X)
    (hq : q x = q y) (hw : w x ≠ w y) :
    ¬ ∃ wHat : Q → V, ∀ z : X, w z = wHat (q z) := by
  intro ⟨wHat, hfac⟩
  apply hw
  rw [hfac x, hfac y, hq]

/-- Constructive Atomic Exhaustion (**0 axioms**):
    Whenever `q` has an explicit left inverse `qInv` (`∀ x, qInv (q x) = x`),
    every predicate `w` factors deterministically with zero choice axioms. -/
theorem atomic_bijection_factors {X : Type u} {Q : Type v} {V : Type w}
    (q : X → Q) (qInv : Q → X) (hinv : ∀ x : X, qInv (q x) = x) (w : X → V) :
    ∃ wHat : Q → V, ∀ x : X, w x = wHat (q x) := by
  refine ⟨fun c => w (qInv c), ?_⟩
  intro x
  dsimp only
  rw [hinv x]

/-- Concrete Phase J1 / K1 witness on `Fin 4`: `q` collapses `(0, 1)` to `false` and
    `(2, 3)` to `true`, while `w` separates `0` from `1`. -/
def qTwoTwo (x : Fin 4) : Bool :=
  decide (2 ≤ x.val)

def wSplit (x : Fin 4) : Bool :=
  decide (x.val = 0)

theorem two_two_split_witness :
    qTwoTwo 0 = qTwoTwo 1 ∧
    wSplit 0 ≠ wSplit 1 ∧
    ¬ ∃ wHat : Bool → Bool, ∀ z : Fin 4, wSplit z = wHat (qTwoTwo z) := by
  refine ⟨rfl, ?_, ?_⟩
  · decide
  · exact split_fiber_no_factor qTwoTwo wSplit 0 1 rfl (by decide)

/-- Adversarial Countermodel (Phase K1.2 — Symmetric 4x4 Separating Chu Pairing):
    Every state row and every probe column is uniquely separated (`0` forward/backward collisions),
    giving exact atomic exhaustion (`q` has an explicit left inverse). -/
def chuMatrix (x e : Fin 4) : Bool :=
  decide (x = e)

theorem chu_4x4_separating :
    (∀ x₁ x₂ : Fin 4, (∀ e : Fin 4, chuMatrix x₁ e = chuMatrix x₂ e) → x₁ = x₂) ∧
    (∀ e₁ e₂ : Fin 4, (∀ x : Fin 4, chuMatrix x e₁ = chuMatrix x e₂) → e₁ = e₂) := by
  decide

end GRF.FiberFactorization
