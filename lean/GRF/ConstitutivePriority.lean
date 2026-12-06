/-
  GRF/ConstitutivePriority.lean

  Phase M1 — Constitutive Priority ("Second Order Arrives First").

  Formalizes frameworks in which operational identities emerge relationally from
  participations or point-free closures without presupposing primitive objects:
    1. Objectless Participation Semigroup (Karoubi Envelope / Idempotent Splitting,
       attributed to Karoubi 1968): operational identities emerge as stabilized
       idempotent participations `e ∘ e = e` with invariant transitions.
    2. Counterexample CE6: non-idempotent participations fail identity laws.
    3. Point-Free Closure Constitution (Galois/Tarski closure): closed contexts
       emerge as fixed points `cl x = x` without presupposing atomic elements.
    4. Honest Foundational Boundary: eliminating primitive objects inside MLTT
       still presupposes an inhabited relational carrier and equality.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.ConstitutivePriority

/-- An objectless participation carrier `(P, comp)`: participations compose
    associatively, with NO primitive type of pre-given objects or entities. -/
structure ParticipationSemigroup (P : Type u) where
  comp : P → P → P
  assoc : ∀ a b c : P, comp (comp a b) c = comp a (comp b c)

/-- A stabilized participation (idempotent): acting on itself yields itself.
    This is the relational constitution of an emergent operational identity. -/
def IsIdempotent (S : ParticipationSemigroup P) (e : P) : Prop :=
  S.comp e e = e

/-- A transition between two relationally constituted roles `e₁` and `e₂`
    (Karoubi envelope morphism), defined purely by relational invariance. -/
structure EmergentMorph (S : ParticipationSemigroup P) (e₁ e₂ : P) where
  val : P
  left_inv : S.comp e₂ val = val
  right_inv : S.comp val e₁ = val

/-- Every stabilized idempotent constitutes its own emergent identity transition. -/
def emergentId (S : ParticipationSemigroup P) (e : P) (he : IsIdempotent S e) :
    EmergentMorph S e e where
  val := e
  left_inv := he
  right_inv := he

/-- Composition of invariant transitions stays invariant under the constituent roles. -/
def emergentComp {S : ParticipationSemigroup P} {e₁ e₂ e₃ : P}
    (g : EmergentMorph S e₂ e₃) (f : EmergentMorph S e₁ e₂) :
    EmergentMorph S e₁ e₃ where
  val := S.comp g.val f.val
  left_inv := by
    rw [← S.assoc, g.left_inv]
  right_inv := by
    rw [S.assoc, f.right_inv]

/-- M1.1 (Karoubi 1968 Idempotent Splitting, 0 axioms):
    Without pre-given objects, stabilized idempotent participations and their
    invariant transitions satisfy associativity as well as left and right identity. -/
theorem m1_karoubi_identity_emergence (S : ParticipationSemigroup P)
    {e₁ e₂ e₃ e₄ : P}
    (he₁ : IsIdempotent S e₁) (he₂ : IsIdempotent S e₂)
    (f : EmergentMorph S e₁ e₂) (g : EmergentMorph S e₂ e₃) (h : EmergentMorph S e₃ e₄) :
    (emergentComp g (emergentId S e₂ he₂)).val = g.val ∧
    (emergentComp (emergentId S e₂ he₂) f).val = f.val ∧
    (emergentComp f (emergentId S e₁ he₁)).val = f.val ∧
    (emergentComp (emergentComp h g) f).val = (emergentComp h (emergentComp g f)).val := by
  refine ⟨g.right_inv, f.left_inv, f.right_inv, ?_⟩
  exact S.assoc h.val g.val f.val

/-- Minimal objectless semigroup over `Bool` under XOR (`!=`). -/
def xorSemigroup : ParticipationSemigroup Bool where
  comp := xor
  assoc := by
    intro a b c
    revert a b c
    decide

/-- Counterexample CE6 (Refutes unqualified claim that any participation in an
    objectless semigroup constitutes an operational identity):
    In `xorSemigroup`, `false` stabilizes as an identity (`false ^^ false = false`),
    whereas `true` fails idempotence (`true ^^ true = false ≠ true`). -/
theorem m1_ce6_non_idempotent_fails_identity_role :
    IsIdempotent xorSemigroup false ∧
    ¬ IsIdempotent xorSemigroup true ∧
    xorSemigroup.comp true true ≠ true := by
  dsimp [IsIdempotent, xorSemigroup]
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- Point-free Galois/Tarski closure system over a partially ordered carrier `L`
    of contexts/constraints, with NO assumption of atomic elements or membership. -/
structure PointFreeClosure (L : Type u) where
  le : L → L → Prop
  refl : ∀ x, le x x
  trans : ∀ x y z, le x y → le y z → le x z
  antisymm : ∀ x y, le x y → le y x → x = y
  cl : L → L
  extensive : ∀ x, le x (cl x)
  monotone : ∀ x y, le x y → le (cl x) (cl y)
  idem : ∀ x, cl (cl x) = cl x

/-- M1.2 (Point-Free Closed Contexts, 0 axioms):
    Fixed points `C.cl x = x` coincide exactly with images of `C.cl`. -/
theorem m1_pointfree_closed_fixed_points {L : Type u} (C : PointFreeClosure L) :
    ∀ x : L, C.cl x = x ↔ ∃ y : L, x = C.cl y := by
  intro x
  constructor
  · intro hx
    exact ⟨x, hx.symm⟩
  · intro ⟨y, hy⟩
    rw [hy]
    exact C.idem y

/-- Concrete 3-context closure operator on `Fin 3`: `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 2`. -/
def cl3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

/-- `Fin 3` ordered by `≤` forms a valid `PointFreeClosure` under `cl3`. -/
def pointFreeClosure3 : PointFreeClosure (Fin 3) where
  le := fun a b => a.val ≤ b.val
  refl := fun a => Nat.le_refl a.val
  trans := fun _ _ _ h1 h2 => Nat.le_trans h1 h2
  antisymm := fun _ _ h1 h2 => Fin.ext (Nat.le_antisymm h1 h2)
  cl := cl3
  extensive := by
    intro ⟨a, ha⟩
    match a with
    | 0 => exact Nat.le_refl 0
    | 1 => simp [cl3]
    | 2 => exact Nat.le_refl 2
    | n + 3 => exact False.elim (Nat.not_le_of_gt ha (Nat.le_add_left 3 n))
  monotone := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    match a, b with
    | 0, 0 => simp [cl3]
    | 0, 1 => simp [cl3]
    | 0, 2 => simp [cl3]
    | 1, 0 => exact False.elim (Nat.not_le_of_gt (by decide : 0 < 1) hab)
    | 1, 1 => simp [cl3]
    | 1, 2 => simp [cl3]
    | 2, 0 => exact False.elim (Nat.not_le_of_gt (by decide : 0 < 2) hab)
    | 2, 1 => exact False.elim (Nat.not_le_of_gt (by decide : 1 < 2) hab)
    | 2, 2 => simp [cl3]
    | n + 3, _ => exact False.elim (Nat.not_le_of_gt ha (Nat.le_add_left 3 n))
    | _, m + 3 => exact False.elim (Nat.not_le_of_gt hb (Nat.le_add_left 3 m))
  idem := by
    intro ⟨a, ha⟩
    match a with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 => exact False.elim (Nat.not_le_of_gt ha (Nat.le_add_left 3 n))

/-- Concrete witness: contexts `0` and `2` stabilize as constitutive fixed points,
    whereas `1` is absorbed into `2` and does not constitute an invariant identity. -/
theorem m1_pointfree_concrete_three_context :
    pointFreeClosure3.cl ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
    pointFreeClosure3.cl ⟨2, by decide⟩ = ⟨2, by decide⟩ ∧
    pointFreeClosure3.cl ⟨1, by decide⟩ ≠ ⟨1, by decide⟩ := by
  decide

/-- M1 Honest Foundational Boundary (0 axioms):
    Eliminating primitive first-order objects via an objectless semigroup does
    NOT eliminate all minimal ontological commitments: an empty participation
    carrier `Empty` can constitute zero operational identities. -/
theorem m1_empty_participation_no_identities (S : ParticipationSemigroup Empty) :
    ¬ ∃ e : Empty, IsIdempotent S e := by
  intro ⟨e, _⟩
  exact e.elim

end GRF.ConstitutivePriority
