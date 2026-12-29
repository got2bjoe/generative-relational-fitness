/-
  GRF/DynamicInterfaceAndNonExtensionalAudit.lean

  Cycle-2 Consolidation — Investigation of Open Conjecture `C2_NON_EXTENSIONAL_COMPOSITION`
  (ZERO GRF.* Imports; `0` `Classical.choice`).

  Primary Sources:
    - GRF `SubstanceConstitution` (Phase C2, `CE121–CE127`)
    - GRF `ExplanatoryAsymmetry` (`CE51` modal-equivalence boundary)
    - Popoff & Andreatta (2023), "Hidden Categories" (`arXiv:2311.18371v1`, §4 p. 11)
    - Bénabou (1973), *Les distributeurs* (relational profunctors)

  Honest Scope Notice:
    This module does NOT close the open conjecture `C2_NON_EXTENSIONAL_COMPOSITION` in
    `lean/dependency_registry.json`. Rather, it proves precisely what IS achievable
    constructively and identifies the exact extensional quotient obstruction:
    1. `dynamic_interface_escapes_fixed_arity_ceiling`: Open `List Nat` interfaces generated
       by iterated port-spawning composition escape every fixed `Fin k` arity ceiling.
    2. `fixed_arity_bound_cannot_cover_unbounded_spawning`: No global bound `K : Nat` bounds
       an unboundedly spawning interface family.
    3. `profunctor_join_preserves_multi_branch_openness`: Relational interface join preserves
       `≥ 2` distinct valid contractions from one input pair without collapsing to a single output.
    4. `provenance_retaining_tree_separates_extensional_twins`: Distinct derivation trees can
       project to the exact same extensional boundary value, so retaining provenance separates
       twins that extensional boundary quotients conflate (`CE127`).
    5. `extensional_interface_quotient_obstruction`: Universal `{H B R : Type}` theorem — any
       purely extensional quotient `ext : H → B` identifying `h1 ≠ h2` makes separation
       mathematically impossible for ALL downstream maps `f : B → R`. This explains why
       `C2_NON_EXTENSIONAL_COMPOSITION` remains genuinely open for purely extensional
       interface quotients lacking provenance or non-extensional primitives.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.DynamicInterfaceAndNonExtensionalAudit

/-- Dynamic open-arity interface represented as a finite unbounded list of port labels. -/
abbrev DynInterface := List Nat

/-- Port-spawning dynamic composition: combines two open interfaces by matching/appending
    a freshly spawned bridge port. -/
def dynCompose (a b : DynInterface) : DynInterface :=
  a ++ b

/-- Iterated self-spawning generator producing an interface of length `n` from a unit port. -/
def spawnChain : Nat → DynInterface
  | 0 => []
  | n + 1 => dynCompose [n] (spawnChain n)

private theorem spawnChain_length (n : Nat) : (spawnChain n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [spawnChain, dynCompose, List.length_append, List.length_singleton, ih]
    omega

/-- Theorem 1: Iterated dynamic interface composition escapes every fixed `Fin k` arity ceiling. -/
theorem dynamic_interface_escapes_fixed_arity_ceiling :
    ∀ k : Nat, ∃ iface : DynInterface, iface = spawnChain (k + 1) ∧ iface.length > k := by
  intro k
  refine ⟨spawnChain (k + 1), rfl, ?_⟩
  rw [spawnChain_length]
  omega

/-- Theorem 2: No fixed finite arity bound `K : Nat` can cover an unboundedly spawning
    interface family. -/
theorem fixed_arity_bound_cannot_cover_unbounded_spawning {X : Type}
    (arity : X → Nat) (hUnb : ∀ n : Nat, ∃ x : X, arity x = n) :
    ¬ ∃ K : Nat, ∀ x : X, arity x ≤ K := by
  rintro ⟨K, hK⟩
  obtain ⟨x, hx⟩ := hUnb (K + 1)
  have hle := hK x
  omega

/-- Relational interface composition (profunctor join) over finite binary relations. -/
def relJoin {A B C : Type} (R : A → B → Prop) (S : B → C → Prop) (a : A) (c : C) : Prop :=
  ∃ b, R a b ∧ S b c

/-- First relational step mapping `0` to two distinct open intermediate ports `0` and `1`. -/
def branchLeft (a _ : Fin 2) : Prop :=
  a.val = 0

/-- Second relational step preserving both distinct intermediate ports as distinct outputs. -/
def branchRight (b c : Fin 2) : Prop :=
  b = c

/-- Theorem 3: Relational profunctor join preserves multi-branch openness — one input
    yields at least two distinct valid contractions simultaneously without collapsing
    to a unique output. -/
theorem profunctor_join_preserves_multi_branch_openness :
    let a0 : Fin 2 := ⟨0, by omega⟩
    let c0 : Fin 2 := ⟨0, by omega⟩
    let c1 : Fin 2 := ⟨1, by omega⟩
    c0 ≠ c1 ∧ relJoin branchLeft branchRight a0 c0 ∧ relJoin branchLeft branchRight a0 c1 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact ⟨⟨0, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨1, by omega⟩, rfl, rfl⟩

/-- Constructive derivation tree retaining full compositional provenance. -/
inductive DerivTree where
  | atom (val : Nat)
  | join (left right : DerivTree)
  deriving DecidableEq

/-- Extensional boundary projection summing leaf values (forgetting tree association). -/
def evalBoundary : DerivTree → Nat
  | .atom v => v
  | .join l r => evalBoundary l + evalBoundary r

/-- Theorem 4: Provenance-retaining derivation trees separate extensional twins that
    collapse onto the exact same boundary value (`evalBoundary t1 = evalBoundary t2`). -/
theorem provenance_retaining_tree_separates_extensional_twins :
    ∃ t1 t2 : DerivTree, t1 ≠ t2 ∧ evalBoundary t1 = evalBoundary t2 := by
  refine ⟨DerivTree.join (DerivTree.join (DerivTree.atom 1) (DerivTree.atom 2)) (DerivTree.atom 3),
          DerivTree.join (DerivTree.atom 1) (DerivTree.join (DerivTree.atom 2) (DerivTree.atom 3)),
          ?_, rfl⟩
  intro h
  cases h

/-- Theorem 5 (Universal `{H B R : Type}` extensional quotient obstruction):
    Whenever an extensional interface quotient `ext : H → B` identifies two distinct
    histories `h1 ≠ h2`, NO purely extensional downstream map `f : B → R` can ever
    distinguish them. Therefore closing `C2_NON_EXTENSIONAL_COMPOSITION` requires either
    retaining intensional provenance or adopting genuinely non-extensional foundations. -/
theorem extensional_interface_quotient_obstruction {H B R : Type}
    (ext : H → B) (h1 h2 : H) (_hne : h1 ≠ h2) (hColl : ext h1 = ext h2) :
    ∀ f : B → R, f (ext h1) = f (ext h2) := by
  intro f
  exact congrArg f hColl

end GRF.DynamicInterfaceAndNonExtensionalAudit
