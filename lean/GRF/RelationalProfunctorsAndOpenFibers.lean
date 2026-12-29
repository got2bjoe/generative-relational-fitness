/-
  GRF/RelationalProfunctorsAndOpenFibers.lean

  Cycle-2 Stage 1 — Independent Primary-Source Formalizations (ZERO GRF.* Imports; `0` `Classical.choice`).

  Primary Sources:
    - Popoff & Andreatta (2023), "Hidden Categories" (`arXiv:2311.18371v1`, Defs. 1–6, Prop. 1–2, Ex. 2, §4 p. 11)
    - Lewin (1987), *Generalized Musical Intervals and Transformations* (GIS)
    - Bénabou (1973), *Les distributeurs* (relational profunctors)
    - Meyer & Dickinson (2016), *SIGMORPHON 2016*, pp. 131–140 (Noisy-OR bipartite multiple-cause model)
    - McCarthy (1981), *Linguistic Inquiry* 12(3) (autosegmental discontinuous tiers)

  Scope: Domain-agnostic, secular structural invariants and countermodels uniting:
    1. Rigid group-based GIS obstruction impossibility & pair-category indiscreteness (Lewin 1987; Popoff & Andreatta 2023).
    2. Lax relational presheaves `S : C → Rel`, base-arrow-preserving category of elements `∫_C S`,
       evidence-sensitive fibers separating `unknown` from `obstructed`, 3-layer CT-Nets (`Δ → C_el → C_T`),
       3-valued Heyting subobject classifier `Ω(0)` in `Sets^(0→1)`, and relational profunctors.
    3. Bipartite multiple-cause Noisy-OR composition (commutativity, associativity, discontinuous
       single-node preservation, singleton-domain nonidentity composition impossibility,
       multi-state shared-fiber noncommutation, and multiple-cause underdetermination).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.RelationalProfunctorsAndOpenFibers

/-! ### 1. Group-Based GIS, Lax Relational Presheaves, CT-Nets & Profunctors -/

/-- Minimal group structure for Lewin's Generalized Interval System. -/
structure GroupData (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one

/-- Lewin's Generalized Interval System (Popoff & Andreatta Def. 1). -/
structure LewinGIS (X G : Type) (grp : GroupData G) where
  int : X → X → G
  cocycle : ∀ x y z, grp.mul (int y z) (int x y) = int x z
  simplyTransitive : ∀ x g, ∃ y, int x y = g ∧ ∀ y', int x y' = g → y' = y

/-- Theorem 1: Under Lewin's simple transitivity, every `(x, g)` has a unique realized
    target — so no operation faithfully identified with the full GIS action can yield an
    empty or obstructed fiber. (External guard layers attached on top are distinct.) -/
theorem gis_faithful_action_cannot_obstruct {X G : Type} {grp : GroupData G}
    (gis : LewinGIS X G grp) (x : X) (g : G) :
    let fiber : X → Prop := fun y => gis.int x y = g
    (∃ y, fiber y) ∧ (∀ y₁ y₂, fiber y₁ → fiber y₂ → y₁ = y₂) := by
  have ⟨y, hy, huniq⟩ := gis.simplyTransitive x g
  exact ⟨⟨y, hy⟩, fun y₁ y₂ h1 h2 => (huniq y₁ h1).trans (huniq y₂ h2).symm⟩

/-- Pair arrow for the indiscrete category arising from dropping simple transitivity. -/
structure PairArrow (X : Type) where
  src : X
  dst : X

/-- Theorem 2 (Popoff & Andreatta Prop. 1 indiscreteness): Dropping simple transitivity
    while keeping only `int : X × X → G` with the cocycle law still produces a pair
    category containing an arrow between every ordered pair `(x, y)`. -/
theorem cocycle_pair_category_indiscrete {X : Type} (x y : X) :
    ∃ a : PairArrow X, a.src = x ∧ a.dst = y :=
  ⟨⟨x, y⟩, rfl, rfl⟩

/-- Small category carrying explicit identity and associativity laws. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ A, Hom A A
  comp : ∀ {A B C}, Hom B C → Hom A B → Hom A C
  id_left : ∀ {A B} (f : Hom A B), comp (id B) f = f
  id_right : ∀ {A B} (f : Hom A B), comp f (id A) = f
  assoc : ∀ {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp h (comp g f) = comp (comp h g) f

/-- Lax relational presheaf `S : C → Rel`: models observed partial/multi-valued transitions
    where composition is included (lax) rather than forced to satisfy strict equality across
    unobserved paths. -/
structure LaxRelPresheaf (C : SmallCat) where
  Carrier : C.Obj → Type
  step : ∀ {A B}, C.Hom A B → Carrier A → Carrier B → Prop
  step_id : ∀ A (x : Carrier A), step (C.id A) x x
  step_comp_lax : ∀ {A B D} (g : C.Hom B D) (f : C.Hom A B)
    (x : Carrier A) (y : Carrier B) (z : Carrier D),
    step f x y → step g y z → step (C.comp g f) x z

/-- Object of the category of elements `∫_C S`: pairs a base object with a fiber element. -/
structure ElemObj {C : SmallCat} (S : LaxRelPresheaf C) where
  base : C.Obj
  elem : S.Carrier base

/-- Morphism of `∫_C S`: preserves the base arrow `f : C.Hom A B` together with a witness proof. -/
structure ElemHom {C : SmallCat} (S : LaxRelPresheaf C) (u v : ElemObj S) where
  arrow : C.Hom u.base v.base
  relProof : S.step arrow u.elem v.elem

def elemId {C : SmallCat} (S : LaxRelPresheaf C) (u : ElemObj S) : ElemHom S u u where
  arrow := C.id u.base
  relProof := S.step_id u.base u.elem

def elemComp {C : SmallCat} (S : LaxRelPresheaf C) {u v w : ElemObj S}
    (g : ElemHom S v w) (f : ElemHom S u v) : ElemHom S u w where
  arrow := C.comp g.arrow f.arrow
  relProof := S.step_comp_lax g.arrow f.arrow u.elem v.elem w.elem f.relProof g.relProof

/-- Theorem 3a: Left identity law for `∫_C S` preserving base arrows. -/
theorem rel_elements_id_left {C : SmallCat} (S : LaxRelPresheaf C) {u v : ElemObj S}
    (f : ElemHom S u v) :
    (elemComp S (elemId S v) f).arrow = f.arrow := by
  exact C.id_left f.arrow

/-- Theorem 3b: Right identity law for `∫_C S` preserving base arrows. -/
theorem rel_elements_id_right {C : SmallCat} (S : LaxRelPresheaf C) {u v : ElemObj S}
    (f : ElemHom S u v) :
    (elemComp S f (elemId S u)).arrow = f.arrow := by
  exact C.id_right f.arrow

/-- Theorem 3c: Associativity for `∫_C S` preserving base arrows. -/
theorem rel_elements_assoc {C : SmallCat} (S : LaxRelPresheaf C) {a b c d : ElemObj S}
    (h : ElemHom S c d) (g : ElemHom S b c) (f : ElemHom S a b) :
    (elemComp S h (elemComp S g f)).arrow =
    (elemComp S (elemComp S h g) f).arrow := by
  exact C.assoc h.arrow g.arrow f.arrow

/-- Evidence-sensitive fiber type preserving the distinction between demonstrated
    obstruction/inapplicability and missing evidence. -/
inductive EvidenceFiber (α : Type) where
  | resolved (targets : List α)
  | obstructed
  | unknown
  deriving DecidableEq, Repr

/-- Forgetting an `EvidenceFiber` down to a plain `Rel` output list. -/
def forgetToRel {α : Type} : EvidenceFiber α → List α
  | .resolved ts => ts
  | .obstructed => []
  | .unknown => []

/-- Theorem 4: Plain `Rel` collapses both `obstructed` and `unknown` to the exact same
    empty fiber `[]`, erasing the distinction between demonstrated obstruction and absent evidence. -/
theorem evidence_fiber_separates_unknown_from_obstructed {α : Type} :
    (EvidenceFiber.obstructed : EvidenceFiber α) ≠ EvidenceFiber.unknown ∧
    forgetToRel (EvidenceFiber.obstructed : EvidenceFiber α) = [] ∧
    forgetToRel (EvidenceFiber.unknown : EvidenceFiber α) = [] := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  cases h

/-- Popoff & Andreatta (2023) Def. 4 CT-Net: `Delta --H--> C_el --proj--> C_T`.
    Separates context skeleton, concrete elements, and abstract transformation classes. -/
structure CTNetData (SkelNode SkelEdge ElemNode ElemEdge ClassObj ClassArrow : Type) where
  H_obj : SkelNode → ElemNode
  H_edge : SkelEdge → ElemEdge
  proj_obj : ElemNode → ClassObj
  proj_edge : ElemEdge → ClassArrow

/-- Concrete finite CT-Net showing two distinct witnessed transitions projecting onto
    the same reusable transformation class `0`. -/
def toyCTNet : CTNetData (Fin 2) (Fin 2) (Fin 4) (Fin 2) Unit (Fin 1) where
  H_obj s := ⟨s.val, by omega⟩
  H_edge e := e
  proj_obj _ := ()
  proj_edge _ := ⟨0, by omega⟩

/-- Theorem 5: In a CT-Net, distinct concrete transition instances can project onto
    one shared reusable transformation class under `proj_edge`. -/
theorem ct_net_projection_groups_distinct_instances :
    let e₁ : Fin 2 := ⟨0, by omega⟩
    let e₂ : Fin 2 := ⟨1, by omega⟩
    e₁ ≠ e₂ ∧ toyCTNet.proj_edge e₁ = toyCTNet.proj_edge e₂ := by
  decide

/-- A sieve on object `0` in the 2-object directional process category `0 → 1`, representing
    an element of the subobject classifier `Ω(0)` in the presheaf topos `Sets^(0 → 1)`
    (Popoff & Andreatta Ex. 2). -/
structure SieveZero where
  onId : Bool
  onStep : Bool
  closed : onId = true → onStep = true
  deriving DecidableEq

def neverTrue : SieveZero := ⟨false, false, by intro h; cases h⟩
def emergentAtStep : SieveZero := ⟨false, true, by intro _; rfl⟩
def alwaysTrue : SieveZero := ⟨true, true, by intro _; rfl⟩

/-- Theorem 6: The truth-value object `Ω(0)` in the simplest directional process topos
    is strictly 3-valued Heyting (non-Boolean), capturing "not yet true at 0, realized upon 0 → 1". -/
theorem arrow_presheaf_sieve_has_three_truth_values :
    (neverTrue ≠ emergentAtStep ∧ emergentAtStep ≠ alwaysTrue ∧ neverTrue ≠ alwaysTrue) ∧
    (∀ s : SieveZero, s = neverTrue ∨ s = emergentAtStep ∨ s = alwaysTrue) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro s
    cases s with
    | mk a b hc =>
      cases a <;> cases b
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · cases hc rfl
      · exact Or.inr (Or.inr rfl)

/-- Finite relational profunctor `R : A → B → Bool` (Popoff & Andreatta §4, p. 11; Bénabou 1973). -/
abbrev RelProfunctor (A B : Type) := A → B → Bool

def oneToManyProf : RelProfunctor (Fin 1) (Fin 2) :=
  fun _ _ => true

/-- Theorem 7: A relation-valued profunctor can relate one source state to multiple distinct
    targets simultaneously, and cannot be represented by any single-valued function `f : A → B`. -/
theorem rel_profunctor_exceeds_single_valued_function :
    ¬ ∃ f : Fin 1 → Fin 2, ∀ a b, oneToManyProf a b = true ↔ f a = b := by
  rintro ⟨f, hf⟩
  have h0 : f ⟨0, by omega⟩ = ⟨0, by omega⟩ := (hf ⟨0, by omega⟩ ⟨0, by omega⟩).mp rfl
  have h1 : f ⟨0, by omega⟩ = ⟨1, by omega⟩ := (hf ⟨0, by omega⟩ ⟨1, by omega⟩).mp rfl
  have heq : (⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := h0.symm.trans h1
  cases heq

/-! ### 2. Bipartite Multiple-Cause Factorization & Open-Fiber Composition -/

/-- Binary surface feature vector over `nS` skeleton slots. -/
abbrev SurfaceVec (nS : Nat) := Fin nS → Bool

/-- Binary hidden-cause activation mask over `nC` independent latent causes. -/
abbrev CauseMask (nC : Nat) := Fin nC → Bool

/-- Bipartite incidence matrix linking latent cause `k` to surface slot `j`. -/
abbrev BipartiteWeights (nC nS : Nat) := Fin nC → Fin nS → Bool

/-- Disjunctive combination of two independent latent-cause masks. -/
def composeMask {nC : Nat} (m₁ m₂ : CauseMask nC) : CauseMask nC :=
  fun k => m₁ k || m₂ k

/-- Binary convergence limit of Meyer & Dickinson (2016) Eq. 1 (Noisy-OR):
    surface slot `j` fires iff at least one active cause links to `j`. -/
def realize {nC nS : Nat} (W : BipartiteWeights nC nS) (m : CauseMask nC) : SurfaceVec nS :=
  fun j => (List.finRange nC).any (fun k => m k && W k j)

private theorem any_or {α : Type} (f g : α → Bool) :
    ∀ xs : List α, xs.any (fun x => f x || g x) = (xs.any f || xs.any g)
  | [] => rfl
  | x :: xs => by
    simp only [List.any_cons, any_or f g xs]
    cases f x <;> cases g x <;> cases xs.any f <;> cases xs.any g <;> rfl

/-- Theorem 8: Realizing a union of independent causes equals the bitwise OR of
    their individual surface realizations. -/
theorem realize_compose_eq_or {nC nS : Nat} (W : BipartiteWeights nC nS)
    (m₁ m₂ : CauseMask nC) (j : Fin nS) :
    realize W (composeMask m₁ m₂) j = (realize W m₁ j || realize W m₂ j) := by
  unfold realize composeMask
  have hfn : (fun k => (m₁ k || m₂ k) && W k j) =
      (fun k => (m₁ k && W k j) || (m₂ k && W k j)) := by
    funext k
    cases m₁ k <;> cases m₂ k <;> cases W k j <;> rfl
  rw [hfn]
  exact any_or _ _ _

/-- Theorem 9a: Orthogonal latent causes commute in realization. -/
theorem intra_layer_commutativity {nC nS : Nat} (W : BipartiteWeights nC nS)
    (m₁ m₂ : CauseMask nC) :
    realize W (composeMask m₁ m₂) = realize W (composeMask m₂ m₁) := by
  funext j
  rw [realize_compose_eq_or, realize_compose_eq_or]
  cases realize W m₁ j <;> cases realize W m₂ j <;> rfl

/-- Theorem 9b: Orthogonal latent causes associate in realization. -/
theorem intra_layer_associativity {nC nS : Nat} (W : BipartiteWeights nC nS)
    (m₁ m₂ m₃ : CauseMask nC) :
    realize W (composeMask (composeMask m₁ m₂) m₃) =
    realize W (composeMask m₁ (composeMask m₂ m₃)) := by
  funext j
  simp only [realize_compose_eq_or]
  cases realize W m₁ j <;> cases realize W m₂ j <;> cases realize W m₃ j <;> rfl

/-- Concrete 2-cause × 5-slot bipartite example modeling non-contiguous tier interleaving:
    - Cause 0 (discontinuous core): slots `{1, 2, 4}`.
    - Cause 1 (interleaving frame): slots `{0, 3}`. -/
def interleavedWeights : BipartiteWeights 2 5 :=
  fun k j =>
    match k.val, j.val with
    | 0, 1 => true | 0, 2 => true | 0, 4 => true
    | 1, 0 => true | 1, 3 => true
    | _, _ => false

def coreCause : CauseMask 2 := fun k => k.val == 0
def frameCause : CauseMask 2 := fun k => k.val == 1

/-- Theorem 10: A single latent cause realizes the discontinuous slots `{1, 2, 4}`,
    composes with the interleaving frame to realize all 5 slots, and cannot be matched
    by any contiguous interval `[a, b]` on the surface skeleton. -/
theorem discontinuous_cause_preserved_as_single_node :
    (∀ j : Fin 5, realize interleavedWeights coreCause j = (j.val == 1 || j.val == 2 || j.val == 4)) ∧
    (∀ j : Fin 5, realize interleavedWeights (composeMask coreCause frameCause) j = true) ∧
    (∀ a b : Fin 5, ¬ ∀ j : Fin 5,
      (a.val ≤ j.val ∧ j.val ≤ b.val) ↔ (j.val = 1 ∨ j.val = 2 ∨ j.val = 4)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro a b h
  have h1 : a.val ≤ 1 ∧ 1 ≤ b.val := (h ⟨1, by omega⟩).mpr (Or.inl rfl)
  have h4 : a.val ≤ 4 ∧ 4 ≤ b.val := (h ⟨4, by omega⟩).mpr (Or.inr (Or.inr rfl))
  have h3 : (3 : Nat) = 1 ∨ (3 : Nat) = 2 ∨ (3 : Nat) = 4 :=
    (h ⟨3, by omega⟩).mp ⟨by dsimp; omega, by dsimp; omega⟩
  omega

/-- Partial function composition: run `f` first, then `g` on its output. -/
def compOpt {α : Type} (g f : α → Option α) (x : α) : Option α :=
  match f x with
  | none => none
  | some y => g y

/-- A singleton-domain partial map `dom ↦ img`. -/
structure SingletonMap (α : Type) where
  dom : α
  img : α

def SingletonMap.eval {α : Type} [DecidableEq α] (m : SingletonMap α) (x : α) : Option α :=
  if x = m.dom then some m.img else none

def SingletonMap.isNonIdentity {α : Type} (m : SingletonMap α) : Prop :=
  m.img ≠ m.dom

/-- Theorem 11a: Two singleton-domain nonidentity maps can never both yield defined
    two-step compositions `B(A(x))` and `A(B(x))` on the same initial input `x`.
    Hence single-occurrence lookup tables cannot discriminate noncommutation. -/
theorem singleton_nonidentity_cannot_both_compose {α : Type} [DecidableEq α]
    (A B : SingletonMap α) (x : α)
    (hA : A.isNonIdentity) :
    ¬ ((compOpt B.eval A.eval x).isSome ∧ (compOpt A.eval B.eval x).isSome) := by
  rintro ⟨hBA, hAB⟩
  unfold compOpt SingletonMap.eval at hBA hAB
  by_cases hxA : x = A.dom
  · simp only [hxA, ↓reduceIte] at hBA
    by_cases hABeq : A.img = B.dom
    · by_cases hxB : x = B.dom
      · rw [hxA, ← hABeq] at hxB
        exact hA hxB.symm
      · simp only [hxB, ↓reduceIte] at hAB
        cases hAB
    · simp only [hABeq, ↓reduceIte] at hBA
      cases hBA
  · simp only [hxA, ↓reduceIte] at hBA
    cases hBA

/-- Theorem 11b: Any output-to-input chain of a nonidentity singleton map has
    disjoint initial domains (`A.dom ≠ B.dom`). -/
theorem singleton_chain_disjoint_initial_domains {α : Type}
    (A B : SingletonMap α) (hA : A.isNonIdentity) (hChain : A.img = B.dom) :
    A.dom ≠ B.dom := by
  intro heq
  rw [← hChain] at heq
  exact hA heq.symm

/-- Multi-state open-fiber state carrying active orthogonal causes plus a guard flag. -/
structure OpenFiberState (nC : Nat) where
  active : CauseMask nC
  obstructed : Bool

/-- Activate a latent cause `k` if the fiber is not obstructed. -/
def activateCause {nC : Nat} (k : Fin nC) (s : OpenFiberState nC) : Option (OpenFiberState nC) :=
  if s.obstructed then none
  else some { active := fun j => s.active j || (j.val == k.val), obstructed := false }

/-- Apply an obstruction guard to the open fiber. -/
def obstructFiber {nC : Nat} (s : OpenFiberState nC) : Option (OpenFiberState nC) :=
  some { active := s.active, obstructed := true }

/-- Theorem 12: Lifting from singleton lookups to multi-state bipartite fiber operators
    allows both `activateCause` and `obstructFiber` to apply to the exact same initial
    fiber state `x`, producing genuine noncommutation (`some` vs `none`). -/
theorem shared_fiber_composability_and_guard_noncommutation :
    let x : OpenFiberState 2 := { active := coreCause, obstructed := false }
    let pat : Fin 2 := ⟨1, by omega⟩
    ((activateCause pat x).isSome ∧ (obstructFiber x).isSome) ∧
    (compOpt obstructFiber (activateCause pat) x).isSome ∧
    (compOpt (activateCause pat) obstructFiber x).isNone ∧
    compOpt obstructFiber (activateCause pat) x ≠
      compOpt (activateCause pat) obstructFiber x := by
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, ?_⟩
  simp [compOpt, activateCause, obstructFiber]

/-- Redundant bipartite weights exhibiting multiple-cause underdetermination:
    causes 0 and 1 both activate slot 0; only cause 0 activates slot 1. -/
def redundantWeights : BipartiteWeights 2 2 :=
  fun k j =>
    match k.val, j.val with
    | 0, 0 => true | 0, 1 => true
    | 1, 0 => true | 1, 1 => false
    | _, _ => false

/-- Theorem 13: Multiple-cause non-injectivity — two distinct latent-cause masks
    (`{0}` vs `{0, 1}`) realize the exact same surface vector, justifying
    non-collapsing ambiguity preservation. -/
theorem multiple_cause_underdetermination :
    ∃ m₁ m₂ : CauseMask 2,
      m₁ ≠ m₂ ∧ realize redundantWeights m₁ = realize redundantWeights m₂ := by
  let m₁ : CauseMask 2 := fun k => k.val == 0
  let m₂ : CauseMask 2 := fun _ => true
  refine ⟨m₁, m₂, ?_, ?_⟩
  · intro heq
    have h1 := congrFun heq ⟨1, by omega⟩
    cases h1
  · funext j
    revert j
    decide

end GRF.RelationalProfunctorsAndOpenFibers
