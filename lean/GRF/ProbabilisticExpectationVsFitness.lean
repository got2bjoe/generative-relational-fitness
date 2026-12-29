/-
  GRF/ProbabilisticExpectationVsFitness.lean

  Cycle-2 Consolidation — Probabilistic Expectation vs. Structural Relational Fitness.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - David Temperley (2004, 2008, 2009), Bayesian probabilistic models of melody & polyphonic analysis
      (*Music & Cognition* MS; *Cognitive Science* 32; *JNMR* 38(1), pp. 3–18)
    - Marcus T. Pearce & Geraint A. Wiggins (2012), *Topics in Cognitive Science* 4(4), 625–652 (`IDyOM`)
    - GRF `FormalHardening` (`IsSIW_Strong`)

  Scope: Pure constructive integer-weighted Bayesian model separating statistical
  expectation / surprise from relational continuation (`IsSIW_Strong`):
    1. `bayes_map_selects_obstructed_over_viable`: Higher posterior score does not imply viability.
    2. `zero_surprise_deadlock_vs_high_surprise_renewal`: Maximal predictability fails `IsSIW_Strong`
       while a lower-likelihood differentiating system sustains it.
    3. `bayes_update_cannot_create_unrepresented_support`: Universal `{H O : Type}` theorem — zero prior
       implies zero posterior across all observations.
    4. `posterior_equivalence_does_not_preserve_fitness`: Identical posterior tables do not determine
       `IsSIW_Strong`.
    5. `scalar_likelihood_product_commutes_unlike_relational_composition`: Commuting scalar likelihood
       products cannot encode non-commuting sequential relational composition.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening

namespace GRF.ProbabilisticExpectationVsFitness

open GRF.FormalHardening

/-- Exact integer-weighted Bayesian expectation model (Temperley 2004/2008/2009; IDyOM-style).
    Avoids floating-point rounding by comparing unnormalized `prior * likelihood` products. -/
structure BayesModel (H O : Type) where
  prior : H → Nat
  like  : H → O → Nat

/-- Unnormalized posterior score `P(H) · P(O | H)`. -/
def postScore {H O : Type} (m : BayesModel H O) (h : H) (o : O) : Nat :=
  m.prior h * m.like h o

/-- MAP preference relation: `h1` strictly beats `h2` given observation `o`. -/
def mapPrefers {H O : Type} (m : BayesModel H O) (h1 h2 : H) (o : O) : Prop :=
  postScore m h2 o < postScore m h1 o

/-- Stagnant single-state loop: `false → false`, `true` isolated (fails `IsSIW_Strong`). -/
def stagnantSys (a b : Bool) : Prop :=
  a = false ∧ b = false

/-- Differentiating two-state toggle cycle: `false ↔ true` (satisfies `IsSIW_Strong`). -/
def viableToggleSys (a b : Bool) : Prop :=
  a ≠ b

private theorem stagnantSys_not_siw_strong : ¬ IsSIW_Strong stagnantSys := by
  rintro ⟨_, _, _, ⟨x, y, _, _, hne, hxy⟩⟩
  exact hne (hxy.1.trans hxy.2.symm)

private theorem viableToggleSys_siw_strong : IsSIW_Strong viableToggleSys := by
  refine ⟨fun _ => True, ?_, ?_, ?_⟩
  · intro x _
    cases x
    · exact ⟨true, Bool.noConfusion, trivial⟩
    · exact ⟨false, Bool.noConfusion, trivial⟩
  · exact ⟨false, true, true, trivial, trivial, Bool.noConfusion, fun h => h rfl⟩
  · exact ⟨false, true, trivial, trivial, Bool.noConfusion, Bool.noConfusion⟩

/-- Finite two-hypothesis model where `false` (obstructed/stagnant) has strictly higher
    posterior score than `true` (viable differentiating toggle). -/
def trapModel : BayesModel Bool Unit where
  prior h := if h then 1 else 9
  like  h _ := if h then 20 else 10

/-- Theorem 1: Bayesian MAP selection can strictly prefer an obstructed/stagnant hypothesis
    over a viable differentiating hypothesis. -/
theorem bayes_map_selects_obstructed_over_viable :
    mapPrefers trapModel false true () ∧
    ¬ IsSIW_Strong stagnantSys ∧
    IsSIW_Strong viableToggleSys := by
  refine ⟨by unfold mapPrefers postScore trapModel; decide, stagnantSys_not_siw_strong, viableToggleSys_siw_strong⟩

/-- Finite model contrasting zero-surprise certainty (`like = 100`) on a stagnant loop
    against higher-surprise renewal (`like = 10`) on a differentiating toggle. -/
def surpriseModel : BayesModel Bool Unit where
  prior _ := 1
  like  h _ := if h then 10 else 100

/-- Theorem 2: Maximal predictability (lowest surprise) on a dead loop fails `IsSIW_Strong`,
    while lower-likelihood (higher-surprise) differentiating transition sustains it. -/
theorem zero_surprise_deadlock_vs_high_surprise_renewal :
    (surpriseModel.like false () = 100 ∧ surpriseModel.like true () = 10) ∧
    mapPrefers surpriseModel false true () ∧
    ¬ IsSIW_Strong stagnantSys ∧
    IsSIW_Strong viableToggleSys := by
  refine ⟨⟨rfl, rfl⟩, by unfold mapPrefers postScore surpriseModel; decide, stagnantSys_not_siw_strong, viableToggleSys_siw_strong⟩

/-- Theorem 3 (Universal, arbitrary `{H O : Type}`): Bayesian conditioning strictly reweights
    existing prior support and can never generate an unrepresented hypothesis (`prior = 0`). -/
theorem bayes_update_cannot_create_unrepresented_support {H O : Type}
    (m : BayesModel H O) (h : H) (hZero : m.prior h = 0) :
    ∀ o : O, postScore m h o = 0 := by
  intro o
  unfold postScore
  rw [hZero, Nat.zero_mul]

/-- Uniform posterior model giving identical scores to both hypotheses across all observations. -/
def tiedModel : BayesModel Bool Bool where
  prior _ := 5
  like  _ _ := 10

/-- Theorem 4: Two hypotheses with identical posterior scores across every observation can
    have opposite `IsSIW_Strong` relational fitness status. -/
theorem posterior_equivalence_does_not_preserve_fitness :
    (∀ o : Bool, postScore tiedModel false o = postScore tiedModel true o) ∧
    ¬ IsSIW_Strong stagnantSys ∧
    IsSIW_Strong viableToggleSys := by
  refine ⟨fun o => by cases o <;> rfl, stagnantSys_not_siw_strong, viableToggleSys_siw_strong⟩

/-- Sequential relational composition `R₂ ∘ R₁`. -/
def relComp {α : Type} (R₂ R₁ : α → α → Prop) (x z : α) : Prop :=
  ∃ y, R₁ x y ∧ R₂ y z

/-- Relation resetting any state to `false`. -/
def resetFalse (_ y : Bool) : Prop :=
  y = false

/-- Relation toggling `Bool`. -/
def flipBool (x y : Bool) : Prop :=
  y = !x

/-- Theorem 5: Scalar likelihood products always commute across observation order, whereas
    sequential relational composition distinguishes order (`resetFalse ∘ flipBool ≠ flipBool ∘ resetFalse`). -/
theorem scalar_likelihood_product_commutes_unlike_relational_composition
    {H O : Type} (m : BayesModel H O) (h : H) (o1 o2 : O) :
    m.like h o1 * m.like h o2 = m.like h o2 * m.like h o1 ∧
    relComp flipBool resetFalse false true ∧
    ¬ relComp resetFalse flipBool false true := by
  refine ⟨Nat.mul_comm _ _, ?_, ?_⟩
  · exact ⟨false, rfl, rfl⟩
  · rintro ⟨y, _, hfalse⟩
    cases hfalse

end GRF.ProbabilisticExpectationVsFitness
