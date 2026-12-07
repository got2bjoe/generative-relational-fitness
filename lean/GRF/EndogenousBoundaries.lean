/-
  GRF/EndogenousBoundaries.lean

  Phase U3 — Endogenous Boundary Selection vs. Irreducible Evaluative Horizon
  (Addressing Open Problem I2.3 / J3.3; Counterexamples CE33–CE34).

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. `u3_endogenous_closure_detects_self_undermining_parasite` (`0` axioms):
       Every backward dependency closed under `Enables` contains the smallest
       endogenous enabling closure `InDepClosure Enables A`, so destroying any
       member of `InDepClosure Enables A` undermines ALL closed supports containing `A`
       without requiring an externally hand-picked horizon `S2`.
    2. Counterexample CE33 (`u3_ce33_local_viability_blind_to_asymmetric_extraction`, `0` axioms):
       Local 1-step survival (`LocalSafe`) assigns identical truth values to symmetric
       mutualism (`A ↔ B`) and one-way extraction (`B → A` only), whereas endogenous
       reciprocal closure breaks symmetry cleanly (`InDepClosure` holds both ways in
       `mutualEnables`, yet fails reciprocation `B ∉ ...` -> `A ∉ InDepClosure extractEnables {B}`).
    3. Counterexample CE34 (`u3_ce34_insulated_external_harm_proves_irreducible_evaluative_horizon`, `0` axioms):
       Even optimal endogenous enabling closure cannot detect harm to an insulated
       external victim `2` disconnected from actor `0`'s support loop `{0 ↔ 1}`—proving
       the exact formal boundary between structural dependency closure and situated
       evaluative discernment.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.EndogenousBoundaries

/-- Endogenous backward enabling closure `InDepClosure Enables A h`:
    minimal inductive closure starting from seed pool `A` along `Enables u v`
    ("`u` is required to regenerate/enable `v`"). -/
inductive InDepClosure {V : Type} (Enables : V → V → Prop) (A : V → Prop) : V → Prop
  | base : ∀ v, A v → InDepClosure Enables A v
  | step : ∀ u v, InDepClosure Enables A v → Enables u v → InDepClosure Enables A u

/-- Backward closed support under `Enables`: if `v ∈ K` and `u` enables `v`, then `u ∈ K`. -/
def ClosedUnder {V : Type} (Enables : V → V → Prop) (K : V → Prop) : Prop :=
  ∀ u v, K v → Enables u v → K u

/-- U3.1 (`0` axioms — Endogenous Closure Completeness & Self-Undermining Theorem):
    1. `InDepClosure Enables A` sits inside EVERY closed support `K` containing `A`;
    2. Consequently, if `A` destroys any `h ∈ InDepClosure Enables A`, NO closed enabling
       support preserving `A` can avoid `h` (catching self-undermining parasites without
       stipulating an arbitrary outer horizon `S2`). -/
theorem u3_endogenous_closure_detects_self_undermining_parasite {V : Type}
    (Enables : V → V → Prop) (A : V → Prop) :
    (∀ K, ClosedUnder Enables K → (∀ v, A v → K v) →
      ∀ h, InDepClosure Enables A h → K h) ∧
    (∀ h, InDepClosure Enables A h →
      ¬ ∃ K, ClosedUnder Enables K ∧ (∀ v, A v → K v) ∧ ¬ K h) := by
  have hSub : ∀ K, ClosedUnder Enables K → (∀ v, A v → K v) →
      ∀ h, InDepClosure Enables A h → K h := by
    intro K hClosed hSeed h hIn
    induction hIn with
    | base v hv => exact hSeed v hv
    | step u v _ hEn ih => exact hClosed u v ih hEn
  refine ⟨hSub, ?_⟩
  rintro h hIn ⟨K, hClosed, hSeed, hNot⟩
  exact hNot (hSub K hClosed hSeed h hIn)

/-- Symmetric mutual enabling over `{false = A, true = B}`: both require each other. -/
def mutualEnables (u v : Bool) : Prop := u ≠ v

/-- Asymmetric extraction over `{false = A, true = B}`: `B` enables `A`, `A` never enables `B`. -/
def extractEnables (u v : Bool) : Prop := u = true ∧ v = false

/-- Local 1-step survival criterion for `A = false`: sees only direct incoming enabling `∃ u, Enables u false`. -/
def LocalSafeA (Enables : Bool → Bool → Prop) : Prop :=
  ∃ u : Bool, Enables u false

/-- Counterexample CE33 (`0` axioms — Local Viability Is Blind to Asymmetric Extraction):
    1. `LocalSafeA` passes identically on BOTH `mutualEnables` and `extractEnables`;
    2. Under endogenous reciprocal closure, `mutualEnables` places each partner inside
       the other's dependency closure (`InDepClosure ... A B ∧ InDepClosure ... B A`),
       whereas `extractEnables` breaks reciprocity (`¬ InDepClosure extractEnables (· = true) false`). -/
theorem u3_ce33_local_viability_blind_to_asymmetric_extraction :
    LocalSafeA mutualEnables ∧
    LocalSafeA extractEnables ∧
    (InDepClosure mutualEnables (fun x => x = false) true ∧
     InDepClosure mutualEnables (fun x => x = true) false) ∧
    (InDepClosure extractEnables (fun x => x = false) true ∧
     ¬ InDepClosure extractEnables (fun x => x = true) false) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨true, Bool.noConfusion⟩
  · exact ⟨true, ⟨rfl, rfl⟩⟩
  · exact InDepClosure.step true false (InDepClosure.base false rfl) Bool.noConfusion
  · exact InDepClosure.step false true (InDepClosure.base true rfl) Bool.noConfusion
  · exact InDepClosure.step true false (InDepClosure.base false rfl) ⟨rfl, rfl⟩
  · intro hIn
    have hInv : ∀ x, InDepClosure extractEnables (fun y => y = true) x → x = true := by
      intro x hx
      induction hx with
      | base v hv => exact hv
      | step u _ _ hEn _ => exact hEn.1
    have hFalseEqTrue : false = true := hInv false hIn
    exact Bool.noConfusion hFalseEqTrue

/-- Insulated 3-node enabling system: `0` (actor) and `1` (host) form a closed loop,
    while `2` (external victim) has zero enabling edges feeding `{0, 1}`. -/
def insulatedEnables (u v : Fin 3) : Prop :=
  (u.val = 1 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 1)

/-- Counterexample CE34 (`0` axioms — Irreducible Evaluative Horizon on Insulated Harm):
    Even full endogenous dependency closure (`InDepClosure`) detects `1` (host) inside
    actor `0`'s closure yet provably CANNOT include insulated external victim `2`
    (`¬ InDepClosure insulatedEnables {0} 2`), establishing a permanent limit on
    structural dependency closure alone relative to wider evaluative discernment. -/
theorem u3_ce34_insulated_external_harm_proves_irreducible_evaluative_horizon :
    InDepClosure insulatedEnables (fun x => x.val = 0) ⟨1, by decide⟩ ∧
    ¬ InDepClosure insulatedEnables (fun x => x.val = 0) ⟨2, by decide⟩ := by
  refine ⟨?_, ?_⟩
  · exact InDepClosure.step (1 : Fin 3) (0 : Fin 3)
      (InDepClosure.base (0 : Fin 3) rfl) (Or.inl ⟨rfl, rfl⟩)
  · intro hIn
    have hNe : ∀ x, InDepClosure insulatedEnables (fun y => y.val = 0) x → x.val ≠ 2 := by
      intro x hx
      induction hx with
      | base v hv => rw [hv]; exact by decide
      | step u _ _ hEn _ =>
        rcases hEn with ⟨hu1, _⟩ | ⟨hu0, _⟩
        · rw [hu1]; exact by decide
        · rw [hu0]; exact by decide
    exact hNe (2 : Fin 3) hIn rfl

end GRF.EndogenousBoundaries
