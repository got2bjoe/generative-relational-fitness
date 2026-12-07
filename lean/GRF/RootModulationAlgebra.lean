/-
  GRF/RootModulationAlgebra.lean

  Phase T8 Addendum — Voice-Modulated Potential Algebra (CE41).

  Formalizes a strictly abstract, domain-general algebra of relational voice
  modulations (`GenVoice`: `simple`, `reflexive`, `reciprocal`, `causative`) over
  unfixed relational potentials `R : X → X → Prop`, motivated structurally by
  root-and-template process grammars alongside the other grammatical traditions
  examined in Phase T.

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. Counterexample CE41 (`t8_ce41_voice_modulation_non_factorizable_and_non_commutative`):
       - Mutual articulation under `reciprocal` voice (`seedToggleProp`) does NOT
         factorize into independent standalone unary node predicates `(P x ∧ Q y)`;
       - `reflexive` and `causative` voices strictly fail to commute:
         `causative(reflexive(seedToggleProp))` is everywhere empty, whereas
         `reflexive(causative(seedToggleProp))` holds at every realization `x : Bool`
         (emergent self-coherence through mediated alterity);
       - `reciprocal` and `causative` voices strictly fail to commute on `Node4`:
         `causative(reciprocal(seedCycle4Prop))` is everywhere empty, whereas
         `reciprocal(causative(seedCycle4Prop))` holds at `.n0, .n2`
         (emergent indirect reciprocity).
    2. Structural Theorem (`t8_voice_modulation_bijection_invariance_and_idempotence`):
       - All four generative voices are universally invariant under relation-preserving
         bijections `(σ, σInv)`;
       - `reflexive` and `reciprocal` are universally idempotent, while `causative` is
         strictly non-idempotent on `seedCycle4Prop`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.RootModulationAlgebra

/-- Generative relational voice / modulation mode over an unfixed relational potential. -/
inductive GenVoice
  | simple
  | reflexive
  | reciprocal
  | causative

/-- Apply generative voice `v` to binary relational potential `R : X → X → Prop`:
    - `simple`: raw relational unfolding `R x y`
    - `reflexive`: self-coherent realization `x = y ∧ R x y`
    - `reciprocal`: symmetric co-constitution `R x y ∧ R y x`
    - `causative`: mediated two-step enabling `∃ z, R x z ∧ R z y`. -/
def ModVoiceProp {X : Type} (v : GenVoice) (R : X → X → Prop) : X → X → Prop :=
  match v with
  | .simple => R
  | .reflexive => fun x y => x = y ∧ R x y
  | .reciprocal => fun x y => R x y ∧ R y x
  | .causative => fun x y => ∃ z : X, R x z ∧ R z y

/-- Unpointed 2-potential toggle seed with zero standalone self-persistence. -/
def seedToggleProp (x y : Bool) : Prop :=
  x ≠ y

/-- Four-element directional carrier for indirect reciprocity witness. -/
inductive Node4
  | n0
  | n1
  | n2
  | n3

/-- Directed 4-cycle potential `n0 -> n1 -> n2 -> n3 -> n0` (pure inductive, `0` axioms). -/
inductive seedCycle4Prop : Node4 → Node4 → Prop
  | e01 : seedCycle4Prop .n0 .n1
  | e12 : seedCycle4Prop .n1 .n2
  | e23 : seedCycle4Prop .n2 .n3
  | e30 : seedCycle4Prop .n3 .n0

/-- Helper (`0` axioms): `seedCycle4Prop` has zero direct reciprocal pairs. -/
theorem seedCycle4_no_reciprocal (x y : Node4) :
    ¬ (seedCycle4Prop x y ∧ seedCycle4Prop y x) := by
  intro ⟨h1, h2⟩
  cases h1 <;> cases h2

/-- Counterexample CE41 (`0` axioms — Voice-Modulated Non-Factorizability & Non-Commutativity):
    1. `ModVoiceProp .reciprocal seedToggleProp` cannot factorize into standalone unary
       noun viabilities `P x ∧ Q y`;
    2. `reflexive` and `causative` voices fail to commute on `seedToggleProp`:
       `reflexive` alone is empty and `causative(reflexive)` is empty, yet
       `reflexive(causative)` holds at every `x : Bool`;
    3. `reciprocal` and `causative` voices fail to commute on `seedCycle4Prop`:
       `causative(reciprocal)` is empty, yet `reciprocal(causative)` holds at `(.n0, .n2)`. -/
theorem t8_ce41_voice_modulation_non_factorizable_and_non_commutative :
    (¬ ∃ P Q : Bool → Prop,
      ∀ x y : Bool, (P x ∧ Q y) ↔ ModVoiceProp .reciprocal seedToggleProp x y) ∧
    (∀ x y : Bool, ¬ ModVoiceProp .reflexive seedToggleProp x y) ∧
    (∀ x y : Bool, ¬ ModVoiceProp .causative (ModVoiceProp .reflexive seedToggleProp) x y) ∧
    (∀ x : Bool, ModVoiceProp .reflexive (ModVoiceProp .causative seedToggleProp) x x) ∧
    (∀ x y : Node4, ¬ ModVoiceProp .causative (ModVoiceProp .reciprocal seedCycle4Prop) x y) ∧
    ModVoiceProp .reciprocal (ModVoiceProp .causative seedCycle4Prop) .n0 .n2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨P, Q, h⟩
    have hft : P false ∧ Q true :=
      (h false true).mpr ⟨Bool.noConfusion, Bool.noConfusion⟩
    have htf : P true ∧ Q false :=
      (h true false).mpr ⟨Bool.noConfusion, Bool.noConfusion⟩
    have hff : ModVoiceProp .reciprocal seedToggleProp false false :=
      (h false false).mp ⟨hft.1, htf.2⟩
    exact hff.1 rfl
  · rintro x y ⟨hEq, hNe⟩
    exact hNe hEq
  · rintro x y ⟨z, ⟨hEq, hNe⟩, _⟩
    exact hNe hEq
  · intro x
    cases x
    · exact ⟨rfl, true, Bool.noConfusion, Bool.noConfusion⟩
    · exact ⟨rfl, false, Bool.noConfusion, Bool.noConfusion⟩
  · rintro x y ⟨z, hRec, _⟩
    exact seedCycle4_no_reciprocal x z hRec
  · exact ⟨⟨.n1, .e01, .e12⟩, ⟨.n3, .e23, .e30⟩⟩

/-- T8.2 (`0` axioms — Universal Bijection Invariance, Idempotence & Causative Non-Idempotence):
    1. Every generative voice `v : GenVoice` commutes with relation-preserving bijections;
    2. `reflexive` and `reciprocal` voices are universally idempotent;
    3. `causative` voice is strictly non-idempotent (`causative seedCycle4Prop .n0 .n2` holds
       whereas `causative (causative seedCycle4Prop) .n0 .n2` fails). -/
theorem t8_voice_modulation_bijection_invariance_and_idempotence :
    (∀ {X Y : Type} (v : GenVoice) (R1 : X → X → Prop) (R2 : Y → Y → Prop)
      (σ : X → Y) (σInv : Y → X),
      (∀ x, σInv (σ x) = x) →
      (∀ y, σ (σInv y) = y) →
      (∀ x y, R2 (σ x) (σ y) ↔ R1 x y) →
      ∀ x y : X, ModVoiceProp v R2 (σ x) (σ y) ↔ ModVoiceProp v R1 x y) ∧
    (∀ {X : Type} (R : X → X → Prop) (x y : X),
      ModVoiceProp .reflexive (ModVoiceProp .reflexive R) x y ↔ ModVoiceProp .reflexive R x y) ∧
    (∀ {X : Type} (R : X → X → Prop) (x y : X),
      ModVoiceProp .reciprocal (ModVoiceProp .reciprocal R) x y ↔ ModVoiceProp .reciprocal R x y) ∧
    (ModVoiceProp .causative seedCycle4Prop .n0 .n2 ∧
      ¬ ModVoiceProp .causative (ModVoiceProp .causative seedCycle4Prop) .n0 .n2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y v R1 R2 σ σInv hLeftInv hRightInv hPres x y
    cases v
    · exact hPres x y
    · constructor
      · rintro ⟨hEq, hR2⟩
        have hEqX : x = y := by
          calc x = σInv (σ x) := (hLeftInv x).symm
            _ = σInv (σ y) := congrArg σInv hEq
            _ = y := hLeftInv y
        exact ⟨hEqX, (hPres x y).mp hR2⟩
      · rintro ⟨hEqX, hR1⟩
        exact ⟨congrArg σ hEqX, (hPres x y).mpr hR1⟩
    · constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hPres x y).mp h1, (hPres y x).mp h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hPres x y).mpr h1, (hPres y x).mpr h2⟩
    · constructor
      · rintro ⟨zY, h1, h2⟩
        refine ⟨σInv zY, ?_, ?_⟩
        · apply (hPres x (σInv zY)).mp
          rw [hRightInv zY]
          exact h1
        · apply (hPres (σInv zY) y).mp
          rw [hRightInv zY]
          exact h2
      · rintro ⟨zX, h1, h2⟩
        exact ⟨σ zX, (hPres x zX).mpr h1, (hPres zX y).mpr h2⟩
  · intro X R x y
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1, h⟩⟩
  · intro X R x y
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, ⟨h.2, h.1⟩⟩⟩
  · refine ⟨⟨.n1, .e01, .e12⟩, ?_⟩
    rintro ⟨z, ⟨w1, h0w1, hw1z⟩, ⟨w2, hzw2, hw22⟩⟩
    cases h0w1; cases hw1z; cases hzw2; cases hw22

end GRF.RootModulationAlgebra
