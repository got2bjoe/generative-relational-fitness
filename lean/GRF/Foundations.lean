/-
  GRF/Foundations.lean

  Charter definitions and foundational structural distinctions for:
    - Information (consequential differentiation)
    - Intelligence (substrate-independent organization of information)
    - Wisdom (relational fitness through which possibilities stay coherent,
      consequential, and capable of further becoming)

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.Foundations

/-- A consequential difference is a contrast operative within a specified participation. -/
structure ConsequentialDiff (X O : Type u) where
  probe : X → O
  witnessA : X
  witnessB : X
  differs : probe witnessA ≠ probe witnessB

/-- Substrate-independent informational organization: carrier `X`, probes `probe`,
    and partial organizing operation `op` with NO complexity, biological, or goal threshold. -/
structure InfoOrg (X : Type u) (O : Type v) where
  probe : X → O
  op : X → X → Option X

/-- Threefold relational fitness (wisdom): coherence, consequentiality, and further becoming.
    Relational fitting evaluates participation; it does NOT prescribe generative machinery. -/
structure RelationalFitness where
  coherent : Prop
  consequential : Prop
  furtherBecoming : Prop

/-- Full generative relational fitness requires all three aspects simultaneously. -/
def RelationalFitness.IsFullWisdom (rf : RelationalFitness) : Prop :=
  rf.coherent ∧ rf.consequential ∧ rf.furtherBecoming

/-- Definition: two organizations over arbitrary substrates have the same minimal
    binary quotient if a quotient map respects `probe` and total `op` onto `Bool`. -/
def SharesBinaryQuotient {X₁ : Type u} {X₂ : Type v} (o₁ : InfoOrg X₁ Bool) (o₂ : InfoOrg X₂ Bool)
    (q₁ : X₁ → Bool) (q₂ : X₂ → Bool) (hatOp : Bool → Bool → Bool) : Prop :=
  (∀ x, o₁.probe x = q₁ x) ∧
  (∀ x, o₂.probe x = q₂ x) ∧
  (∀ x y z, o₁.op x y = some z → q₁ z = hatOp (q₁ x) (q₁ y)) ∧
  (∀ x y z, o₂.op x y = some z → q₂ z = hatOp (q₂ x) (q₂ y))

/-- Counterexample (Primacy Without Separation §4): a terminal consequential difference
    can satisfy coherence and consequentiality while failing full wisdom (`¬furtherBecoming`). -/
theorem terminal_consequential_not_wise :
    ∃ rf : RelationalFitness,
      rf.coherent ∧ rf.consequential ∧ ¬rf.IsFullWisdom := by
  refine ⟨⟨True, True, False⟩, trivial, trivial, ?_⟩
  intro h
  exact h.2.2

/-- Zero-threshold theorem: a minimal `Bool` flip instantiates `InfoOrg` with zero
    compounding, zero recursion, zero biological substrate, and zero external purpose. -/
def simpleToggle : InfoOrg Bool Bool where
  probe := id
  op := fun x _ => some (!x)

theorem simple_toggle_is_intelligence :
    simpleToggle.probe false ≠ simpleToggle.probe true ∧
    simpleToggle.op false false = some true ∧
    simpleToggle.op true false = some false := by
  decide

end GRF.Foundations
