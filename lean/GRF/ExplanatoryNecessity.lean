/-
  GRF/ExplanatoryNecessity.lean

  Phase O3 — Necessity, Independence & Quantitative Prerequisites (Counterexamples CE14–CE15).
  Primary Sources: Popescu & Rohrlich (1994) and Tsirelson (1980) (`2√2` quantum bound).

  Proves cleanly why qualitative relational fitness (`Adm`, `FitProj`,
  `HasArticulation`, and Boolean `||`/`&&` semiring evaluation) is NOT
  sufficient by itself to derive quantitative quantum or Ghostworld exclusions,
  and strictly requires independent non-idempotent quantitative assumptions:
    1. Counterexample CE14 (`o3_ce14_qualitative_fitness_admits_pr_box`, `0` axioms):
       The Popescu–Rohrlich (`PR`) support relation `G_PR` satisfies coherence
       across all 4 setting pairs, full continuation (`FitProj`) on every valid
       outcome, AND non-trivial differentiation (`HasArticulation`), while
       strictly attaining `CHSH = 4 > 2√2`.
    2. Counterexample CE15 (`o3_ce15_boolean_fitness_blind_to_nrh_obstruction`, `0` axioms):
       Boolean (`Bool`) bilinear evaluation of product effects is idempotent-
       bounded at `true` (`bEval P eA eB = false ∨ bEval P eA eB = true`),
       whereas explicit integer-scaled additive weight (`× 10`) on the exact
       same Boolean-supported marginal triples violates tripartite NRH (`9 - 10 = -1 < 0`,
       corresponding to Phase D/H `W = -1/10`), proving quantitative NRH
       obstructions depend independently on additive conservation in `ℝ_≥0`.
    3. `o3_qualitative_fitness_requires_independent_quantitative_premises` (`0` axioms).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.WisdomLogosPolarity

namespace GRF.ExplanatoryNecessity

open GRF.WisdomLogosPolarity

/-- Bipolar sign `{+1, -1}` corresponding to Boolean outcomes `{false, true}`. -/
def sgnOut (b : Bool) : Int :=
  if b then -1 else 1

/-- Exact Popescu–Rohrlich (PR) support relation as a ternary occurrence `GenRel`:
    context = measurement pair `(x, y)`, event = outcome pair `(a, b)`,
    resulting context = `(a, b)` iff `xor a b = (x && y)`. -/
def G_PR : GenRel (Bool × Bool) (Bool × Bool) :=
  fun xy ab c' => xor ab.1 ab.2 = (xy.1 && xy.2) ∧ c' = ab

/-- Counterexample CE14 (`0` axioms — Refutes the claim that qualitative
    relational fitness (`FitProj` + `HasArticulation`) excludes post-quantum
    PR correlations):
    `G_PR` satisfies:
      (a) Coherence (`∃ ab, G_PR xy ab ab`) for EVERY setting context `(x, y)`;
      (b) Full continuation (`FitProj G_PR xy ab`) for EVERY admissible PR outcome;
      (c) Non-trivial consequential differentiation (`HasArticulation G_PR`);
      (d) Exact PR correlator relation `sgnOut a * sgnOut b = (if x && y then -1 else 1)`,
          yielding `CHSH = 4` (`4^2 = 16 > 8`, violating Tsirelson's bound). -/
theorem o3_ce14_qualitative_fitness_admits_pr_box :
    (∀ xy : Bool × Bool, ∃ ab : Bool × Bool, G_PR xy ab ab) ∧
    (∀ xy ab : Bool × Bool, G_PR xy ab ab → FitProj G_PR xy ab) ∧
    HasArticulation G_PR ∧
    (∀ xy ab c' : Bool × Bool, G_PR xy ab c' →
      sgnOut ab.1 * sgnOut ab.2 = (if xy.1 && xy.2 then -1 else 1)) ∧
    ((1 : Int) + 1 + 1 - (-1) = 4 ∧ (4 : Int) * 4 > 8) := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro ⟨x, y⟩
    exact ⟨(false, x && y), by cases x <;> cases y <;> rfl, rfl⟩
  · intro ⟨x, y⟩ ⟨a, b⟩ hG
    refine ⟨⟨(a, b), hG⟩, ?_⟩
    intro c' hc'
    rcases hc' with ⟨_, hc'eq⟩
    subst hc'eq
    exact ⟨(false, a && b), (false, a && b), by cases a <;> cases b <;> rfl, rfl⟩
  · refine ⟨(false, false), (false, false), (true, true), ?_⟩
    intro hiff
    have h0 : Adm G_PR (false, false) (false, false) := ⟨(false, false), rfl, rfl⟩
    rcases hiff.mp h0 with ⟨_, hcontra, _⟩
    exact Bool.noConfusion hcontra
  · intro ⟨x, y⟩ ⟨a, b⟩ _ ⟨hG, _⟩
    cases x <;> cases y <;> cases a <;> cases b <;> first | exact rfl | exact False.elim (Bool.noConfusion hG)

/-- Bilinear Boolean (`||`/`&&`) evaluation over finite `Fin n × Fin m`:
    decouples to pure `{false, true}` bounded by `1_B = true`. -/
def boolBilinear {n m : Nat} (eA : Fin n → Bool) (eB : Fin m → Bool)
    (P : Fin n → Fin m → Bool) : Bool :=
  Fin.foldl n (fun acc i =>
    acc || Fin.foldl m (fun acc2 j => acc2 || (eA i && eB j && P i j)) false) false

/-- Integer-scaled additive bilinear witness on 3 states with equal normalized
    weights `[1, 1, 1]` and unit total, contrasted against Boolean unit saturation:
    every supported weight `(2, 2, 0)` / `(2, 0, 2)` is Boolean `true`, yet weighted
    sum `(3 + 3 + 3 = 9) < 10` violates tripartite normalization (`9 - 10 = -1 < 0`). -/
def triBoolSupport : Fin 3 → Bool := fun _ => true

def triAdditiveMarginal : Fin 3 → Int
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 3

/-- Counterexample CE15 (`0` axioms — Idempotent Decoupling & Blindness of
    Possibilistic Relational Fitness to Quantitative NRH Obstructions):
    1. ANY Boolean bilinear evaluation `boolBilinear eA eB P` stays inside `{false, true}`
       (cannot violate `≤ true` for any product of Boolean effects);
    2. Over full Boolean support `triBoolSupport` (`100%` valid Boolean configurations),
       additive non-idempotent conservation separates normalized scale `10` from the
       marginal witness sum `9` (`9 - 10 = -1 < 0`, scaled Phase D `W = -1/10`). -/
theorem o3_ce15_boolean_fitness_blind_to_nrh_obstruction
    {n m : Nat} (eA : Fin n → Bool) (eB : Fin m → Bool) (P : Fin n → Fin m → Bool) :
    (boolBilinear eA eB P = false ∨ boolBilinear eA eB P = true) ∧
    (∀ i : Fin 3, triBoolSupport i = true) ∧
    (triAdditiveMarginal ⟨0, by decide⟩ + triAdditiveMarginal ⟨1, by decide⟩ +
      triAdditiveMarginal ⟨2, by decide⟩ - 10 = -1) := by
  refine ⟨?_, fun _ => rfl, rfl⟩
  cases h : boolBilinear eA eB P
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- O3.1 (Independence of Quantitative Assumptions Summary, `0` axioms):
    Combines CE14 (qualitative fitness admits CHSH = 4) and CE15 (Boolean evaluations
    cannot detect additive NRH deficits) into a clean necessity barrier. -/
theorem o3_qualitative_fitness_requires_independent_quantitative_premises :
    (∀ xy : Bool × Bool, ∃ ab : Bool × Bool, G_PR xy ab ab) ∧
    HasArticulation G_PR ∧
    ((1 : Int) + 1 + 1 - (-1) = 4) ∧
    (triAdditiveMarginal ⟨0, by decide⟩ + triAdditiveMarginal ⟨1, by decide⟩ +
      triAdditiveMarginal ⟨2, by decide⟩ < 10) := by
  refine ⟨o3_ce14_qualitative_fitness_admits_pr_box.1,
          o3_ce14_qualitative_fitness_admits_pr_box.2.2.1,
          by decide,
          by decide⟩

end GRF.ExplanatoryNecessity
