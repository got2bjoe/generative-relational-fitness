/-
  GRF/SecondOrderConstitution.lean

  Phase Q2 — Second-Order Constitution & Flattening Boundary (Counterexamples CE20–CE21).

  Investigates rigorously what second-order constitution adds beyond fixed first-order
  transitions (`GRF.GRFWorldCore`):
    1. Counterexample CE20 (`q2_ce20_closed_second_order_flattens_to_first_order`, `0` axioms):
       Any closed predetermined second-order system `SecondOrderGRF W Φ P` flattens
       losslessly onto `GRFSpace (W × Φ) P`, preserving transitions, admissibility,
       and viability kernels identically — proving closed predetermined meta-rules do NOT
       transcend larger predetermined state spaces by themselves.
    2. `q2_second_order_non_markovian_on_base_carrier` (`0` axioms):
       Over the base relational carrier `W` alone (`Bool`), second-order reconditioning of
       conditions `Φ` creates genuine operational non-Markovianity: NO Level-0 system on `W`
       has identical admissibility across contexts `(w, φ)`.
    3. `q2_atemporal_second_order_context_constitution` (`0` axioms):
       Demonstrates purely atemporal context dependence (`atempCond`) without clocks or
       successive time steps, where relational context `ctx` flips which pairs are admissible.
    4. Counterexample CE21 (`q2_ce21_open_reconditioning_breaks_static_conservation`, `0` axioms):
       Open variable-carrier configuration spawning (`openSpawnGRF : GRFSpace Nat Unit`)
       preserves unbounded viability (`ViableKernel openSpawnGRF (fun _ => True)`) while
       violating every static fixed-carrier conservation invariant (`m ≠ n` everywhere).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore

namespace GRF.SecondOrderConstitution

open GRF.GRFWorldCore

/-- Explicit 2-level system where participation transforms both configuration `W` and condition `Φ`. -/
structure SecondOrderGRF (W Φ P : Type) where
  Step2 : W → Φ → P → W → Φ → Prop

/-- Exact flattening of a closed `SecondOrderGRF` into a Level-0 `GRFSpace (W × Φ) P`. -/
def flattenSecondOrder {W Φ P : Type} (M : SecondOrderGRF W Φ P) : GRFSpace (W × Φ) P where
  Fit s p s' := M.Step2 s.1 s.2 p s'.1 s'.2

/-- Counterexample CE20 (`0` axioms — Closed Second-Order Systems Flatten Losslessly):
    Any fixed closed `SecondOrderGRF W Φ P` is relationally identical to `flattenSecondOrder M`
    on `W × Φ` across transitions, admissibility, and viability kernels. -/
theorem q2_ce20_closed_second_order_flattens_to_first_order
    {W Φ P : Type} (M : SecondOrderGRF W Φ P) :
    (∀ w φ p w' φ', (flattenSecondOrder M).Fit (w, φ) p (w', φ') ↔ M.Step2 w φ p w' φ') ∧
    (∀ w φ p, Admissible (flattenSecondOrder M) (w, φ) p ↔ ∃ w' φ', M.Step2 w φ p w' φ') ∧
    (∀ S : W × Φ → Prop, ViableKernel (flattenSecondOrder M) S ↔
      ∀ w φ, S (w, φ) → ∃ p w' φ', M.Step2 w φ p w' φ' ∧ S (w', φ')) := by
  refine ⟨fun _ _ _ _ _ => Iff.rfl, ?_, ?_⟩
  · intro w φ p
    constructor
    · rintro ⟨⟨w', φ'⟩, h⟩; exact ⟨w', φ', h⟩
    · rintro ⟨w', φ', h⟩; exact ⟨(w', φ'), h⟩
  · intro S
    constructor
    · intro hV w φ hs
      obtain ⟨p, ⟨w', φ'⟩, hfit, hs'⟩ := hV (w, φ) hs
      exact ⟨p, w', φ', hfit, hs'⟩
    · intro hV ⟨w, φ⟩ hs
      obtain ⟨p, w', φ', hstep, hs'⟩ := hV w φ hs
      exact ⟨p, (w', φ'), hstep, hs'⟩

/-- Concrete 2-level witness whose admissibility depends strictly on condition `φ : Bool`. -/
def step2Base : SecondOrderGRF Bool Bool Bool where
  Step2 w φ p w' φ' := w = false ∧ φ = false ∧ p = true ∧ w' = true ∧ φ' = true

/-- Q2.2 (`0` axioms): Second-order condition dependence is non-factorizable (non-Markovian)
    with respect to any first-order `GRFSpace` defined solely on the base carrier `W`. -/
theorem q2_second_order_non_markovian_on_base_carrier :
    ¬ ∃ G0 : GRFSpace Bool Bool,
      ∀ w φ p : Bool, Admissible (flattenSecondOrder step2Base) (w, φ) p ↔ Admissible G0 w p := by
  rintro ⟨G0, hEq⟩
  have hadmFalse : Admissible (flattenSecondOrder step2Base) (false, false) true :=
    ⟨(true, true), rfl, rfl, rfl, rfl, rfl⟩
  have hG0 : Admissible G0 false true := (hEq false false true).mp hadmFalse
  have hadmTrue : Admissible (flattenSecondOrder step2Base) (false, true) true :=
    (hEq false true true).mpr hG0
  rcases hadmTrue with ⟨_, _, hcontra, _⟩
  exact Bool.noConfusion hcontra

/-- Purely atemporal context-dependent compatibility: zero time steps or chronological state. -/
def atempCond (ctx a b : Bool) : Prop :=
  if ctx then (a = b) else (a ≠ b)

/-- Q2.3 (`0` axioms): In an atemporal relational field, outer context `ctx` determines which
    local relational pairs `(a, b)` are compatible without invoking temporal succession. -/
theorem q2_atemporal_second_order_context_constitution :
    atempCond false false true ∧ ¬ atempCond true false true ∧ atempCond true false false := by
  refine ⟨Bool.noConfusion, ?_, rfl⟩
  intro h
  exact Bool.noConfusion h

/-- Open variable-carrier spawning system on `Nat` modeling unbounded carrier growth. -/
def openSpawnGRF : GRFSpace Nat Unit where
  Fit n _ m := m = n + 1

/-- Counterexample CE21 (`0` axioms — Open Reconditioning Escapes Static Conservation):
    `openSpawnGRF` is indefinitely viable across all `Nat`, yet admits no static fixed-carrier
    conservation (`m ≠ n` at every participation step). -/
theorem q2_ce21_open_reconditioning_breaks_static_conservation :
    ViableKernel openSpawnGRF (fun _ => True) ∧
    (∀ n m : Nat, openSpawnGRF.Fit n () m → m ≠ n) := by
  refine ⟨?_, ?_⟩
  · intro n _
    exact ⟨(), n + 1, rfl, trivial⟩
  · intro n m hm hEq
    rw [hm] at hEq
    exact Nat.succ_ne_self n hEq

end GRF.SecondOrderConstitution
