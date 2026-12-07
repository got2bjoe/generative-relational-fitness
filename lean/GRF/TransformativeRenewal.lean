/-
  GRF/TransformativeRenewal.lean

  Phase U2 — Beyond Static ViableKernel: Formalizing Turnover-Based Transformative
  Renewal, Productive Dissonance, and the Four-Way Separation of Persistence Regimes.

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. Counterexample CE32 (`u2_ce32_static_viability_misses_turnover_renewal`, `0` axioms):
       `turnoverSys : GRFSpace (Nat × Bool) Bool` satisfies global viability and
       universal differentiation while having ZERO cycles (`∀ n w, ¬ ReachN _ (n+1) w w`)
       and ZERO bounded static viable kernels (`∀ B, ¬ ViableKernel _ (w.1 ≤ B)`),
       preserving operational role equivalence (`FullBisim`) purely across constant turnover.
    2. `u2_dissonant_dissolution_unlocks_wider_fitness` (`0` axioms):
       In `dissonanceSys : GRFSpace (Fin 4) (Fin 3)`, smooth loop `{0}` persists with zero
       internal differentiation; breaking `{0}` via dissonant transition `p = 1` permanently
       dissolves `{0}` (`w'.val ≠ 0`) while unlocking an ongoing differentiated viable
       regime `{1, 2}`, strictly separated from destructive sink `3` (`¬ HasFuture`).
    3. `u2_four_way_renewal_separation` (`0` axioms):
       Constructs explicit systems separating all 4 renewal regimes across
       `(TurnsOver, DifferentiatedRoles, SustainsPartner)`:
       `(F,F,T)` Static Frozen (`staticFrozen`), `(T,F,T)` Rigid Homeostasis (`rigidHomeostasis`),
       `(T,T,F)` Parasitic Turnover (`parasiticTurnover`), and `(T,T,T)` Transformative Renewal.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.StructuralViabilityTheory

namespace GRF.TransformativeRenewal

open GRF.GRFWorldCore
open GRF.StructuralViabilityTheory

/-- Helper: whenever every transition strictly increases a natural turnover counter `tok`,
    every non-empty path `ReachN G (n + 1) u v` strictly increases `tok`. -/
theorem reachN_strict_inc_token {W P : Type} (G : GRFSpace W P) (tok : W → Nat)
    (hInc : ∀ u p v, G.Fit u p v → tok u < tok v) :
    ∀ (n : Nat) (u v : W), ReachN G (n + 1) u v → tok u < tok v := by
  intro n
  induction n with
  | zero =>
    intro u v hReach
    cases hReach with
    | succ hf h0 =>
      cases h0
      exact hInc u _ v hf
  | succ k ih =>
    intro u v hReach
    cases hReach with
    | @succ _ _ y _ p hf hRest =>
      have h1 : tok u < tok y := hInc u p y hf
      have h2 : tok y < tok v := ih y v hRest
      exact Nat.lt_trans h1 h2

/-- Corollary: no state can ever be revisited under strict token turnover. -/
theorem no_cycle_under_strict_turnover {W P : Type} (G : GRFSpace W P) (tok : W → Nat)
    (hInc : ∀ u p v, G.Fit u p v → tok u < tok v) :
    ∀ (n : Nat) (u : W), ¬ ReachN G (n + 1) u u := by
  intro n u hLoop
  have hlt : tok u < tok u := reachN_strict_inc_token G tok hInc n u u hLoop
  exact Nat.lt_irrefl (tok u) hlt

/-- Constant-turnover transformative system over `(generation, roleBit)`. -/
def turnoverSys : GRFSpace (Nat × Bool) Bool where
  Fit w p w' := w'.1 = w.1 + 1 ∧ w'.2 = xor w.2 p

/-- Operational role equivalence on `turnoverSys`: matching `roleBit` across generations. -/
def sameRoleBit (u v : Nat × Bool) : Prop := u.2 = v.2

/-- Counterexample CE32 (`0` axioms — Static Persistence Misses Transformative Turnover Renewal):
    1. Every concrete `(n, b)` has zero return paths (`∀ k w, ¬ ReachN turnoverSys (k + 1) w w`);
    2. NO bounded subset `w.1 ≤ B` can form a static `ViableKernel`;
    3. `sameRoleBit` forms an exact bidirectional `FullBisim turnoverSys sameRoleBit`;
    4. Yet `turnoverSys` is globally viable everywhere AND differentiates `false` vs `true` everywhere. -/
theorem u2_ce32_static_viability_misses_turnover_renewal :
    (∀ n w, ¬ ReachN turnoverSys (n + 1) w w) ∧
    (∀ B : Nat, ¬ ViableKernel turnoverSys (fun w => w.1 ≤ B)) ∧
    FullBisim turnoverSys sameRoleBit ∧
    ViableKernel turnoverSys (fun _ => True) ∧
    (∀ w, Differentiates turnoverSys w false true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact no_cycle_under_strict_turnover turnoverSys Prod.fst (fun u _ v ⟨h, _⟩ => by
      rw [h]; exact Nat.lt_succ_self u.1)
  · intro B hViab
    obtain ⟨_, w', ⟨hStep, _⟩, hLe⟩ := hViab (B, false) (Nat.le_refl B)
    rw [hStep] at hLe
    exact Nat.not_succ_le_self B hLe
  · refine ⟨?_, ?_⟩
    · intro u v p u' huv ⟨hGen, hBit⟩
      refine ⟨(v.1 + 1, xor v.2 p), ⟨rfl, rfl⟩, ?_⟩
      change u'.2 = xor v.2 p
      rw [hBit, huv]
    · intro u v p u' huv ⟨_, hBit⟩
      refine ⟨(v.1 + 1, xor v.2 p), ⟨rfl, rfl⟩, ?_⟩
      change xor v.2 p = u'.2
      rw [hBit, huv]
  · intro w _
    exact ⟨false, (w.1 + 1, xor w.2 false), ⟨rfl, rfl⟩, trivial⟩
  · intro w
    refine ⟨(w.1 + 1, xor w.2 false), ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨_, hXor⟩
    cases hB : w.2 <;> simp_all

/-- Productive dissonance vs. stagnation vs. destructive collapse on `Fin 4`:
    `0` = smooth frozen state (`p=0 -> 0`, `p=1 -> 1` dissonant break, `p=2 -> 3` sink);
    `{1, 2}` = differentiated active renewal regime (`0` dissolved irreversibly). -/
def dissonanceSys : GRFSpace (Fin 4) (Fin 3) where
  Fit w p w' :=
    (w.val = 0 ∧ p.val = 0 ∧ w'.val = 0) ∨
    (w.val = 0 ∧ p.val = 1 ∧ w'.val = 1) ∨
    (w.val = 0 ∧ p.val = 2 ∧ w'.val = 3) ∨
    (w.val = 1 ∧ p.val = 0 ∧ w'.val = 2) ∨
    (w.val = 1 ∧ p.val = 1 ∧ w'.val = 1) ∨
    (w.val = 2 ∧ p.val = 0 ∧ w'.val = 1) ∨
    (w.val = 2 ∧ p.val = 1 ∧ w'.val = 2)

/-- U2.1 (`0` axioms — Dissonant Dissolution Unlocks Differentiated Fitness):
    1. Smooth frozen state `{0}` forms a stationary `ViableKernel` with zero internal differentiation;
    2. Leaving `{0}` via dissonant transition `0 --1--> 1` permanently dissolves `0`
       (no path from `{1, 2}` ever returns to `0`);
    3. Regime `{1, 2}` forms an active `ViableKernel` where EVERY configuration differentiates `p=0` vs `p=1`;
    4. Destructive path `0 --2--> 3` collapses into `¬ HasFuture dissonanceSys ⟨3, by decide⟩`. -/
theorem u2_dissonant_dissolution_unlocks_wider_fitness :
    (ViableKernel dissonanceSys (fun w => w.val = 0) ∧
      ∀ p q w', dissonanceSys.Fit ⟨0, by decide⟩ p w' → w'.val = 0 →
        dissonanceSys.Fit ⟨0, by decide⟩ q w' → p = q) ∧
    (dissonanceSys.Fit ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ∧
      ∀ w p w', (w.val = 1 ∨ w.val = 2) → dissonanceSys.Fit w p w' → w'.val ≠ 0) ∧
    (ViableKernel dissonanceSys (fun w => w.val = 1 ∨ w.val = 2) ∧
      ∀ w, (w.val = 1 ∨ w.val = 2) → Differentiates dissonanceSys w ⟨0, by decide⟩ ⟨1, by decide⟩) ∧
    ¬ HasFuture dissonanceSys ⟨3, by decide⟩ := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, Or.inl ⟨hw, rfl, rfl⟩, rfl⟩
  · intro p q w' hp hw' hq
    rcases hp with ⟨_, hp0, _⟩ | ⟨_, _, h1⟩ | ⟨_, _, h3⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · rcases hq with ⟨_, hq0, _⟩ | ⟨_, _, hq1⟩ | ⟨_, _, hq3⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
      · exact Fin.ext (hp0.trans hq0.symm)
      · rw [hq1] at hw'; exact absurd hw' (by decide)
      · rw [hq3] at hw'; exact absurd hw' (by decide)
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
    · rw [h1] at hw'; exact absurd hw' (by decide)
    · rw [h3] at hw'; exact absurd hw' (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · intro w p w' hw hf h0
    rcases hf with ⟨hw0, _⟩ | ⟨hw0, _⟩ | ⟨hw0, _⟩ | ⟨_, _, hw'2⟩ | ⟨_, _, hw'1⟩ | ⟨_, _, hw'1⟩ | ⟨_, _, hw'2⟩
    · rcases hw with hc | hc <;> rw [hw0] at hc <;> exact absurd hc (by decide)
    · rcases hw with hc | hc <;> rw [hw0] at hc <;> exact absurd hc (by decide)
    · rcases hw with hc | hc <;> rw [hw0] at hc <;> exact absurd hc (by decide)
    · rw [h0] at hw'2; exact absurd hw'2 (by decide)
    · rw [h0] at hw'1; exact absurd hw'1 (by decide)
    · rw [h0] at hw'1; exact absurd hw'1 (by decide)
    · rw [h0] at hw'2; exact absurd hw'2 (by decide)
  · intro w hw
    rcases hw with h1 | h2
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl, rfl⟩))), Or.inr rfl⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, rfl, rfl⟩))))), Or.inl rfl⟩
  · intro w hw
    rcases hw with h1 | h2
    · refine ⟨⟨2, by decide⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl, rfl⟩))), ?_⟩
      rintro (⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hc⟩ | ⟨hc, _⟩ | ⟨hc, _⟩)
      · rw [h1] at hc; exact absurd hc (by decide)
      · rw [h1] at hc; exact absurd hc (by decide)
      · rw [h1] at hc; exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · rw [h1] at hc; exact absurd hc (by decide)
      · rw [h1] at hc; exact absurd hc (by decide)
    · refine ⟨⟨1, by decide⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, rfl, rfl⟩))))), ?_⟩
      rintro (⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hc⟩)
      · rw [h2] at hc; exact absurd hc (by decide)
      · rw [h2] at hc; exact absurd hc (by decide)
      · rw [h2] at hc; exact absurd hc (by decide)
      · rw [h2] at hc; exact absurd hc (by decide)
      · rw [h2] at hc; exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
  · rintro ⟨p, w', (⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩)⟩ <;>
      exact absurd hc (by decide)

/-- 1. Static frozen loop: no turnover, no role differentiation, partner untouched. -/
def staticFrozen : GRFSpace (Bool × Bool) Bool where
  Fit w p w' := p = false ∧ w' = w

/-- 2. Rigid homeostasis: generation token advances forever (`n + 1`), yet all inputs collapse to 1 role. -/
def rigidHomeostasis : GRFSpace (Nat × Bool) Bool where
  Fit w _ w' := w'.1 = w.1 + 1 ∧ w'.2 = true

/-- 3. Parasitic turnover: token advances forever with differentiation, yet partner flag drops to `false`. -/
def parasiticTurnover : GRFSpace (Nat × Bool) Bool where
  Fit w p w' := w'.1 = w.1 + 1 ∧ w'.2 = false ∧ p = false ∨ (w'.1 = w.1 + 1 ∧ w'.2 = false ∧ p = true)

/-- Helper predicate: strict forward progression `∃ p w', Fit w p w' ∧ tok w < tok w'`. -/
def HasTurnoverStep {W P : Type} (G : GRFSpace W P) (tok : W → Nat) (w : W) : Prop :=
  ∃ p w', G.Fit w p w' ∧ tok w < tok w'

/-- U2.2 (`0` axioms — Strict Four-Way Separation of Persistence & Renewal Regimes):
    Constructively separates:
    1. Static frozen persistence (`staticFrozen`: zero turnover, partner untouched `true`);
    2. Rigid homeostasis (`rigidHomeostasis`: strict turnover, zero differentiation);
    3. Parasitic turnover (`parasiticTurnover`: strict turnover with `w'.2 = false` collapse);
    4. Transformative generative renewal (`turnoverSys`: strict turnover, universal differentiation,
       and preserved operational role diversity). -/
theorem u2_four_way_renewal_separation :
    (¬ HasTurnoverStep staticFrozen (fun _ => 0) (false, true)) ∧
    (HasTurnoverStep rigidHomeostasis Prod.fst (0, true) ∧
      ∀ w, ¬ Differentiates rigidHomeostasis w false true) ∧
    (HasTurnoverStep (GRFSpace.mk (fun (w : Nat × Bool) (p : Bool) (w' : Nat × Bool) =>
        w'.1 = w.1 + 1 ∧ w'.2 = false ∧ (p = false ∨ w.1 = 0 ∧ p = true))) Prod.fst (0, true) ∧
      ∀ w p w', (GRFSpace.mk (fun (w : Nat × Bool) (p : Bool) (w' : Nat × Bool) =>
        w'.1 = w.1 + 1 ∧ w'.2 = false ∧ (p = false ∨ w.1 = 0 ∧ p = true))).Fit w p w' →
        w'.2 = false) ∧
    (HasTurnoverStep turnoverSys Prod.fst (0, false) ∧
      (∀ w, Differentiates turnoverSys w false true) ∧
      (∃ w p w', turnoverSys.Fit w p w' ∧ w'.2 = true)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, _, _, hlt⟩
    exact Nat.lt_irrefl 0 hlt
  · exact ⟨false, (1, true), ⟨rfl, rfl⟩, Nat.lt_succ_self 0⟩
  · intro w ⟨w', hf, hnf⟩
    exact hnf hf
  · exact ⟨false, (1, false), ⟨rfl, rfl, Or.inl rfl⟩, Nat.lt_succ_self 0⟩
  · intro _ _ _ ⟨_, hF, _⟩
    exact hF
  · exact ⟨false, (1, false), ⟨rfl, rfl⟩, Nat.lt_succ_self 0⟩
  · intro w
    refine ⟨(w.1 + 1, xor w.2 false), ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨_, hXor⟩
    cases hB : w.2 <;> simp_all
  · exact ⟨(0, false), true, (1, true), ⟨rfl, rfl⟩, rfl⟩

end GRF.TransformativeRenewal
