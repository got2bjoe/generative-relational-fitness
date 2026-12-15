/-
  GRF/SubstanceObstructions.lean

  Phase C2 — Foundation Zero Obstructions & Boundaries (`C2.4–C2.6`, `CE124–CE127`).

  Applies Foundation Zero directly to the assumptions of `RPFrame` and
  `IsConstitutedSubstance`, proving four exact obstruction / boundary results
  in Core Lean 4 (`0` `sorry`, `0` `Classical.choice` across all four theorems):
    1. `CE124` (`['propext']`): Two-Sorted Re-Entry Obstruction (`TwoSortedRP P O`) — occurrences
       in a separate output sort `O` are invariant under arbitrary `O`-relabelings
       when viewed from `P`, and cardinality/injectivity obstructions forbid free
       re-entry into `P` without an explicit cross-sort embedding (`Fin 3 ↛ Fin 2`).
    2. `CE125` (`['propext']`): Single-Sorted Congruence Obstruction (`ambigFrame : RPFrame (Fin 4)`) —
       sharing a single carrier `X` (a single-sorted type) does NOT automatically
       yield determinate substantial participants when one relational pair `(0, 1)`
       articulates apart outcomes `2` and `3`.
    3. `CE126`: Universal Lawvere/Cantor Diagonal Non-Totality (`∀ X R`) — for EVERY
       carrier `X` and EVERY relation `R : X → X → Prop`, consequential differentiation
       (`X → Prop`) is strictly wider than substantial manifestation (`{ R s | s : X }`),
       witnessed constructively by `D := fun x => ¬ R x x`.
    4. `CE127`: Substance-First Extensional Underdetermination (`SubstFirstFrame X`) —
       `RPFrame X` stands in an exact `rfl` bijection with a static object-first
       compatibility/interaction table (`SubstFirstFrame X`), demonstrating that
       single-sorted extensional relational structures underdetermine ontological
       primacy claims (`CE12` / `CE51` / `CE106` boundary).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.SubstanceConstitution

namespace GRF.SubstanceObstructions

open GRF.SubstanceConstitution

/-! ### 1. Counterexample CE124 — Two-Sorted Re-Entry & Cardinality Obstruction -/

/-- Two-sorted relation-process structure with distinct participant sort `P`
    and articulated-occurrence sort `O`, WITHOUT any built-in re-entry `O → P`. -/
structure TwoSortedRP (P : Type u) (O : Type v) where
  fit : P → P → Prop
  art : P → P → O → Prop
  sound : ∀ a b : P, ∀ o : O, art a b o → fit a b

/-- Transport articulated occurrences along an arbitrary bijection `σ : O → O`. -/
def relabelTwoSorted {P : Type u} {O : Type v} (T : TwoSortedRP P O)
    (σInv : O → O) : TwoSortedRP P O where
  fit := T.fit
  art := fun a b o => T.art a b (σInv o)
  sound := fun a b o h => T.sound a b (σInv o) h

/-- Counterexample CE124 (`['propext']`, `0` `Classical.choice` — Two-Sorted Re-Entry Obstruction):
    1. Relabeling the occurrence sort `O` by ANY bijection `(σ, σInv)` leaves
       `fit` AND existential articulation `(∃ o, art a b o)` identically invariant,
       showing `O` carries no internal `P`-participant identity without a re-entry law;
    2. Even with a fixed carrier `P = Fin 2` and `O = Fin 3`, NO injective re-entry
       map `ι : Fin 3 → Fin 2` exists to fold all articulated occurrences into `P`. -/
theorem c2_ce124_two_sorted_reentry_obstruction :
    (∀ {P : Type} {O : Type} (T : TwoSortedRP P O) (σ σInv : O → O),
      (∀ o, σInv (σ o) = o) →
      (∀ o, σ (σInv o) = o) →
      (relabelTwoSorted T σInv).fit = T.fit ∧
      (∀ a b : P, (∃ o : O, (relabelTwoSorted T σInv).art a b o) ↔ (∃ o : O, T.art a b o))) ∧
    (¬ ∃ ι : Fin 3 → Fin 2, ∀ x y : Fin 3, ι x = ι y → x = y) := by
  refine ⟨?_, ?_⟩
  · intro P O T σ σInv hL hR
    refine ⟨rfl, fun a b => ?_⟩
    constructor
    · rintro ⟨o, ho⟩
      exact ⟨σInv o, ho⟩
    · rintro ⟨o, ho⟩
      refine ⟨σ o, ?_⟩
      change T.art a b (σInv (σ o))
      rw [hL o]
      exact ho
  · rintro ⟨ι, hinj⟩
    have h0 := (ι ⟨0, by decide⟩).isLt
    have h1 := (ι ⟨1, by decide⟩).isLt
    have h2 := (ι ⟨2, by decide⟩).isLt
    cases hn0 : (ι ⟨0, by decide⟩).val with
    | zero =>
      cases hn1 : (ι ⟨1, by decide⟩).val with
      | zero =>
        have hEq : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ :=
          hinj _ _ (Fin.ext (hn0.trans hn1.symm))
        cases hEq
      | succ k1 =>
        cases k1 with
        | zero =>
          cases hn2 : (ι ⟨2, by decide⟩).val with
          | zero =>
            have hEq : (⟨0, by decide⟩ : Fin 3) = ⟨2, by decide⟩ :=
              hinj _ _ (Fin.ext (hn0.trans hn2.symm))
            cases hEq
          | succ k2 =>
            cases k2 with
            | zero =>
              have hEq : (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ :=
                hinj _ _ (Fin.ext (hn1.trans hn2.symm))
              cases hEq
            | succ m2 =>
              rw [hn2] at h2
              exact Nat.not_le_of_gt h2 (Nat.le_add_left 2 m2)
        | succ m1 =>
          rw [hn1] at h1
          exact Nat.not_le_of_gt h1 (Nat.le_add_left 2 m1)
    | succ k0 =>
      cases k0 with
      | zero =>
        cases hn1 : (ι ⟨1, by decide⟩).val with
        | zero =>
          cases hn2 : (ι ⟨2, by decide⟩).val with
          | zero =>
            have hEq : (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ :=
              hinj _ _ (Fin.ext (hn1.trans hn2.symm))
            cases hEq
          | succ k2 =>
            cases k2 with
            | zero =>
              have hEq : (⟨0, by decide⟩ : Fin 3) = ⟨2, by decide⟩ :=
                hinj _ _ (Fin.ext (hn0.trans hn2.symm))
              cases hEq
            | succ m2 =>
              rw [hn2] at h2
              exact Nat.not_le_of_gt h2 (Nat.le_add_left 2 m2)
        | succ k1 =>
          cases k1 with
          | zero =>
            have hEq : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ :=
              hinj _ _ (Fin.ext (hn0.trans hn1.symm))
            cases hEq
          | succ m1 =>
            rw [hn1] at h1
            exact Nat.not_le_of_gt h1 (Nat.le_add_left 2 m1)
      | succ m0 =>
        rw [hn0] at h0
        exact Nat.not_le_of_gt h0 (Nat.le_add_left 2 m0)

/-! ### 2. Counterexample CE125 — Single-Sorted Congruence Obstruction -/

/-- Single-sorted `RPFrame` on `Fin 4` where `(0, 1)` articulates BOTH `2` and `3`,
    while `fit 0 2` holds and `fit 0 3` fails, making `2` and `3` apart. -/
def ambigFrame : RPFrame (Fin 4) where
  fit := fun x y => (x.val = 0 ∧ y.val = 1) ∨ (x.val = 0 ∧ y.val = 2)
  art := fun x y s => x.val = 0 ∧ y.val = 1 ∧ (s.val = 2 ∨ s.val = 3)
  sound := by
    intro a b s ⟨ha, hb, _⟩
    exact Or.inl ⟨ha, hb⟩

/-- Counterexample CE125 (`['propext']`, `0` `Classical.choice` — Single-Sorted Re-Entry Is Insufficient):
    Merely sharing one ambient sort `Fin 4` does NOT make articulated outcomes into
    determinate substantial participants: `(0, 1)` articulates both `2` and `3`
    (`RPApart ambigFrame 2 3`), breaking congruence for both. -/
theorem c2_ce125_single_sorted_congruence_obstruction :
    ambigFrame.art ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
    ambigFrame.art ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
    RPApart ambigFrame ⟨2, by decide⟩ ⟨3, by decide⟩ ∧
    ¬ IsConstitutedSubstance ambigFrame ⟨2, by decide⟩ ∧
    ¬ IsConstitutedSubstance ambigFrame ⟨3, by decide⟩ := by
  have h23 : ¬ RPIndist ambigFrame ⟨2, by decide⟩ ⟨3, by decide⟩ := by
    intro hind
    have h02 : ambigFrame.fit ⟨0, by decide⟩ ⟨2, by decide⟩ := Or.inr ⟨rfl, rfl⟩
    have h03 : ambigFrame.fit ⟨0, by decide⟩ ⟨3, by decide⟩ := (hind ⟨0, by decide⟩).2.1.mp h02
    rcases h03 with ⟨_, h3⟩ | ⟨_, h3⟩ <;> cases h3
  refine ⟨⟨rfl, rfl, Or.inl rfl⟩, ⟨rfl, rfl, Or.inr rfl⟩, ⟨⟨0, by decide⟩, ?_⟩, ?_, ?_⟩
  · intro ⟨_, hfit, _⟩
    apply h23
    intro z
    have h02 : ambigFrame.fit ⟨0, by decide⟩ ⟨2, by decide⟩ := Or.inr ⟨rfl, rfl⟩
    have h03 : ambigFrame.fit ⟨0, by decide⟩ ⟨3, by decide⟩ := hfit.mp h02
    rcases h03 with ⟨_, h3⟩ | ⟨_, h3⟩ <;> cases h3
  · rintro ⟨_, hcong, _⟩
    exact h23 (hcong ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
      ⟨rfl, rfl, Or.inl rfl⟩
      (rpIndist_refl ambigFrame ⟨0, by decide⟩)
      (rpIndist_refl ambigFrame ⟨1, by decide⟩)
      ⟨rfl, rfl, Or.inr rfl⟩)
  · rintro ⟨_, hcong, _⟩
    have h32 := hcong ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      ⟨rfl, rfl, Or.inr rfl⟩
      (rpIndist_refl ambigFrame ⟨0, by decide⟩)
      (rpIndist_refl ambigFrame ⟨1, by decide⟩)
      ⟨rfl, rfl, Or.inl rfl⟩
    exact h23 (rpIndist_symm ambigFrame h32)

/-! ### 3. Counterexample CE126 — Universal Lawvere/Cantor Diagonal Obstruction -/

/-- Counterexample CE126 (`0` axioms — Universal Non-Totality of Substance):
    1. Across EVERY carrier `X : Type u` and EVERY binary relation `R : X → X → Prop`,
       there is NO map `re : (X → Prop) → X` representing all relational profiles `D`
       by elements `re D` (`R (re D) x ↔ D x`);
    2. Consequently, inside EVERY `RPFrame X`, there always exists a consequential
       differentiation predicate `D : X → Prop` (explicitly `fun x => ¬ F.fit x x`)
       that is NOT realized as the relational profile `F.fit s` of ANY substantial
       participant `s : X`. -/
theorem c2_ce126_diagonal_non_totality_of_substance :
    (∀ {X : Type u} (R : X → X → Prop),
      ¬ ∃ re : (X → Prop) → X, ∀ (D : X → Prop) (x : X), R (re D) x ↔ D x) ∧
    (∀ {X : Type u} (F : RPFrame X),
      ∃ D : X → Prop, ∀ s : X, ¬ (∀ x : X, F.fit s x ↔ D x)) := by
  refine ⟨?_, ?_⟩
  · intro X R ⟨re, hre⟩
    let D : X → Prop := fun x => ¬ R x x
    have h := hre D (re D)
    exact (fun hr => (h.mp hr) hr) (h.mpr (fun hr => (h.mp hr) hr))
  · intro X F
    refine ⟨fun x => ¬ F.fit x x, ?_⟩
    intro s hs
    have h := hs s
    exact (fun hf => (h.mp hf) hf) (h.mpr (fun hf => (h.mp hf) hf))

/-! ### 4. Counterexample CE127 — Substance-First Extensional Underdetermination -/

/-- Static substance/object-first compatibility and interaction table over a carrier `X`. -/
structure SubstFirstFrame (X : Type u) where
  compat : X → X → Prop
  interact : X → X → X → Prop
  compat_guard : ∀ a b s : X, interact a b s → compat a b

/-- Lossless translation from relation-process `RPFrame X` to object-first `SubstFirstFrame X`. -/
def toSubstFirst {X : Type u} (F : RPFrame X) : SubstFirstFrame X where
  compat := F.fit
  interact := F.art
  compat_guard := F.sound

/-- Lossless translation from object-first `SubstFirstFrame X` back to `RPFrame X`. -/
def fromSubstFirst {X : Type u} (S : SubstFirstFrame X) : RPFrame X where
  fit := S.compat
  art := S.interact
  sound := S.compat_guard

/-- Counterexample CE127 (`0` axioms — Foundation Zero Extensional Underdetermination):
    `RPFrame X` and `SubstFirstFrame X` admit an exact definitional (`rfl`)
    round-trip bijection preserving `IsConstitutedSubstance` identically.
    Therefore, a single-sorted extensional relational table on `X` preserves
    constitutional criteria invariance (`CE12`/`CE51`/`CE106`), while underdetermining
    any extra-formal claim of ontological priority over a substance-first coding. -/
theorem c2_ce127_substance_first_extensional_underdetermination :
    (∀ {X : Type u} (F : RPFrame X), fromSubstFirst (toSubstFirst F) = F) ∧
    (∀ {X : Type u} (S : SubstFirstFrame X), toSubstFirst (fromSubstFirst S) = S) ∧
    (∀ {X : Type u} (F : RPFrame X) (s : X),
      IsConstitutedSubstance (fromSubstFirst (toSubstFirst F)) s ↔
      IsConstitutedSubstance F s) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

end GRF.SubstanceObstructions
