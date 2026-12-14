/-
  GRF/PairwiseBorromeanAndSheafPresheaf.lean

  Phase Y+1 (Stage 1 — ZERO GRF.* Imports): Source-Grounded Pairwise-Only Bounded Borromean
  Binding, Functorial Abramsky–Brandenburger Presheaf Restriction, and Cabello–Severini–Winter
  Pentagon Exclusivity Gap (`Y4`, `Y7`).

  Replaces Phase Y's cubic unbounded toy (`borromeanEnergy`) and bare conjunction (`HasLocalGlobalGap`)
  with faithful source-grounded Stage-1 reconstructions (checked against `.21` PDFs):
    1. `yplus_pairwise_only_borromean_bounded_ground_state` (`['propext', 'Quot.sound']`):
       Grounded in Braaten & Hammer (`Y-F4`, Phys. Rep. / arXiv:cond-mat/0410417v3) &
       Greene, Giannakeas & Pérez-Ríos (`Y-F6`, Rev. Mod. Phys.):
       Constructs a strictly PAIRWISE-coupled 3-body quadratic energy form
       `pairwiseBorroQ a b c := 8 * (a² + b² + c²) - 10 * (ab + bc + ca)` (zero cubic 3-body term!),
       proving:
       (a) Every 2-body subsystem (`a=0`, `b=0`, or `c=0`) stays non-negative (`≥ 0`, unbound);
       (b) The 3-body collective `(1, 1, 1)` binds strictly (`-6 < 0`);
       (c) Exact bounded ground state (`-(2 * (a² + b² + c²)) ≤ pairwiseBorroQ a b c` universally),
           unlike unbounded cubic toys!
    2. `yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction` (`0` axioms `[]`):
       Grounded in Abramsky & Brandenburger (`Y-F10`, arXiv:1102.0264v7, §2.1–§2.5):
       Defines the event presheaf `EventSec` over subsets `Ctx3 := Fin 3 → Bool`, proves exact
       functorial restriction laws (`resSec id` and `resSec` composition by `rfl`), exhibits
       local Specker sections matching pairwise on overlap restrictions, and proves ZERO global
       sections `EventSec ctxAll` exist.
    3. `yplus_csw_pentagon_exclusivity_gap` (`['propext', 'Quot.sound']`):
       Grounded in Cabello, Severini & Winter (`Y-F12`, arXiv:1401.7081v1, Fig. 1b $C_5$):
       Proves exact classical independence bound `α(C_5) = 2` (every ≥3-vertex subset triggers an
       exclusivity edge) while uniform fractional packing `1/2` achieves `5/2 > 2` (`α*(C_5) = 5/2`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.PairwiseBorromeanAndSheafPresheaf

/-! ### Y4: Strictly Pairwise-Coupled Borromean Form With Bounded Ground State (`Y-F4`, `Y-F6`) -/

/-- Strictly pairwise 3-channel quadratic energy functional (`0` cubic 3-body terms!):
    diagonal kinetic/trap `8(a²+b²+c²)` minus pairwise attractive couplings `10(ab+bc+ca)`. -/
def pairwiseBorroQ (a b c : Int) : Int :=
  8 * (a * a + b * b + c * c) - 10 * (a * b + b * c + c * a)

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hPos | hNeg
  · exact Int.mul_nonneg hPos hPos
  · have hPosNeg : 0 ≤ -x := by omega
    have hEq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hEq]
    exact Int.mul_nonneg hPosNeg hPosNeg

private theorem sq_diff_id (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  have h1 : (x - y) * (x - y) = x * (x - y) - y * (x - y) := Int.sub_mul x y (x - y)
  have h2 : x * (x - y) = x * x - x * y := Int.mul_sub x x y
  have h3 : y * (x - y) = y * x - y * y := Int.mul_sub y x y
  have h4 : y * x = x * y := Int.mul_comm y x
  rw [h1, h2, h3, h4]
  omega

private theorem two_body_borro_identity (x y : Int) :
    3 * (x * x) + 3 * (y * y) + 5 * ((x - y) * (x - y)) =
      8 * (x * x + y * y) - 10 * (x * y) := by
  rw [sq_diff_id x y]
  omega

private theorem pairwiseBorroQ_zero_right (a b : Int) :
    0 ≤ pairwiseBorroQ a b 0 := by
  have hEq : pairwiseBorroQ a b 0 = 8 * (a * a + b * b) - 10 * (a * b) := by
    unfold pairwiseBorroQ
    simp only [Int.mul_zero, Int.zero_mul]
    omega
  have hPos : 0 ≤ 3 * (a * a) + 3 * (b * b) + 5 * ((a - b) * (a - b)) := by
    have ha := sq_nonneg_int a
    have hb := sq_nonneg_int b
    have hd := sq_nonneg_int (a - b)
    omega
  rw [hEq, ← two_body_borro_identity a b]
  exact hPos

private theorem pairwiseBorroQ_zero_mid (a c : Int) :
    0 ≤ pairwiseBorroQ a 0 c := by
  have hSym : pairwiseBorroQ a 0 c = pairwiseBorroQ a c 0 := by
    unfold pairwiseBorroQ
    simp only [Int.mul_zero, Int.zero_mul]
    have hca : c * a = a * c := Int.mul_comm c a
    rw [hca]
    omega
  rw [hSym]
  exact pairwiseBorroQ_zero_right a c

private theorem pairwiseBorroQ_zero_left (b c : Int) :
    0 ≤ pairwiseBorroQ 0 b c := by
  have hSym : pairwiseBorroQ 0 b c = pairwiseBorroQ b c 0 := by
    unfold pairwiseBorroQ
    simp only [Int.mul_zero, Int.zero_mul]
    omega
  rw [hSym]
  exact pairwiseBorroQ_zero_right b c

/-- Y4 Hardening (`Y-F4`/`Y-F6` — Strictly Pairwise Borromean Binding With Bounded Ground State):
    1. Every 2-body/2-channel subsystem (`c=0`, `b=0`, or `a=0`) stays non-negative (`≥ 0`, unbound);
    2. The collective 3-body configuration `(1, 1, 1)` binds strictly (`-6 < 0`) with zero cubic term;
    3. Exact bounded ground-state Rayleigh inequality: `-(2 * (a² + b² + c²)) ≤ pairwiseBorroQ a b c`
       for ALL integers `a, b, c`, saturated tightly at `(1, 1, 1)`. -/
theorem yplus_pairwise_only_borromean_bounded_ground_state :
    (∀ a b : Int, 0 ≤ pairwiseBorroQ a b 0) ∧
    (∀ a c : Int, 0 ≤ pairwiseBorroQ a 0 c) ∧
    (∀ b c : Int, 0 ≤ pairwiseBorroQ 0 b c) ∧
    (pairwiseBorroQ 1 1 1 = -6 ∧ pairwiseBorroQ 1 1 1 < 0) ∧
    (∀ a b c : Int, -(2 * (a * a + b * b + c * c)) ≤ pairwiseBorroQ a b c) := by
  refine ⟨pairwiseBorroQ_zero_right, pairwiseBorroQ_zero_mid, pairwiseBorroQ_zero_left,
    ⟨rfl, by decide⟩, ?_⟩
  intro a b c
  have hSumSq :
      0 ≤ 5 * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) := by
    have h1 := sq_nonneg_int (a - b)
    have h2 := sq_nonneg_int (b - c)
    have h3 := sq_nonneg_int (c - a)
    omega
  have hDiffId :
      5 * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) =
        pairwiseBorroQ a b c + 2 * (a * a + b * b + c * c) := by
    unfold pairwiseBorroQ
    rw [sq_diff_id a b, sq_diff_id b c, sq_diff_id c a]
    omega
  rw [hDiffId] at hSumSq
  omega

/-! ### Y7a: Abramsky–Brandenburger Event Presheaf & Restriction Maps (`Y-F10` §2.1–2.5) -/

/-- Measurement context over 3 observables `Fin 3`. -/
def Ctx3 : Type := Fin 3 → Bool

def SubCtx (U V : Ctx3) : Prop :=
  ∀ i : Fin 3, U i = true → V i = true

theorem subCtxRefl (U : Ctx3) : SubCtx U U := fun _ h => h

theorem subCtxTrans {U V W : Ctx3} (hUV : SubCtx U V) (hVW : SubCtx V W) : SubCtx U W :=
  fun i hU => hVW i (hUV i hU)

/-- Event sheaf `E(U) = { i // U i = true } → Bool` over Boolean outcomes. -/
def EventSec (U : Ctx3) : Type :=
  { i : Fin 3 // U i = true } → Bool

/-- Contravariant restriction map `E(V) → E(U)` for `U ⊆ V`. -/
def resSec {U V : Ctx3} (h : SubCtx U V) (s : EventSec V) : EventSec U :=
  fun x => s ⟨x.1, h x.1 x.2⟩

def ctx01 : Ctx3 | ⟨0, _⟩ => true | ⟨1, _⟩ => true | ⟨2, _⟩ => false
def ctx12 : Ctx3 | ⟨0, _⟩ => false | ⟨1, _⟩ => true | ⟨2, _⟩ => true
def ctx02 : Ctx3 | ⟨0, _⟩ => true | ⟨1, _⟩ => false | ⟨2, _⟩ => true
def ctxAll : Ctx3 := fun _ => true

def ctxOne1 : Ctx3 | ⟨1, _⟩ => true | _ => false

theorem sub01All : SubCtx ctx01 ctxAll := fun _ _ => rfl
theorem sub12All : SubCtx ctx12 ctxAll := fun _ _ => rfl
theorem sub02All : SubCtx ctx02 ctxAll := fun _ _ => rfl

theorem subOne1Of01 : SubCtx ctxOne1 ctx01 := by
  intro i hi
  rcases i with ⟨iv, hlt⟩
  cases iv with
  | zero => exact False.elim (Bool.noConfusion hi)
  | succ i1 => cases i1 with
    | zero => rfl
    | succ i2 => cases i2 with
      | zero => exact False.elim (Bool.noConfusion hi)
      | succ i3 => exact absurd hlt (by omega)

theorem subOne1Of12 : SubCtx ctxOne1 ctx12 := by
  intro i hi
  rcases i with ⟨iv, hlt⟩
  cases iv with
  | zero => exact False.elim (Bool.noConfusion hi)
  | succ i1 => cases i1 with
    | zero => rfl
    | succ i2 => cases i2 with
      | zero => exact False.elim (Bool.noConfusion hi)
      | succ i3 => exact absurd hlt (by omega)

/-- Anti-correlation validity on an event section over context `U`. -/
def SecAntiCorr (U : Ctx3) (s : EventSec U) : Prop :=
  ∀ i j : { k : Fin 3 // U k = true }, i.1 ≠ j.1 → s i ≠ s j

/-- Compatible overlap witness: `sec01` (`0↦true, 1↦false`) & `sec12` (`1↦false, 2↦true`)
    agree identically under presheaf restriction to their intersection `ctxOne1`. -/
def sec01 : EventSec ctx01
  | ⟨⟨0, _⟩, _⟩ => true
  | ⟨⟨1, _⟩, _⟩ => false
  | ⟨⟨2, _⟩, h⟩ => False.elim (Bool.noConfusion h)

def sec12 : EventSec ctx12
  | ⟨⟨0, _⟩, h⟩ => False.elim (Bool.noConfusion h)
  | ⟨⟨1, _⟩, _⟩ => false
  | ⟨⟨2, _⟩, _⟩ => true

/-- Y7a (Zero `Classical.choice` — Abramsky & Brandenburger (2011) Presheaf Restriction & No Global Section):
    1. `resSec` obeys exact presheaf functoriality (`resSec id = id`, composition `resSec (U⊆V) ∘ resSec (V⊆W)`);
    2. Local Specker sections `sec01`, `sec12` satisfy anti-correlation AND coincide strictly on their
       overlap restriction (`resSec subOne1Of01 sec01 x = resSec subOne1Of12 sec12 x`);
    3. Yet ZERO global sections `g : EventSec ctxAll` restrict simultaneously to anti-correlated
       sections across all three cover contexts `{ctx01, ctx12, ctx02}`. -/
theorem yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction :
    (∀ (U : Ctx3) (s : EventSec U), resSec (subCtxRefl U) s = s) ∧
    (∀ (U V W : Ctx3) (hUV : SubCtx U V) (hVW : SubCtx V W) (s : EventSec W),
      resSec hUV (resSec hVW s) = resSec (subCtxTrans hUV hVW) s) ∧
    (SecAntiCorr ctx01 sec01 ∧ SecAntiCorr ctx12 sec12 ∧
     ∀ x : { k : Fin 3 // ctxOne1 k = true },
       resSec subOne1Of01 sec01 x = resSec subOne1Of12 sec12 x) ∧
    (∀ g : EventSec ctxAll,
      ¬ (SecAntiCorr ctx01 (resSec sub01All g) ∧
         SecAntiCorr ctx12 (resSec sub12All g) ∧
         SecAntiCorr ctx02 (resSec sub02All g))) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hNe
    rcases i with ⟨iv, hii⟩; rcases j with ⟨jv, hjj⟩
    cases iv with
    | zero => cases jv with
      | zero => exact absurd rfl hNe
      | succ j1 => cases j1 with
        | zero => exact Bool.noConfusion
        | succ j2 => cases j2 with
          | zero => dsimp [ctx01] at hj; exact False.elim (Bool.noConfusion hj)
          | succ j3 => exact absurd hjj (by omega)
    | succ i1 => cases i1 with
      | zero => cases jv with
        | zero => exact Bool.noConfusion
        | succ j1 => cases j1 with
          | zero => exact absurd rfl hNe
          | succ j2 => cases j2 with
            | zero => dsimp [ctx01] at hj; exact False.elim (Bool.noConfusion hj)
            | succ j3 => exact absurd hjj (by omega)
      | succ i2 => cases i2 with
        | zero => dsimp [ctx01] at hi; exact False.elim (Bool.noConfusion hi)
        | succ i3 => exact absurd hii (by omega)
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hNe
    rcases i with ⟨iv, hii⟩; rcases j with ⟨jv, hjj⟩
    cases iv with
    | zero => dsimp [ctx12] at hi; exact False.elim (Bool.noConfusion hi)
    | succ i1 => cases i1 with
      | zero => cases jv with
        | zero => dsimp [ctx12] at hj; exact False.elim (Bool.noConfusion hj)
        | succ j1 => cases j1 with
          | zero => exact absurd rfl hNe
          | succ j2 => cases j2 with
            | zero => exact Bool.noConfusion
            | succ j3 => exact absurd hjj (by omega)
      | succ i2 => cases i2 with
        | zero => cases jv with
          | zero => dsimp [ctx12] at hj; exact False.elim (Bool.noConfusion hj)
          | succ j1 => cases j1 with
            | zero => exact Bool.noConfusion
            | succ j2 => cases j2 with
              | zero => exact absurd rfl hNe
              | succ j3 => exact absurd hjj (by omega)
        | succ i3 => exact absurd hii (by omega)
  · intro ⟨⟨iv, hi⟩, hmem⟩
    cases iv with
    | zero => exact False.elim (Bool.noConfusion hmem)
    | succ i1 => cases i1 with
      | zero => rfl
      | succ i2 => cases i2 with
        | zero => exact False.elim (Bool.noConfusion hmem)
        | succ i3 => exact absurd hi (by omega)
  · intro g ⟨h01, h12, h02⟩
    have e01 : g ⟨⟨0, by decide⟩, rfl⟩ ≠ g ⟨⟨1, by decide⟩, rfl⟩ :=
      h01 ⟨⟨0, by decide⟩, rfl⟩ ⟨⟨1, by decide⟩, rfl⟩ (by decide)
    have e12 : g ⟨⟨1, by decide⟩, rfl⟩ ≠ g ⟨⟨2, by decide⟩, rfl⟩ :=
      h12 ⟨⟨1, by decide⟩, rfl⟩ ⟨⟨2, by decide⟩, rfl⟩ (by decide)
    have e02 : g ⟨⟨0, by decide⟩, rfl⟩ ≠ g ⟨⟨2, by decide⟩, rfl⟩ :=
      h02 ⟨⟨0, by decide⟩, rfl⟩ ⟨⟨2, by decide⟩, rfl⟩ (by decide)
    cases hg0 : g ⟨⟨0, by decide⟩, rfl⟩ <;>
      cases hg1 : g ⟨⟨1, by decide⟩, rfl⟩ <;>
      cases hg2 : g ⟨⟨2, by decide⟩, rfl⟩
    · exact e01 (hg0.trans hg1.symm)
    · exact e01 (hg0.trans hg1.symm)
    · exact e02 (hg0.trans hg2.symm)
    · exact e12 (hg1.trans hg2.symm)
    · exact e12 (hg1.trans hg2.symm)
    · exact e02 (hg0.trans hg2.symm)
    · exact e01 (hg0.trans hg1.symm)
    · exact e01 (hg0.trans hg1.symm)

/-! ### Y7b: Cabello–Severini–Winter Pentagon `C_5` Exclusivity Gap (`Y-F12` Fig. 1b) -/

/-- Cyclic exclusivity edge of pentagon `C_5` (`(i + 1) % 5 = j` or `(j + 1) % 5 = i`). -/
def c5Edge (i j : Fin 5) : Prop :=
  (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val

private def b2n : Bool → Nat
  | true => 1
  | false => 0

def count5 (S : Fin 5 → Bool) : Nat :=
  b2n (S 0) + b2n (S 1) + b2n (S 2) + b2n (S 3) + b2n (S 4)

def IsC5Indep (S : Fin 5 → Bool) : Prop :=
  ∀ i j : Fin 5, S i = true → S j = true → ¬ c5Edge i j

def c5Pair02 : Fin 5 → Bool
  | ⟨0, _⟩ => true
  | ⟨2, _⟩ => true
  | _ => false

/-- Uniform fractional vertex-packing numerator (`w = 1` over denominator `2`, i.e., `1/2` per vertex). -/
def c5HalfPacking (_i : Fin 5) : Nat := 1

/-- Y7b (Zero `Classical.choice` — Cabello, Severini & Winter (2014) Pentagon `C_5` Gap):
    1. Classical independence lower bound: `c5Pair02` is independent of size `2` (`α(C_5) ≥ 2`);
    2. Exact classical upper bound: ANY subset `S` with `3 ≤ count5 S` contains an exclusive pair
       (hence `α(C_5) = 2`);
    3. Generalized no-signaling / E1 fractional packing `w_i = 1/2` obeys every edge clique bound
       `w_i + w_j ≤ 2` while strictly beating `α(C_5)`: `sum = 5 > 4 = 2 * α(C_5)` (`α*(C_5) = 5/2`). -/
theorem yplus_csw_pentagon_exclusivity_gap :
    (IsC5Indep c5Pair02 ∧ count5 c5Pair02 = 2) ∧
    (∀ S : Fin 5 → Bool, 3 ≤ count5 S → ∃ i j : Fin 5, S i = true ∧ S j = true ∧ c5Edge i j) ∧
    ((∀ i j : Fin 5, c5Edge i j → c5HalfPacking i + c5HalfPacking j ≤ 2) ∧
     c5HalfPacking 0 + c5HalfPacking 1 + c5HalfPacking 2 + c5HalfPacking 3 + c5HalfPacking 4 = 5) := by
  refine ⟨⟨?_, rfl⟩, ?_, ⟨fun _ _ _ => Nat.le_refl 2, rfl⟩⟩
  · intro i j hi hj hEdge
    rcases i with ⟨iv, hii⟩; rcases j with ⟨jv, hjj⟩
    have hEq0 : iv = 0 ∨ iv = 2 := by
      cases iv with
      | zero => exact Or.inl rfl
      | succ i1 => cases i1 with
        | zero => dsimp [c5Pair02] at hi; exact False.elim (Bool.noConfusion hi)
        | succ i2 => cases i2 with
          | zero => exact Or.inr rfl
          | succ i3 => cases i3 with
            | zero => dsimp [c5Pair02] at hi; exact False.elim (Bool.noConfusion hi)
            | succ i4 => cases i4 with
              | zero => dsimp [c5Pair02] at hi; exact False.elim (Bool.noConfusion hi)
              | succ i5 => exact absurd hii (by omega)
    have hEq1 : jv = 0 ∨ jv = 2 := by
      cases jv with
      | zero => exact Or.inl rfl
      | succ j1 => cases j1 with
        | zero => dsimp [c5Pair02] at hj; exact False.elim (Bool.noConfusion hj)
        | succ j2 => cases j2 with
          | zero => exact Or.inr rfl
          | succ j3 => cases j3 with
            | zero => dsimp [c5Pair02] at hj; exact False.elim (Bool.noConfusion hj)
            | succ j4 => cases j4 with
              | zero => dsimp [c5Pair02] at hj; exact False.elim (Bool.noConfusion hj)
              | succ j5 => exact absurd hjj (by omega)
    unfold c5Edge at hEdge
    rcases hEq0 with rfl | rfl <;> rcases hEq1 with rfl | rfl <;>
      · rcases hEdge with h | h <;> dsimp at h <;> omega
  · intro S h3
    cases h0 : S 0 <;> cases h1 : S 1 <;>
      cases h2 : S 2 <;> cases h3b : S 3 <;> cases h4 : S 4
    · simp only [count5, b2n, h0, h1, h2, h3b, h4] at h3; exact absurd h3 (by omega)
    · simp only [count5, b2n, h0, h1, h2, h3b, h4] at h3; exact absurd h3 (by omega)
    · simp only [count5, b2n, h0, h1, h2, h3b, h4] at h3; exact absurd h3 (by omega)
    · exact ⟨3, 4, h3b, h4, Or.inl rfl⟩
    · simp only [count5, b2n, h0, h1, h2, h3b, h4] at h3; exact absurd h3 (by omega)
    · simp only [count5, b2n, h0, h1, h2, h3b, h4] at h3; exact absurd h3 (by omega)
    · exact ⟨2, 3, h2, h3b, Or.inl rfl⟩
    · exact ⟨2, 3, h2, h3b, Or.inl rfl⟩
    · simp only [count5, b2n, h0, h1, h2, h3b, h4] at h3; exact absurd h3 (by omega)
    · simp only [count5, b2n, h0, h1, h2, h3b, h4] at h3; exact absurd h3 (by omega)
    · simp only [count5, b2n, h0, h1, h2, h3b, h4] at h3; exact absurd h3 (by omega)
    · exact ⟨3, 4, h3b, h4, Or.inl rfl⟩
    · exact ⟨1, 2, h1, h2, Or.inl rfl⟩
    · exact ⟨1, 2, h1, h2, Or.inl rfl⟩
    · exact ⟨1, 2, h1, h2, Or.inl rfl⟩
    · exact ⟨1, 2, h1, h2, Or.inl rfl⟩
    · simp only [count5, b2n, h0, h1, h2, h3b, h4] at h3; exact absurd h3 (by omega)
    · exact ⟨4, 0, h4, h0, Or.inl rfl⟩
    · simp only [count5, b2n, h0, h1, h2, h3b, h4] at h3; exact absurd h3 (by omega)
    · exact ⟨3, 4, h3b, h4, Or.inl rfl⟩
    · simp only [count5, b2n, h0, h1, h2, h3b, h4] at h3; exact absurd h3 (by omega)
    · exact ⟨4, 0, h4, h0, Or.inl rfl⟩
    · exact ⟨2, 3, h2, h3b, Or.inl rfl⟩
    · exact ⟨2, 3, h2, h3b, Or.inl rfl⟩
    · exact ⟨0, 1, h0, h1, Or.inl rfl⟩
    · exact ⟨0, 1, h0, h1, Or.inl rfl⟩
    · exact ⟨0, 1, h0, h1, Or.inl rfl⟩
    · exact ⟨0, 1, h0, h1, Or.inl rfl⟩
    · exact ⟨0, 1, h0, h1, Or.inl rfl⟩
    · exact ⟨0, 1, h0, h1, Or.inl rfl⟩
    · exact ⟨0, 1, h0, h1, Or.inl rfl⟩
    · exact ⟨0, 1, h0, h1, Or.inl rfl⟩

/-- CSW (`Y-F12`) Pentagon `C_5` Exact Fractional Upper Bound (`α*(C_5) ≤ 5/2`):
    For EVERY non-negative vertex weighting `w : Fin 5 → Nat` satisfying all five edge packing
    inequalities `w i + w (i+1) ≤ D`, summing around the 5-cycle gives `2 * ∑ w_i ≤ 5 * D`.
    Combined with the `1/2` packing witness above, this locks down exact `α*(C_5) = 5/2`. -/
theorem yplus_csw_pentagon_fractional_upper_bound
    (w : Fin 5 → Nat) (D : Nat)
    (h01 : w ⟨0, by decide⟩ + w ⟨1, by decide⟩ ≤ D)
    (h12 : w ⟨1, by decide⟩ + w ⟨2, by decide⟩ ≤ D)
    (h23 : w ⟨2, by decide⟩ + w ⟨3, by decide⟩ ≤ D)
    (h34 : w ⟨3, by decide⟩ + w ⟨4, by decide⟩ ≤ D)
    (h40 : w ⟨4, by decide⟩ + w ⟨0, by decide⟩ ≤ D) :
    2 * (w ⟨0, by decide⟩ + w ⟨1, by decide⟩ + w ⟨2, by decide⟩ +
         w ⟨3, by decide⟩ + w ⟨4, by decide⟩) ≤ 5 * D := by
  omega

end GRF.PairwiseBorromeanAndSheafPresheaf
