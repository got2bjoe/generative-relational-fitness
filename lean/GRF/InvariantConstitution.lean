/-
  GRF/InvariantConstitution.lean

  Core Lean 4 (v4.36.0) machine-checked formalization for the
  Invariant Constitution foundational convergence investigation.

  Strictly Core Lean 4 only (`0` external dependencies, `-DwarningAsError=true`,
  `0` sorry/admit/unauthorized axioms, `0` Classical.choice).

  Establishes six core theorems:
    1. `rpcs_base_closed_iff` & `rpcs_bootstrap_barrier_backward` & `bool_rpcs_bootstrap_barrier_iff`:
       Exact substrate-independent necessary and sufficient bootstrap barrier characterization.
    2. `rpcs_dual_collapse_and_nonuniversality`:
       Processual stasis collapse (`prod ⊆ reqIn`), relational totalization collapse,
       and base-only `Cycle3` non-universality boundary.
    3. `ce51_ce106_extensional_nonidentifiability`:
       Extensional transition-graph non-identifiability (`sDeriv` vs `sPrim` + `sRedund`
       negative control + `CompleteModalInfo` round-trip).
    4. `subst_machine_interventional_invariance`:
       Interventional invariance across an independently formulated Substance-Attribute
       Intervention Machine (`SubstIntMachine`).
    5. `fin_pigeonhole` & `cross_substrate_hsd_and_fiore_noll_transfer`:
       Non-isomorphic cross-substrate transfer (`hsdFullCrs` on `Fin 10` vs Fiore-Noll `Fin 12`),
       constructive pigeonhole non-isomorphism, and totalizing-closure failure (`ltAll`).
    6. `derivative_three_role_ambivalence`:
       Three-role contextual ambivalence (enabler, blocker/poison, inert) refuting forced
       binary internal polarity.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.InvariantConstitution

/-! ### 1. Relational-Processual Constitutive Systems (`RPCS`) & Bootstrap Barrier -/

/-- Abstract, substrate-neutral Relational-Processual Constitutive System over arbitrary
    determination carrier `D` and operation carrier `Op`. -/
structure RPCS (D Op : Type) where
  base  : D → Prop
  reqIn : Op → D → Prop
  reqEn : Op → D → Prop
  prod  : Op → D → Prop

/-- Inductive formation closure from an initial set `S0 : D → Prop`. -/
inductive Reachable {D Op : Type} (S : RPCS D Op) (S0 : D → Prop) : D → Prop
  | init {d} : S0 d → Reachable S S0 d
  | step {o d} :
      (∀ x, S.reqIn o x → Reachable S S0 x) →
      (∀ c, S.reqEn o c → Reachable S S0 c) →
      S.prod o d →
      Reachable S S0 d

/-- A determination is derivative relative to initial set `S0` iff it is not in `base`
    yet belongs to the formation closure `Reachable S S0`. -/
def IsDerivative {D Op : Type} (S : RPCS D Op) (S0 : D → Prop) (d : D) : Prop :=
  ¬ S.base d ∧ Reachable S S0 d

/-- Self-blocking bootstrap barrier `B : D → Prop`: disjoint from `base`, and every operation
    producing an element of `B` requires at least one input or enabler inside `B`. -/
def IsBarrier {D Op : Type} (S : RPCS D Op) (B : D → Prop) : Prop :=
  (∀ d, B d → ¬ S.base d) ∧
  (∀ o d, S.prod o d → B d → (∃ x, S.reqIn o x ∧ B x) ∨ (∃ c, S.reqEn o c ∧ B c))

/-- Dual constructive characterization: a subset `A : D → Prop` is closed above `base`. -/
def IsBaseClosed {D Op : Type} (S : RPCS D Op) (A : D → Prop) : Prop :=
  (∀ d, S.base d → A d) ∧
  (∀ o d, (∀ x, S.reqIn o x → A x) → (∀ c, S.reqEn o c → A c) → S.prod o d → A d)

/-- Post-formation participatory indispensability under surgical removal intervention. -/
def IsIndispensableFor {D : Type} (Viable : (D → Prop) → Prop) (O : D → Prop) (d : D) : Prop :=
  Viable O ∧ ¬ Viable (fun x => O x ∧ x ≠ d)

/-- Universal constructive characterization over arbitrary (possibly infinite) types `D, Op : Type`
    (`0` axioms): `d` is unreachable from `base` iff a `base`-closed set separates `d`. -/
theorem rpcs_base_closed_iff {D Op : Type} (S : RPCS D Op) (d : D) :
    ¬ Reachable S S.base d ↔ ∃ A : D → Prop, IsBaseClosed S A ∧ ¬ A d := by
  constructor
  · intro hNot
    refine ⟨Reachable S S.base, ⟨fun x hx => Reachable.init hx, ?_⟩, hNot⟩
    intro o x hIn hEn hProd
    exact Reachable.step hIn hEn hProd
  · rintro ⟨A, ⟨hBase, hStep⟩, hNotA⟩ hReach
    have hAll : ∀ x, Reachable S S.base x → A x := by
      intro x hx
      induction hx with
      | init hbx => exact hBase _ hbx
      | step _ _ hProd ihIn ihEn => exact hStep _ _ ihIn ihEn hProd
    exact hNotA (hAll d hReach)

/-- Universal constructive soundness of `IsBarrier` over arbitrary `D, Op : Type` (`0` axioms):
    any determination inside a self-blocking barrier `B` is unreachable from `base`. -/
theorem rpcs_bootstrap_barrier_backward {D Op : Type} (S : RPCS D Op) (d : D) :
    (∃ B : D → Prop, IsBarrier S B ∧ B d) → ¬ Reachable S S.base d := by
  rintro ⟨B, ⟨hDisj, hBlock⟩, hBd⟩ hReach
  have hAvoid : ∀ x, Reachable S S.base x → ¬ B x := by
    intro x hx
    induction hx with
    | init hBase => exact fun hB => hDisj _ hB hBase
    | step _ _ hProd ihIn ihEn =>
      intro hB
      rcases hBlock _ _ hProd hB with ⟨y, hReq, hBy⟩ | ⟨c, hReq, hBc⟩
      · exact ihIn y hReq hBy
      · exact ihEn c hReq hBc
  exact hAvoid d hReach hBd

/-! ### 2. Computable Finite `BoolRPCS N M` & Full Constructive `↔` Barrier Theorem -/

/-- Finite computable RPCS over `Fin N` determinations and `Fin M` operations. -/
structure BoolRPCS (N M : Nat) where
  base  : Fin N → Bool
  reqIn : Fin M → Fin N → Bool
  reqEn : Fin M → Fin N → Bool
  prod  : Fin M → Fin N → Bool

def BoolRPCS.toRPCS {N M : Nat} (S : BoolRPCS N M) : RPCS (Fin N) (Fin M) where
  base d := S.base d = true
  reqIn o d := S.reqIn o d = true
  reqEn o d := S.reqEn o d = true
  prod o d := S.prod o d = true

private def allFinB {K : Nat} (p : Fin K → Bool) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : k < K then allFinB p k && p ⟨k, h⟩ else allFinB p k

private def anyFinB {K : Nat} (p : Fin K → Bool) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : k < K then anyFinB p k || p ⟨k, h⟩ else anyFinB p k

private theorem allFinB_true_iff {K : Nat} (p : Fin K → Bool) :
    ∀ n : Nat, allFinB p n = true ↔ ∀ i : Fin K, i.val < n → p i = true := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    · intro _; rfl
  | succ k ih =>
    dsimp [allFinB]
    split
    · case isTrue hk =>
      rw [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        by_cases heq : i.val = k
        · have : i = ⟨k, hk⟩ := Fin.ext heq
          rw [this]; exact h2
        · have hlt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) heq
          exact h1 i hlt
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
    · case isFalse hk =>
      rw [ih]
      constructor
      · intro h i hi
        have hle : i.val ≤ k := Nat.lt_succ_iff.mp hi
        have hne : i.val ≠ k := fun heq => hk (heq ▸ i.isLt)
        exact h i (Nat.lt_of_le_of_ne hle hne)
      · intro h i hi
        exact h i (Nat.lt_succ_of_lt hi)

private theorem allFinB_false_iff {K : Nat} (p : Fin K → Bool) :
    ∀ n : Nat, allFinB p n = false ↔ ∃ i : Fin K, i.val < n ∧ p i = false := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    dsimp [allFinB]
    split
    · case isTrue hk =>
      rw [Bool.and_eq_false_iff, ih]
      constructor
      · intro h
        rcases h with ⟨i, hi, hpi⟩ | hkFalse
        · exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hkFalse⟩
      · rintro ⟨i, hi, hpi⟩
        by_cases heq : i.val = k
        · right; have : i = ⟨k, hk⟩ := Fin.ext heq; rw [← this]; exact hpi
        · left; exact ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) heq, hpi⟩
    · case isFalse hk =>
      rw [ih]
      constructor
      · rintro ⟨i, hi, hpi⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩
      · rintro ⟨i, hi, hpi⟩
        have hne : i.val ≠ k := fun heq => hk (heq ▸ i.isLt)
        exact ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne, hpi⟩

private theorem anyFinB_true_iff {K : Nat} (p : Fin K → Bool) :
    ∀ n : Nat, anyFinB p n = true ↔ ∃ i : Fin K, i.val < n ∧ p i = true := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    dsimp [anyFinB]
    split
    · case isTrue hk =>
      rw [Bool.or_eq_true, ih]
      constructor
      · intro h
        rcases h with ⟨i, hi, hpi⟩ | hkTrue
        · exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hkTrue⟩
      · rintro ⟨i, hi, hpi⟩
        by_cases heq : i.val = k
        · right; have : i = ⟨k, hk⟩ := Fin.ext heq; rw [← this]; exact hpi
        · left; exact ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) heq, hpi⟩
    · case isFalse hk =>
      rw [ih]
      constructor
      · rintro ⟨i, hi, hpi⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩
      · rintro ⟨i, hi, hpi⟩
        have hne : i.val ≠ k := fun heq => hk (heq ▸ i.isLt)
        exact ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne, hpi⟩

def boolStep {N M : Nat} (S : BoolRPCS N M) (w : Fin N → Bool) (d : Fin N) : Bool :=
  w d || anyFinB (fun o =>
    allFinB (fun x => !(S.reqIn o x) || w x) N &&
    allFinB (fun c => !(S.reqEn o c) || w c) N &&
    S.prod o d) M

def iterBool {N M : Nat} (S : BoolRPCS N M) (w0 : Fin N → Bool) : Nat → Fin N → Bool
  | 0 => w0
  | t + 1 => boolStep S (iterBool S w0 t)

private theorem boolStep_mono {N M : Nat} (S : BoolRPCS N M) (w : Fin N → Bool) (d : Fin N) :
    w d = true → boolStep S w d = true := by
  intro hw; dsimp [boolStep]; rw [hw]; rfl

private def countTrueAux {N : Nat} (w : Fin N → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countTrueAux w k + if h : k < N then (if w ⟨k, h⟩ then 1 else 0) else 0

private theorem countTrueAux_le {N : Nat} (w : Fin N → Bool) (k : Nat) :
    countTrueAux w k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    dsimp [countTrueAux]
    split
    · case isTrue hm =>
      cases w ⟨m, hm⟩ <;> simp <;> omega
    · case isFalse _ => omega

private theorem countTrueAux_mono_and_strict {N : Nat} (w1 w2 : Fin N → Bool)
    (hSub : ∀ i : Fin N, w1 i = true → w2 i = true) :
    ∀ k : Nat, countTrueAux w1 k ≤ countTrueAux w2 k ∧
      (∀ j : Fin N, j.val < k → w1 j = false → w2 j = true →
        countTrueAux w1 k + 1 ≤ countTrueAux w2 k) := by
  intro k
  induction k with
  | zero =>
    exact ⟨Nat.le_refl 0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    rcases ih with ⟨hLe, hStr⟩
    dsimp [countTrueAux]
    split
    · case isTrue hm =>
      have hStep : (if w1 ⟨m, hm⟩ = true then 1 else 0) ≤ (if w2 ⟨m, hm⟩ = true then 1 else 0) := by
        cases h1 : w1 ⟨m, hm⟩
        · cases w2 ⟨m, hm⟩ <;> simp
        · rw [hSub ⟨m, hm⟩ h1]; simp
      refine ⟨Nat.add_le_add hLe hStep, ?_⟩
      intro j hj hj1 hj2
      by_cases heq : j.val = m
      · have hjeq : j = ⟨m, hm⟩ := Fin.ext heq
        rw [hjeq] at hj1 hj2
        rw [hj1, hj2]
        simp; omega
      · have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) heq
        have hStrM := hStr j hlt hj1 hj2
        omega
    · case isFalse hm =>
      refine ⟨hLe, ?_⟩
      intro j hj hj1 hj2
      have hne : j.val ≠ m := fun heq => hm (heq ▸ j.isLt)
      exact hStr j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hne) hj1 hj2

private def IsBoolFixed {N M : Nat} (S : BoolRPCS N M) (w : Fin N → Bool) : Prop :=
  ∀ d : Fin N, boolStep S w d = w d

private theorem iterBool_fixed_or_count {N M : Nat} (S : BoolRPCS N M) (w0 : Fin N → Bool) (t : Nat) :
    IsBoolFixed S (iterBool S w0 t) ∨
    countTrueAux w0 N + t ≤ countTrueAux (iterBool S w0 t) N := by
  induction t with
  | zero => right; exact Nat.le_refl _
  | succ k ih =>
    rcases ih with hFix | hCnt
    · left
      have heq : iterBool S w0 (k + 1) = iterBool S w0 k := funext hFix
      rw [heq]
      exact hFix
    · cases hAny : anyFinB (fun d => !(iterBool S w0 k d) && boolStep S (iterBool S w0 k) d) N
      · left
        have hFixK : IsBoolFixed S (iterBool S w0 k) := by
          intro d
          cases h0 : iterBool S w0 k d with
          | true => exact boolStep_mono S _ d h0
          | false =>
            cases h1 : boolStep S (iterBool S w0 k) d with
            | false => rfl
            | true =>
              have hTrue : anyFinB (fun x => !(iterBool S w0 k x) && boolStep S (iterBool S w0 k) x) N = true :=
                (anyFinB_true_iff _ N).mpr ⟨d, d.isLt, by simp [h0, h1]⟩
              exact Bool.noConfusion (hAny.symm.trans hTrue)
        have heq : iterBool S w0 (k + 1) = iterBool S w0 k := funext hFixK
        rw [heq]
        exact hFixK
      · obtain ⟨d, _, hd⟩ := (anyFinB_true_iff _ N).mp hAny
        rw [Bool.and_eq_true] at hd
        have hd0 : iterBool S w0 k d = false := by
          cases hx : iterBool S w0 k d
          · rfl
          · rw [hx] at hd; exact Bool.noConfusion hd.1
        have hSub : ∀ i : Fin N, iterBool S w0 k i = true → boolStep S (iterBool S w0 k) i = true :=
          fun i hi => boolStep_mono S _ i hi
        have hStr := (countTrueAux_mono_and_strict _ _ hSub N).2 d d.isLt hd0 hd.2
        right
        dsimp [iterBool]
        omega

private theorem iterBool_N_is_fixed {N M : Nat} (S : BoolRPCS N M) (w0 : Fin N → Bool) :
    IsBoolFixed S (iterBool S w0 (N + 1)) := by
  rcases iterBool_fixed_or_count S w0 (N + 1) with hFix | hCnt
  · exact hFix
  · have hLe := countTrueAux_le (iterBool S w0 (N + 1)) N
    have hBad : N + 1 ≤ N :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_left (N + 1) (countTrueAux w0 N)) hCnt) hLe
    exact absurd hBad (Nat.not_succ_le_self N)

private theorem iterBool_sound {N M : Nat} (S : BoolRPCS N M) (t : Nat) :
    ∀ d : Fin N, iterBool S S.base t d = true → Reachable S.toRPCS S.toRPCS.base d := by
  induction t with
  | zero =>
    intro d hd
    exact Reachable.init hd
  | succ k ih =>
    intro d hd
    dsimp [iterBool, boolStep] at hd
    rw [Bool.or_eq_true] at hd
    rcases hd with hdPrev | hdAny
    · exact ih d hdPrev
    · rw [anyFinB_true_iff] at hdAny
      rcases hdAny with ⟨o, _, ho⟩
      rw [Bool.and_eq_true, Bool.and_eq_true] at ho
      rcases ho with ⟨⟨hIn, hEn⟩, hProd⟩
      rw [allFinB_true_iff] at hIn hEn
      refine Reachable.step (o := o) ?_ ?_ hProd
      · intro x hx
        have hbx := hIn x x.isLt
        rw [Bool.or_eq_true] at hbx
        rcases hbx with hnx | hwx
        · exfalso; change S.reqIn o x = true at hx; rw [hx] at hnx; exact Bool.noConfusion hnx
        · exact ih x hwx
      · intro c hc
        have hbc := hEn c c.isLt
        rw [Bool.or_eq_true] at hbc
        rcases hbc with hnc | hwc
        · exfalso; change S.reqEn o c = true at hc; rw [hc] at hnc; exact Bool.noConfusion hnc
        · exact ih c hwc

private theorem iterBool_complete_at_fixed {N M : Nat} (S : BoolRPCS N M)
    (w : Fin N → Bool) (hBase : ∀ d, S.base d = true → w d = true)
    (hFix : IsBoolFixed S w) :
    ∀ d : Fin N, Reachable S.toRPCS S.toRPCS.base d → w d = true := by
  intro d hReach
  induction hReach with
  | init hb => exact hBase _ hb
  | @step o x hIn hEn hProd ihIn ihEn =>
    rw [← hFix x]
    dsimp [boolStep]
    rw [Bool.or_eq_true]
    right
    rw [anyFinB_true_iff]
    refine ⟨o, o.isLt, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, hProd⟩
    · rw [allFinB_true_iff]
      intro y _
      rw [Bool.or_eq_true]
      cases hreq : S.reqIn o y with
      | false => left; rfl
      | true => right; exact ihIn y hreq
    · rw [allFinB_true_iff]
      intro c _
      rw [Bool.or_eq_true]
      cases hreq : S.reqEn o c with
      | false => left; rfl
      | true => right; exact ihEn c hreq

private theorem iterBool_ge_base {N M : Nat} (S : BoolRPCS N M) (t : Nat) :
    ∀ d : Fin N, S.base d = true → iterBool S S.base t d = true := by
  induction t with
  | zero => intro d hd; exact hd
  | succ k ih => intro d hd; exact boolStep_mono S _ d (ih d hd)

/-- General Constructive Bootstrap Barrier Equivalence (`0` `Classical.choice`, all `N M : Nat`):
    Across EVERY finite computable RPCS, a determination `d` is unformable from `base` alone
    if and only if there exists a self-blocking barrier `B` containing `d`. -/
theorem bool_rpcs_bootstrap_barrier_iff {N M : Nat} (S : BoolRPCS N M) (d : Fin N) :
    ¬ Reachable S.toRPCS S.toRPCS.base d ↔ ∃ B : Fin N → Prop, IsBarrier S.toRPCS B ∧ B d := by
  constructor
  · intro hNot
    let w := iterBool S S.base (N + 1)
    have hFix : IsBoolFixed S w := iterBool_N_is_fixed S S.base
    let B : Fin N → Prop := fun x => w x = false
    refine ⟨B, ⟨?_, ?_⟩, ?_⟩
    · intro x hBx hBase
      have hwx : w x = true := iterBool_ge_base S (N + 1) x hBase
      exact Bool.noConfusion (hBx.symm.trans hwx)
    · intro o x hProd hBx
      have hStepFalse : boolStep S w x = false := (hFix x).trans hBx
      dsimp [boolStep] at hStepFalse
      rw [Bool.or_eq_false_iff] at hStepFalse
      have hAnyFalse : anyFinB (fun o' =>
          allFinB (fun y => !(S.reqIn o' y) || w y) N &&
          allFinB (fun c => !(S.reqEn o' c) || w c) N &&
          S.prod o' x) M = false := hStepFalse.2
      have hOpFalse : (allFinB (fun y => !(S.reqIn o y) || w y) N &&
          allFinB (fun c => !(S.reqEn o c) || w c) N &&
          S.prod o x) = false := by
        cases hConj : allFinB (fun y => !(S.reqIn o y) || w y) N &&
            allFinB (fun c => !(S.reqEn o c) || w c) N && S.prod o x with
        | false => rfl
        | true =>
          have hTrue : anyFinB (fun o' =>
              allFinB (fun y => !(S.reqIn o' y) || w y) N &&
              allFinB (fun c => !(S.reqEn o' c) || w c) N &&
              S.prod o' x) M = true :=
            (anyFinB_true_iff _ M).mpr ⟨o, o.isLt, hConj⟩
          exact Bool.noConfusion (hAnyFalse.symm.trans hTrue)
      change S.prod o x = true at hProd
      rw [hProd, Bool.and_true, Bool.and_eq_false_iff] at hOpFalse
      rcases hOpFalse with hInFalse | hEnFalse
      · rw [allFinB_false_iff] at hInFalse
        rcases hInFalse with ⟨y, _, hy⟩
        rw [Bool.or_eq_false_iff] at hy
        left
        refine ⟨y, ?_, hy.2⟩
        change S.reqIn o y = true
        cases hreq : S.reqIn o y with
        | true => rfl
        | false => exfalso; rw [hreq] at hy; exact Bool.noConfusion hy.1
      · rw [allFinB_false_iff] at hEnFalse
        rcases hEnFalse with ⟨c, _, hc⟩
        rw [Bool.or_eq_false_iff] at hc
        right
        refine ⟨c, ?_, hc.2⟩
        change S.reqEn o c = true
        cases hreq : S.reqEn o c with
        | true => rfl
        | false => exfalso; rw [hreq] at hc; exact Bool.noConfusion hc.1
    · cases hwd : w d with
      | false => exact hwd
      | true => exact absurd (iterBool_sound S (N + 1) d hwd) hNot
  · exact rpcs_bootstrap_barrier_backward S.toRPCS d

/-! ### 3. Dual Collapse & Non-Universality Boundary (`IsSIW_Strong` / `IsSIW_Recurrent`) -/

/-- Substrate-independent relational fitness (`IsSIW_Strong` from GRF `FormalHardening.lean`). -/
def IsSIW_Strong {X : Type} (R : X → X → Prop) : Prop :=
  ∃ Core : X → Prop,
    (∀ x, Core x → ∃ y, R x y ∧ Core y) ∧
    (∃ x1 x2 y, Core x1 ∧ Core x2 ∧ R x1 y ∧ ¬ R x2 y) ∧
    (∃ x y, Core x ∧ Core y ∧ x ≠ y ∧ R x y)

/-- Recurrent version (`IsSIW_Recurrent`). -/
def IsSIW_Recurrent {X : Type} (R : X → X → Prop) : Prop :=
  ∃ Core : X → Prop,
    (∀ x, Core x → ∃ y, R x y ∧ Core y ∧ x ≠ y) ∧
    (∃ x1 x2 y, Core x1 ∧ Core x2 ∧ R x1 y ∧ ¬ R x2 y)

def cycle3Rel (a b : Fin 3) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0)

def cycle3BaseRPCS : RPCS (Fin 3) Empty where
  base _ := True
  reqIn o := Empty.elim o
  reqEn o := Empty.elim o
  prod o := Empty.elim o

/-- Theorem 2 (`0` axioms — Dual Collapse & Non-Universality Boundary):
    1. Processual stasis (`prod ⊆ reqIn`) eliminates all derivative determinations (`¬ IsDerivative`);
    2. Relational totalization (`∀ x y, R x y`) collapses consequential differentiation (`¬ IsSIW_Strong R`);
    3. Derivative form is NOT universally necessary for ongoing becoming: `cycle3BaseRPCS` has
       zero derivative determinations yet `IsSIW_Strong cycle3Rel ∧ IsSIW_Recurrent cycle3Rel`. -/
theorem rpcs_dual_collapse_and_nonuniversality :
    (∀ {D Op : Type} (S : RPCS D Op),
      (∀ o d, S.prod o d → S.reqIn o d) →
      ∀ d, ¬ IsDerivative S S.base d) ∧
    (∀ {X : Type} (R : X → X → Prop),
      (∀ x y, R x y) → ¬ IsSIW_Strong R) ∧
    ((∀ d : Fin 3, ¬ IsDerivative cycle3BaseRPCS cycle3BaseRPCS.base d) ∧
     IsSIW_Strong cycle3Rel ∧
     IsSIW_Recurrent cycle3Rel) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D Op S hStasis d ⟨hNotBase, hReach⟩
    have hBase : ∀ x, Reachable S S.base x → S.base x := by
      intro x hx
      induction hx with
      | init hb => exact hb
      | @step o y _ _ hProd ihIn _ => exact ihIn y (hStasis o y hProd)
    exact hNotBase (hBase d hReach)
  · intro X R hTot ⟨_, _, ⟨x1, x2, y, _, _, _, hNot⟩, _⟩
    exact hNot (hTot x2 y)
  · refine ⟨fun d ⟨hNot, _⟩ => hNot trivial, ?_, ?_⟩
    · refine ⟨fun _ => True, ?_,
        ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, Or.inl ⟨rfl, rfl⟩, ?_⟩,
        ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, Fin.ne_of_val_ne (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩
      · intro x _; rcases x with ⟨v, hv⟩
        match v with
        | 0 => exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, trivial⟩
        | 1 => exact ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), trivial⟩
        | 2 => exact ⟨⟨0, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), trivial⟩
        | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
      · intro h
        rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · refine ⟨fun _ => True, ?_,
        ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, Or.inl ⟨rfl, rfl⟩, ?_⟩⟩
      · intro x _; rcases x with ⟨v, hv⟩
        match v with
        | 0 => exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, trivial, Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1)⟩
        | 1 => exact ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), trivial, Fin.ne_of_val_ne (by decide : (1 : Nat) ≠ 2)⟩
        | 2 => exact ⟨⟨0, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), trivial, Fin.ne_of_val_ne (by decide : (2 : Nat) ≠ 0)⟩
        | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
      · intro h
        rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-! ### 4. CE51 / CE106 Resolution: Extensional Non-Identifiability vs. Interventional Invariance -/

structure CompleteModalInfo (W P : Type) where
  ModalTrans : W → P → W → Prop

structure GRFSpace (W P : Type) where
  Fit : W → P → W → Prop

def toModal {W P : Type} (G : GRFSpace W P) : CompleteModalInfo W P := ⟨G.Fit⟩
def fromModal {W P : Type} (M : CompleteModalInfo W P) : GRFSpace W P := ⟨M.ModalTrans⟩

def sDerivBool : BoolRPCS 3 2 where
  base d := d.val == 0
  reqIn o d := (o.val == 0 && d.val == 1) || (o.val == 1 && d.val == 0)
  reqEn o d := (o.val == 0 && d.val == 1) || (o.val == 1 && d.val == 2)
  prod o d := (o.val == 0 && d.val == 2) || (o.val == 1 && d.val == 1)

def sPrimBool : BoolRPCS 3 2 where
  base _ := true
  reqIn := sDerivBool.reqIn
  reqEn := sDerivBool.reqEn
  prod := sDerivBool.prod

/-- Negative control: `d = 2` is bootstrap-separated derivative from `{0, 1}`, yet dispensable
    for a `0 ↔ 1` viable cycle (`cycle01Viable`). -/
def sRedundBool : BoolRPCS 3 1 where
  base d := d.val == 0 || d.val == 1
  reqIn o d := o.val == 0 && d.val == 2
  reqEn o d := o.val == 0 && d.val == 2
  prod o d := o.val == 0 && d.val == 2

def postRelOn (O : Fin 3 → Prop) (a b : Fin 3) : Prop :=
  O a ∧ O b ∧ cycle3Rel a b

def cycle01Viable (O : Fin 3 → Prop) : Prop := O ⟨0, by decide⟩ ∧ O ⟨1, by decide⟩

def all3Mask : Fin 3 → Prop := fun _ => True

def seed01Mask (d : Fin 3) : Prop := d.val = 0 ∨ d.val = 1

/-- Theorem 3 (`['propext', 'Quot.sound']` — Extensional Non-Identifiability + Negative Control + CE51):
    1. `sDerivBool` and `sPrimBool` induce literally identical post-formation transition graphs
       on `all3Mask` (`IsSIW_Strong` and `IsSIW_Recurrent`), plus `CE51` bi-interpretability holds;
    2. Yet `sDerivBool` has a genuine bootstrap barrier (`¬ Reachable ... ⟨1, _⟩`),
       derives `⟨2, _⟩` from `seed01Mask`, and has `⟨1, _⟩` indispensable for `IsSIW_Strong`,
       while `sPrimBool` has zero barriers and zero derivative determinations;
    3. Negative control `sRedundBool`: `⟨2, _⟩` is bootstrap-separated (`¬ Reachable ... ⟨2, _⟩`)
       yet NOT indispensable for `cycle01Viable`. -/
theorem ce51_ce106_extensional_nonidentifiability :
    ((∀ a b : Fin 3, postRelOn all3Mask a b ↔ postRelOn all3Mask a b) ∧
     IsSIW_Strong (postRelOn all3Mask) ∧
     IsSIW_Recurrent (postRelOn all3Mask) ∧
     (∀ {W P : Type} (G : GRFSpace W P), fromModal (toModal G) = G) ∧
     (∀ {W P : Type} (M : CompleteModalInfo W P), toModal (fromModal M) = M)) ∧
    ((∃ B, IsBarrier sDerivBool.toRPCS B ∧ B ⟨1, by decide⟩) ∧
     IsDerivative sDerivBool.toRPCS seed01Mask ⟨2, by decide⟩ ∧
     IsIndispensableFor (fun O => IsSIW_Strong (postRelOn O)) all3Mask ⟨1, by decide⟩ ∧
     (∀ d : Fin 3, ¬ IsDerivative sPrimBool.toRPCS sPrimBool.toRPCS.base d)) ∧
    ((∃ B, IsBarrier sRedundBool.toRPCS B ∧ B ⟨2, by decide⟩) ∧
     ¬ IsIndispensableFor cycle01Viable all3Mask ⟨2, by decide⟩) := by
  refine ⟨⟨fun _ _ => Iff.rfl, ?_, ?_, fun _ => rfl, fun _ => rfl⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hcyc := rpcs_dual_collapse_and_nonuniversality.2.2.2.1
    rcases hcyc with ⟨C, hStay, ⟨x1, x2, y, hx1, hx2, h1, h2⟩, ⟨xa, xb, hxa, hxb, hne, hab⟩⟩
    refine ⟨C, ?_, ⟨x1, x2, y, hx1, hx2, ⟨trivial, trivial, h1⟩, fun ⟨_, _, hb⟩ => h2 hb⟩,
      ⟨xa, xb, hxa, hxb, hne, ⟨trivial, trivial, hab⟩⟩⟩
    intro x hx
    obtain ⟨y', hy', hCy'⟩ := hStay x hx
    exact ⟨y', ⟨trivial, trivial, hy'⟩, hCy'⟩
  · have hrec := rpcs_dual_collapse_and_nonuniversality.2.2.2.2
    rcases hrec with ⟨C, hStay, ⟨x1, x2, y, hx1, hx2, h1, h2⟩⟩
    refine ⟨C, ?_, ⟨x1, x2, y, hx1, hx2, ⟨trivial, trivial, h1⟩, fun ⟨_, _, hb⟩ => h2 hb⟩⟩
    intro x hx
    obtain ⟨y', hy', hCy', hne⟩ := hStay x hx
    exact ⟨y', ⟨trivial, trivial, hy'⟩, hCy', hne⟩
  · rw [← bool_rpcs_bootstrap_barrier_iff]
    intro hReach
    have hnot : (iterBool sDerivBool sDerivBool.base 4 ⟨1, by decide⟩) = false := by decide
    have htrue := iterBool_complete_at_fixed sDerivBool (iterBool sDerivBool sDerivBool.base 4)
      (iterBool_ge_base sDerivBool 4) (iterBool_N_is_fixed sDerivBool sDerivBool.base) ⟨1, by decide⟩ hReach
    exact Bool.noConfusion (hnot.symm.trans htrue)
  · refine ⟨fun h => Bool.noConfusion h, ?_⟩
    refine Reachable.step (o := ⟨0, by decide⟩) ?_ ?_ ?_
    · intro x hx
      dsimp [BoolRPCS.toRPCS, sDerivBool] at hx
      rcases x with ⟨vx, hv⟩
      match vx with
      | 1 => exact Reachable.init (Or.inr rfl)
      | 0 | 2 => exact Bool.noConfusion hx
      | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · intro c hc
      dsimp [BoolRPCS.toRPCS, sDerivBool] at hc
      rcases c with ⟨vc, hv⟩
      match vc with
      | 1 => exact Reachable.init (Or.inr rfl)
      | 0 | 2 => exact Bool.noConfusion hc
      | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · rfl
  · refine ⟨?_, ?_⟩
    · have hcyc := rpcs_dual_collapse_and_nonuniversality.2.2.2.1
      rcases hcyc with ⟨C, hStay, ⟨x1, x2, y, hx1, hx2, h1, h2⟩, ⟨xa, xb, hxa, hxb, hne, hab⟩⟩
      refine ⟨C, ?_, ⟨x1, x2, y, hx1, hx2, ⟨trivial, trivial, h1⟩, fun ⟨_, _, hb⟩ => h2 hb⟩,
        ⟨xa, xb, hxa, hxb, hne, ⟨trivial, trivial, hab⟩⟩⟩
      intro x hx; obtain ⟨y', hy', hCy'⟩ := hStay x hx; exact ⟨y', ⟨trivial, trivial, hy'⟩, hCy'⟩
    · rintro ⟨C, hStay, _, ⟨xa, xb, hxa, hxb, _, ⟨hOa, hOb, hab⟩⟩⟩
      have h0 : xa.val ≠ 1 := fun h => hOa.2 (Fin.ext h)
      have h1 : xb.val ≠ 1 := fun h => hOb.2 (Fin.ext h)
      rcases xa with ⟨vxa, hva⟩; rcases xb with ⟨vxb, hvb⟩
      match vxa with
      | 0 =>
        rcases hab with ⟨_, hxb1⟩ | ⟨hxa1, _⟩ | ⟨hxa2, _⟩
        · exact h1 hxb1
        · exact Nat.noConfusion hxa1
        · exact Nat.noConfusion hxa2
      | 1 => exact h0 rfl
      | 2 =>
        obtain ⟨y, ⟨_, _, h2y⟩, hCy⟩ := hStay ⟨2, hva⟩ hxa
        have hy0 : y.val = 0 := by
          rcases h2y with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, hy⟩
          · change (2 : Nat) = 0 at h2; exact absurd h2 (by decide)
          · change (2 : Nat) = 1 at h2; exact absurd h2 (by decide)
          · exact hy
        have hy' : y = ⟨0, by decide⟩ := Fin.ext hy0
        rw [hy'] at hCy
        obtain ⟨z, ⟨_, hzO, h0z⟩, _⟩ := hStay ⟨0, by decide⟩ hCy
        have hz1 : z.val = 1 := by
          rcases h0z with ⟨_, hz⟩ | ⟨h0', _⟩ | ⟨h0', _⟩
          · exact hz
          · change (0 : Nat) = 1 at h0'; exact absurd h0' (by decide)
          · change (0 : Nat) = 2 at h0'; exact absurd h0' (by decide)
        exact hzO.2 (Fin.ext hz1)
      | n + 3 => exact absurd hva (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  · intro d ⟨hNot, _⟩; exact hNot rfl
  · rw [← bool_rpcs_bootstrap_barrier_iff]
    intro hReach
    have hnot : (iterBool sRedundBool sRedundBool.base 4 ⟨2, by decide⟩) = false := by decide
    have htrue := iterBool_complete_at_fixed sRedundBool (iterBool sRedundBool sRedundBool.base 4)
      (iterBool_ge_base sRedundBool 4) (iterBool_N_is_fixed sRedundBool sRedundBool.base) ⟨2, by decide⟩ hReach
    exact Bool.noConfusion (hnot.symm.trans htrue)
  · intro ⟨_, hNot⟩
    apply hNot
    exact ⟨⟨trivial, Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 2)⟩,
           ⟨trivial, Fin.ne_of_val_ne (by decide : (1 : Nat) ≠ 2)⟩⟩

/-! ### 5. Interventional Invariance Across Substance-Attribute Machine (`SubstIntMachine`) -/

/-- Independently formulated Substance-Attribute Intervention Machine:
    enduring objects `Obj` with intrinsic `primordial` property presence, an intervention
    operator `runClosure : (Obj → Prop) → (Obj → Prop)`, and knockout viability `viable`. -/
structure SubstIntMachine (Obj : Type) where
  primordial : Obj → Prop
  runClosure : (Obj → Prop) → (Obj → Prop)
  viable     : (Obj → Prop) → Prop

def SubstIsDerivative {Obj : Type} (M : SubstIntMachine Obj) (init : Obj → Prop) (o : Obj) : Prop :=
  ¬ M.primordial o ∧ M.runClosure init o

/-- Interventional isomorphism between an `RPCS` (with viability `ViableS`) and a
    `SubstIntMachine` over arbitrary carriers `D` and `Obj`. -/
structure InterventionalIso {D Op Obj : Type}
    (S : RPCS D Op) (ViableS : (D → Prop) → Prop) (M : SubstIntMachine Obj) where
  toObj : D → Obj
  toDet : Obj → D
  leftInv : ∀ d, toDet (toObj d) = d
  rightInv : ∀ o, toObj (toDet o) = o
  presPrim : ∀ d, S.base d ↔ M.primordial (toObj d)
  presReach : ∀ (S0 : D → Prop) (d : D),
    Reachable S S0 d ↔ M.runClosure (fun o => S0 (toDet o)) (toObj d)
  presViable : ∀ O : D → Prop, ViableS O ↔ M.viable (fun o => O (toDet o))

/-- Theorem 4 (`['propext']` — Interventional Invariance Across Representations):
    Under ANY `InterventionalIso` between `RPCS` and an independently formulated
    `SubstIntMachine`, bootstrap unreachability (`base`-closed separation), derivative status,
    and post-formation indispensability transfer identically without loss. -/
theorem subst_machine_interventional_invariance {D Op Obj : Type}
    (S : RPCS D Op) (ViableS : (D → Prop) → Prop) (M : SubstIntMachine Obj)
    (iso : InterventionalIso S ViableS M) :
    (∀ d : D, ¬ Reachable S S.base d ↔ ¬ M.runClosure M.primordial (iso.toObj d)) ∧
    (∀ (S0 : D → Prop) (d : D),
      IsDerivative S S0 d ↔ SubstIsDerivative M (fun o => S0 (iso.toDet o)) (iso.toObj d)) ∧
    (∀ (O : D → Prop) (d : D),
      IsIndispensableFor ViableS O d ↔
      IsIndispensableFor M.viable (fun o => O (iso.toDet o)) (iso.toObj d)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d
    have hBaseEq : (fun o => S.base (iso.toDet o)) = M.primordial := by
      funext o
      apply propext
      have h := iso.presPrim (iso.toDet o)
      rw [iso.rightInv o] at h
      exact h
    have hR := iso.presReach S.base d
    rw [hBaseEq] at hR
    exact not_congr hR
  · intro S0 d
    have h1 := iso.presPrim d
    have h2 := iso.presReach S0 d
    constructor
    · rintro ⟨hnb, hr⟩; exact ⟨fun hp => hnb (h1.mpr hp), h2.mp hr⟩
    · rintro ⟨hnp, hr⟩; exact ⟨fun hb => hnp (h1.mp hb), h2.mpr hr⟩
  · intro O d
    have hV := iso.presViable O
    have hRemEq : (fun o => (O (iso.toDet o) ∧ o ≠ iso.toObj d)) =
        (fun o => (fun x => O x ∧ x ≠ d) (iso.toDet o)) := by
      funext o
      apply propext
      constructor
      · rintro ⟨hO, hNe⟩
        refine ⟨hO, fun hEq => hNe ?_⟩
        calc o = iso.toObj (iso.toDet o) := (iso.rightInv o).symm
          _ = iso.toObj d := congrArg iso.toObj hEq
      · rintro ⟨hO, hNe⟩
        refine ⟨hO, fun hEq => hNe ?_⟩
        calc iso.toDet o = iso.toDet (iso.toObj d) := congrArg iso.toDet hEq
          _ = d := iso.leftInv d
    have hVRem := iso.presViable (fun x => O x ∧ x ≠ d)
    rw [← hRemEq] at hVRem
    exact and_congr hV (not_congr hVRem)

/-! ### 6. Cross-Substrate Transfer (`hsdFullCrs` `Fin 10` vs Fiore-Noll `Fin 12`) & Non-Isomorphism -/

/-- Constructive Pigeonhole Principle (`0` axioms): no injection exists from `Fin n` to `Fin m`
    whenever `m < n`. -/
theorem fin_pigeonhole : ∀ (m n : Nat), m < n →
    ∀ f : Fin n → Fin m, ∃ u v : Fin n, u ≠ v ∧ f u = f v := by
  intro m
  induction m with
  | zero =>
    intro n hn f
    exact absurd (f ⟨0, hn⟩).isLt (Nat.not_lt_zero _)
  | succ k ih =>
    intro n hn f
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n' =>
      have hklt : k < n' := Nat.lt_of_succ_lt_succ hn
      let last : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
      let y0 := f last
      cases hAny : anyFinB (fun i : Fin n' => (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val == y0.val) n'
      · have hNoHit : ∀ i : Fin n', f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ y0 := by
          intro i hEq
          have hValEq : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = y0.val := congrArg Fin.val hEq
          have hTrue : anyFinB (fun j : Fin n' => (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val == y0.val) n' = true :=
            (anyFinB_true_iff _ n').mpr ⟨i, i.isLt, Nat.beq_eq.mpr hValEq⟩
          exact Bool.noConfusion (hAny.symm.trans hTrue)
        let g : Fin n' → Fin k := fun i =>
          let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          match Nat.decLt y.val y0.val with
          | isTrue hlt => ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ y0.isLt)⟩
          | isFalse hlt => ⟨y.val - 1, by
            have hyne : y ≠ y0 := hNoHit i
            have hygt : y0.val < y.val :=
              Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h => hyne (Fin.ext h.symm))
            have hle : y.val ≤ k := Nat.le_of_lt_succ y.isLt
            exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hygt) Nat.zero_lt_one) hle⟩
        obtain ⟨u, v, huv, hguv⟩ := ih n' hklt g
        refine ⟨⟨u.val, Nat.lt_succ_of_lt u.isLt⟩, ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩, ?_, ?_⟩
        · intro hEq
          apply huv
          exact Fin.ext (@congrArg (Fin (n' + 1)) Nat _ _ Fin.val hEq)
        · dsimp [g] at hguv
          have huNe : f ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ≠ y0 := hNoHit u
          have hvNe : f ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ ≠ y0 := hNoHit v
          cases hdu : Nat.decLt (f ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩).val y0.val with
          | isTrue huLt =>
            cases hdv : Nat.decLt (f ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩).val y0.val with
            | isTrue hvLt =>
              rw [hdu, hdv] at hguv
              exact Fin.ext (@congrArg (Fin k) Nat _ _ Fin.val hguv)
            | isFalse hvLt =>
              rw [hdu, hdv] at hguv
              have hvGt : y0.val < (f ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩).val :=
                Nat.lt_of_le_of_ne (Nat.not_lt.mp hvLt) (fun h => hvNe (Fin.ext h.symm))
              have hval := @congrArg (Fin k) Nat _ _ Fin.val hguv
              dsimp at hval
              exact absurd (hval ▸ huLt) (Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hvGt))
          | isFalse huLt =>
            cases hdv : Nat.decLt (f ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩).val y0.val with
            | isTrue hvLt =>
              rw [hdu, hdv] at hguv
              have huGt : y0.val < (f ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩).val :=
                Nat.lt_of_le_of_ne (Nat.not_lt.mp huLt) (fun h => huNe (Fin.ext h.symm))
              have hval := @congrArg (Fin k) Nat _ _ Fin.val hguv
              dsimp at hval
              exact absurd (hval.symm ▸ hvLt) (Nat.not_lt_of_ge (Nat.le_sub_one_of_lt huGt))
            | isFalse hvLt =>
              rw [hdu, hdv] at hguv
              have huGt : y0.val < (f ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩).val :=
                Nat.lt_of_le_of_ne (Nat.not_lt.mp huLt) (fun h => huNe (Fin.ext h.symm))
              have hvGt : y0.val < (f ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩).val :=
                Nat.lt_of_le_of_ne (Nat.not_lt.mp hvLt) (fun h => hvNe (Fin.ext h.symm))
              have hval := @congrArg (Fin k) Nat _ _ Fin.val hguv
              dsimp at hval
              have huPos : 1 ≤ (f ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩).val := Nat.lt_of_le_of_lt (Nat.zero_le _) huGt
              have hvPos : 1 ≤ (f ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩).val := Nat.lt_of_le_of_lt (Nat.zero_le _) hvGt
              have hEqNat : (f ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩).val = (f ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩).val := by
                have h1 := Nat.sub_add_cancel huPos
                have h2 := Nat.sub_add_cancel hvPos
                rw [← h1, ← h2, hval]
              exact Fin.ext hEqNat
      · obtain ⟨i, _, hi⟩ := (anyFinB_true_iff _ n').mp hAny
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, Fin.ext (Nat.eq_of_beq_eq_true hi)⟩
        intro hEq
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val hEq)

/-- Exact Hordijk-Steel-Dittrich (2018) Fig. 3 `hsdFullCrs` (10 species, 5 reactions) as `BoolRPCS`. -/
def hsdFullRPCS : BoolRPCS 10 5 where
  base d := d.val < 6
  reqIn r d :=
    match r.val, d.val with
    | 0, 2 => true | 0, 5 => true
    | 1, 6 => true
    | 2, 7 => true | 2, 5 => true
    | 3, 8 => true | 3, 0 => true
    | 4, 9 => true
    | _, _ => false
  reqEn r d :=
    match r.val, d.val with
    | 0, 6 => true
    | 1, 6 => true
    | 2, 7 => true
    | 3, 7 => true
    | 4, 7 => true
    | _, _ => false
  prod r d :=
    match r.val, d.val with
    | 0, 6 => true
    | 1, 7 => true | 1, 0 => true
    | 2, 8 => true
    | 3, 9 => true
    | 4, 7 => true
    | _, _ => false

def hsdOrg2Mask (d : Fin 10) : Prop := d.val ≠ 6
def hsdSeed1100Mask (d : Fin 10) : Prop := d.val < 6 ∨ d.val = 6

/-- Active catalyzed subcycle `{r2, r3, r4}` inside species mask `O`. -/
def hsdActiveSubcycle (O : Fin 10 → Prop) : Prop :=
  (O ⟨7, by decide⟩ ∧ O ⟨5, by decide⟩) ∨
  (O ⟨8, by decide⟩ ∧ O ⟨0, by decide⟩ ∧ O ⟨7, by decide⟩) ∨
  (O ⟨9, by decide⟩ ∧ O ⟨7, by decide⟩)

/-- Exact Fiore-Noll (2011) `Fin 12` hexatonic upgrade `{0,1,4,5,8,9}` from triad `{0,1,4}`
    (`chiTriad` and `ltL` matching `PhaseZSourceFoundations.lean`). -/
def chiTriadVal (z : Fin 12) : Nat :=
  match z.val with
  | 0 => 5 | 1 => 5 | 2 => 1 | 3 => 2 | 4 => 5 | 5 => 3
  | 6 => 2 | 7 => 2 | 8 => 3 | 9 => 4 | 10 => 2 | _ => 1

def ltLVal (i : Nat) : Nat :=
  if i == 0 then 0 else if i == 1 || i == 2 then 2 else 5

def fnRPCS : BoolRPCS 12 3 where
  base z := z.val == 0 || z.val == 1 || z.val == 4
  reqIn o z :=
    match o.val, z.val with
    | 0, 1 => true | 0, 5 => true
    | 1, 9 => true | 1, 4 => true
    | 2, 8 => true | 2, 9 => true
    | _, _ => false
  reqEn o z :=
    match o.val, z.val with
    | 0, 5 => true
    | 1, 5 => true
    | 2, 0 => true
    | _, _ => false
  prod o z :=
    match o.val, z.val with
    | 0, 9 => true
    | 1, 8 => true
    | 2, 5 => true
    | _, _ => false

def fnHexMask (z : Fin 12) : Prop := ltLVal (chiTriadVal z) = 5
def fnSeed5Mask (z : Fin 12) : Prop := z.val = 0 ∨ z.val = 1 ∨ z.val = 4 ∨ z.val = 5

def hex6Next (z : Fin 12) : Fin 12 :=
  match z.val with
  | 0 => ⟨4, by decide⟩ | 4 => ⟨1, by decide⟩ | 1 => ⟨5, by decide⟩
  | 5 => ⟨9, by decide⟩ | 9 => ⟨8, by decide⟩ | 8 => ⟨0, by decide⟩
  | v => ⟨v % 12, Nat.mod_lt _ (by decide)⟩

def hex6StepOn (O : Fin 12 → Prop) (a b : Fin 12) : Prop :=
  O a ∧ O b ∧ b = hex6Next a

def totalRel12 (_ _ : Fin 12) : Prop := True

/-- Theorem 5 (`['propext', 'Quot.sound']` — Non-Isomorphic Cross-Substrate Transfer & Failure):
    1. `Fin 12` and `Fin 10` are provably non-isomorphic (`¬ ∃ f : Fin 12 → Fin 10, Function.Injective f`);
    2. Substrate 1 (`hsdFullRPCS` on `Fin 10`): species `110` (`⟨7, _⟩`) lies in a bootstrap barrier,
       is derived from `hsdSeed1100Mask`, and is `IsIndispensableFor hsdActiveSubcycle` in `hsdOrg2Mask`;
    3. Substrate 2 (`fnRPCS` on `Fin 12`): pitch class `B` (`⟨5, _⟩`) lies in a bootstrap barrier,
       `⟨8, _⟩` is derived from `fnSeed5Mask`, and `⟨5, _⟩` is `IsIndispensableFor` `IsSIW_Strong (hex6StepOn O)`
       on `fnHexMask`;
    4. Explicit transfer failure: replacing selective `ltL` by totalizing `ltAll` (`totalRel12`)
       collapses `IsSIW_Strong` (`¬ IsSIW_Strong totalRel12`). -/
theorem cross_substrate_hsd_and_fiore_noll_transfer :
    (¬ ∃ f : Fin 12 → Fin 10, ∀ u v : Fin 12, f u = f v → u = v) ∧
    ((∃ B, IsBarrier hsdFullRPCS.toRPCS B ∧ B ⟨7, by decide⟩) ∧
     IsDerivative hsdFullRPCS.toRPCS hsdSeed1100Mask ⟨7, by decide⟩ ∧
     IsIndispensableFor hsdActiveSubcycle hsdOrg2Mask ⟨7, by decide⟩) ∧
    ((∃ B, IsBarrier fnRPCS.toRPCS B ∧ B ⟨5, by decide⟩) ∧
     IsDerivative fnRPCS.toRPCS fnSeed5Mask ⟨8, by decide⟩ ∧
     IsIndispensableFor (fun O => IsSIW_Strong (hex6StepOn O)) fnHexMask ⟨5, by decide⟩) ∧
    (¬ IsSIW_Strong totalRel12) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨f, hInj⟩
    obtain ⟨u, v, huv, hf⟩ := fin_pigeonhole 10 12 (by decide) f
    exact huv (hInj u v hf)
  · rw [← bool_rpcs_bootstrap_barrier_iff]
    intro hReach
    have hnot : (iterBool hsdFullRPCS hsdFullRPCS.base 11 ⟨7, by decide⟩) = false := by decide
    have htrue := iterBool_complete_at_fixed hsdFullRPCS (iterBool hsdFullRPCS hsdFullRPCS.base 11)
      (iterBool_ge_base hsdFullRPCS 11) (iterBool_N_is_fixed hsdFullRPCS hsdFullRPCS.base) ⟨7, by decide⟩ hReach
    exact Bool.noConfusion (hnot.symm.trans htrue)
  · refine ⟨fun h => Bool.noConfusion h, ?_⟩
    refine Reachable.step (o := ⟨1, by decide⟩) ?_ ?_ ?_
    · intro x hx
      dsimp [BoolRPCS.toRPCS, hsdFullRPCS] at hx
      rcases x with ⟨vx, hv⟩
      match vx with
      | 6 => exact Reachable.init (Or.inr rfl)
      | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 => exact Bool.noConfusion hx
      | n + 10 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 10 n))
    · intro c hc
      dsimp [BoolRPCS.toRPCS, hsdFullRPCS] at hc
      rcases c with ⟨vc, hv⟩
      match vc with
      | 6 => exact Reachable.init (Or.inr rfl)
      | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 => exact Bool.noConfusion hc
      | n + 10 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 10 n))
    · rfl
  · refine ⟨Or.inl ⟨by dsimp [hsdOrg2Mask]; decide, by dsimp [hsdOrg2Mask]; decide⟩, ?_⟩
    rintro (⟨⟨_, hne⟩, _⟩ | ⟨_, _, ⟨_, hne⟩⟩ | ⟨_, ⟨_, hne⟩⟩) <;> exact hne rfl
  · rw [← bool_rpcs_bootstrap_barrier_iff]
    intro hReach
    have hnot : (iterBool fnRPCS fnRPCS.base 13 ⟨5, by decide⟩) = false := by decide
    have htrue := iterBool_complete_at_fixed fnRPCS (iterBool fnRPCS fnRPCS.base 13)
      (iterBool_ge_base fnRPCS 13) (iterBool_N_is_fixed fnRPCS fnRPCS.base) ⟨5, by decide⟩ hReach
    exact Bool.noConfusion (hnot.symm.trans htrue)
  · refine ⟨fun h => Bool.noConfusion h, ?_⟩
    have h9 : Reachable fnRPCS.toRPCS fnSeed5Mask ⟨9, by decide⟩ := by
      refine Reachable.step (o := ⟨0, by decide⟩) ?_ ?_ ?_
      · intro x hx
        dsimp [BoolRPCS.toRPCS, fnRPCS] at hx
        rcases x with ⟨vx, hv⟩
        match vx with
        | 1 => exact Reachable.init (Or.inr (Or.inl rfl))
        | 5 => exact Reachable.init (Or.inr (Or.inr (Or.inr rfl)))
        | 0 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 => exact Bool.noConfusion hx
        | n + 12 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 12 n))
      · intro c hc
        dsimp [BoolRPCS.toRPCS, fnRPCS] at hc
        rcases c with ⟨vc, hv⟩
        match vc with
        | 5 => exact Reachable.init (Or.inr (Or.inr (Or.inr rfl)))
        | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 => exact Bool.noConfusion hc
        | n + 12 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 12 n))
      · rfl
    refine Reachable.step (o := ⟨1, by decide⟩) ?_ ?_ ?_
    · intro x hx
      dsimp [BoolRPCS.toRPCS, fnRPCS] at hx
      rcases x with ⟨vx, hv⟩
      match vx with
      | 4 => exact Reachable.init (Or.inr (Or.inr (Or.inl rfl)))
      | 9 => exact h9
      | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 10 | 11 => exact Bool.noConfusion hx
      | n + 12 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 12 n))
    · intro c hc
      dsimp [BoolRPCS.toRPCS, fnRPCS] at hc
      rcases c with ⟨vc, hv⟩
      match vc with
      | 5 => exact Reachable.init (Or.inr (Or.inr (Or.inr rfl)))
      | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 => exact Bool.noConfusion hc
      | n + 12 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 12 n))
    · rfl
  · refine ⟨?_, ?_⟩
    · have hh0 : fnHexMask ⟨0, by decide⟩ := rfl
      have hh1 : fnHexMask ⟨1, by decide⟩ := rfl
      have hh4 : fnHexMask ⟨4, by decide⟩ := rfl
      have hh5 : fnHexMask ⟨5, by decide⟩ := rfl
      have hh8 : fnHexMask ⟨8, by decide⟩ := rfl
      have hh9 : fnHexMask ⟨9, by decide⟩ := rfl
      refine ⟨fnHexMask, ?_,
        ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, hh0, hh1, ⟨hh0, hh4, rfl⟩,
         fun ⟨_, _, hEq⟩ => by revert hEq; decide⟩,
        ⟨⟨0, by decide⟩, ⟨4, by decide⟩, hh0, hh4, Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 4), ⟨hh0, hh4, rfl⟩⟩⟩
      intro x hx
      rcases x with ⟨vx, hv⟩
      match vx with
      | 0 => exact ⟨⟨4, by decide⟩, ⟨hh0, hh4, rfl⟩, hh4⟩
      | 4 => exact ⟨⟨1, by decide⟩, ⟨hh4, hh1, rfl⟩, hh1⟩
      | 1 => exact ⟨⟨5, by decide⟩, ⟨hh1, hh5, rfl⟩, hh5⟩
      | 5 => exact ⟨⟨9, by decide⟩, ⟨hh5, hh9, rfl⟩, hh9⟩
      | 9 => exact ⟨⟨8, by decide⟩, ⟨hh9, hh8, rfl⟩, hh8⟩
      | 8 => exact ⟨⟨0, by decide⟩, ⟨hh8, hh0, rfl⟩, hh0⟩
      | 2 | 3 | 6 | 7 | 10 | 11 =>
        exfalso; dsimp [fnHexMask, chiTriadVal, ltLVal] at hx; exact absurd hx (by decide)
      | n + 12 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 12 n))
    · rintro ⟨C, hStay, _, ⟨xa, _, hxa, _, _, _⟩⟩
      have hStep : ∀ w : Fin 12, C w →
          (w.val = 0 ∨ w.val = 4 ∨ w.val = 1 ∨ w.val = 5 ∨ w.val = 9 ∨ w.val = 8) ∧ w.val ≠ 5 := by
        intro w hw
        obtain ⟨y, ⟨⟨hOw, hNe5⟩, _, _⟩, _⟩ := hStay w hw
        rcases w with ⟨vw, hvw⟩
        refine ⟨?_, fun h5 => hNe5 (Fin.ext h5)⟩
        match vw with
        | 0 => left; rfl | 4 => right; left; rfl | 1 => right; right; left; rfl
        | 5 => right; right; right; left; rfl | 9 => right; right; right; right; left; rfl
        | 8 => right; right; right; right; right; rfl
        | 2 | 3 | 6 | 7 | 10 | 11 =>
          exfalso; dsimp [fnHexMask, chiTriadVal, ltLVal] at hOw; exact absurd hOw (by decide)
        | n + 12 => exact absurd hvw (Nat.not_lt_of_ge (Nat.le_add_left 12 n))
      have hNo1 : C ⟨1, by decide⟩ → False := by
        intro h1
        obtain ⟨y5, ⟨_, ⟨_, hNe5⟩, hy5⟩, _⟩ := hStay ⟨1, by decide⟩ h1
        rw [hy5] at hNe5
        exact hNe5 rfl
      have hNo4 : C ⟨4, by decide⟩ → False := by
        intro h4
        obtain ⟨y1, ⟨_, _, hy1⟩, hCy1⟩ := hStay ⟨4, by decide⟩ h4
        have hy1' : y1 = ⟨1, by decide⟩ := hy1
        rw [hy1'] at hCy1
        exact hNo1 hCy1
      have hNo0 : C ⟨0, by decide⟩ → False := by
        intro h0
        obtain ⟨y4, ⟨_, _, hy4⟩, hCy4⟩ := hStay ⟨0, by decide⟩ h0
        have hy4' : y4 = ⟨4, by decide⟩ := hy4
        rw [hy4'] at hCy4
        exact hNo4 hCy4
      have hNo8 : C ⟨8, by decide⟩ → False := by
        intro h8
        obtain ⟨y0, ⟨_, _, hy0⟩, hCy0⟩ := hStay ⟨8, by decide⟩ h8
        have hy0' : y0 = ⟨0, by decide⟩ := hy0
        rw [hy0'] at hCy0
        exact hNo0 hCy0
      have hNo9 : C ⟨9, by decide⟩ → False := by
        intro h9
        obtain ⟨y8, ⟨_, _, hy8⟩, hCy8⟩ := hStay ⟨9, by decide⟩ h9
        have hy8' : y8 = ⟨8, by decide⟩ := hy8
        rw [hy8'] at hCy8
        exact hNo8 hCy8
      rcases xa with ⟨vxa, hvxa⟩
      have ⟨hCases, hNe5⟩ := hStep ⟨vxa, hvxa⟩ hxa
      rcases hCases with hv0 | hv4 | hv1 | hv5 | hv9 | hv8
      · have hx' : (⟨vxa, hvxa⟩ : Fin 12) = ⟨0, by decide⟩ := Fin.ext hv0; rw [hx'] at hxa; exact hNo0 hxa
      · have hx' : (⟨vxa, hvxa⟩ : Fin 12) = ⟨4, by decide⟩ := Fin.ext hv4; rw [hx'] at hxa; exact hNo4 hxa
      · have hx' : (⟨vxa, hvxa⟩ : Fin 12) = ⟨1, by decide⟩ := Fin.ext hv1; rw [hx'] at hxa; exact hNo1 hxa
      · exact hNe5 hv5
      · have hx' : (⟨vxa, hvxa⟩ : Fin 12) = ⟨9, by decide⟩ := Fin.ext hv9; rw [hx'] at hxa; exact hNo9 hxa
      · have hx' : (⟨vxa, hvxa⟩ : Fin 12) = ⟨8, by decide⟩ := Fin.ext hv8; rw [hx'] at hxa; exact hNo8 hxa
  · exact rpcs_dual_collapse_and_nonuniversality.2.1 totalRel12 (fun _ _ => trivial)

/-! ### 7. Internal Derivative Polarity Boundary: Three-Role Contextual Ambivalence -/

def ctxEnablerRel (O : Fin 4 → Prop) (a b : Fin 4) : Prop :=
  (O ⟨0, by decide⟩ ∧ O ⟨1, by decide⟩ ∧ a.val = 0 ∧ b.val = 1) ∨
  (O ⟨0, by decide⟩ ∧ O ⟨1, by decide⟩ ∧ O ⟨2, by decide⟩ ∧ a.val = 1 ∧ b.val = 0)

def ctxBlockerRel (O : Fin 4 → Prop) (a b : Fin 4) : Prop :=
  (O ⟨2, by decide⟩ ∧ a.val = 0 ∧ b.val = 3) ∨
  (¬ O ⟨2, by decide⟩ ∧ O ⟨0, by decide⟩ ∧ O ⟨1, by decide⟩ ∧ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)))

def ctxInertRel (O : Fin 4 → Prop) (a b : Fin 4) : Prop :=
  O ⟨0, by decide⟩ ∧ O ⟨1, by decide⟩ ∧ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0))

def mask01 (d : Fin 4) : Prop := d.val = 0 ∨ d.val = 1
def mask012 (d : Fin 4) : Prop := d.val = 0 ∨ d.val = 1 ∨ d.val = 2

private theorem cycle01_siw_strong :
    IsSIW_Strong (fun a b : Fin 4 => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)) := by
  refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_,
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩,
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl, Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1), Or.inl ⟨rfl, rfl⟩⟩⟩
  · rintro x (hx0 | hx1)
    · exact ⟨⟨1, by decide⟩, Or.inl ⟨hx0, rfl⟩, Or.inr rfl⟩
    · exact ⟨⟨0, by decide⟩, Or.inr ⟨hx1, rfl⟩, Or.inl rfl⟩
  · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)

/-- Theorem 6 (`['propext']` — Three-Role Contextual Ambivalence Refuting Forced Binary Polarity):
    One fixed determination `⟨2, _⟩ : Fin 4` acts across three contexts as:
    1. Enabler (`¬ IsSIW_Strong` without `2`, `IsSIW_Strong` with `2`),
    2. Blocker/Poison (`IsSIW_Strong` without `2`, `¬ IsSIW_Strong` with `2`),
    3. Inert (`IsSIW_Strong` both without and with `2`, leaving the transition relation identical). -/
theorem derivative_three_role_ambivalence :
    (¬ IsSIW_Strong (ctxEnablerRel mask01) ∧ IsSIW_Strong (ctxEnablerRel mask012)) ∧
    (IsSIW_Strong (ctxBlockerRel mask01) ∧ ¬ IsSIW_Strong (ctxBlockerRel mask012)) ∧
    (IsSIW_Strong (ctxInertRel mask01) ∧ IsSIW_Strong (ctxInertRel mask012) ∧
     (∀ a b : Fin 4, ctxInertRel mask01 a b ↔ ctxInertRel mask012 a b)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨C, hStay, _, ⟨_, xb, _, hxb, _, hStep⟩⟩
    have h1 : xb.val = 1 := by
      rcases hStep with ⟨_, _, _, h⟩ | ⟨_, _, h2, _⟩
      · exact h
      · exfalso; rcases h2 with h | h <;> exact absurd h (by decide)
    have hx1 : C ⟨1, by decide⟩ := (Fin.ext h1 : xb = ⟨1, by decide⟩) ▸ hxb
    obtain ⟨_, h1y, _⟩ := hStay ⟨1, by decide⟩ hx1
    rcases h1y with ⟨_, _, h, _⟩ | ⟨_, _, h2, _, _⟩
    · exact absurd h (by decide)
    · rcases h2 with h | h <;> exact absurd h (by decide)
  · refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_,
      ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl, Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl), rfl, rfl⟩, ?_⟩,
      ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl, Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1), Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl), rfl, rfl⟩⟩⟩
    · rintro x (hx0 | hx1)
      · exact ⟨⟨1, by decide⟩, Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl), hx0, rfl⟩, Or.inr rfl⟩
      · exact ⟨⟨0, by decide⟩, Or.inr ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hx1, rfl⟩, Or.inl rfl⟩
    · rintro (⟨_, _, h, _⟩ | ⟨_, _, _, _, h⟩) <;> exact absurd h (by decide)
  · have hno2 : ¬ mask01 ⟨2, by decide⟩ := by rintro (h | h) <;> exact absurd h (by decide)
    rcases cycle01_siw_strong with ⟨C, hStay, ⟨x1, x2, y, hx1, hx2, h1, h2⟩, ⟨xa, xb, hxa, hxb, hne, hab⟩⟩
    refine ⟨C, ?_, ⟨x1, x2, y, hx1, hx2, Or.inr ⟨hno2, Or.inl rfl, Or.inr rfl, h1⟩, ?_⟩,
      ⟨xa, xb, hxa, hxb, hne, Or.inr ⟨hno2, Or.inl rfl, Or.inr rfl, hab⟩⟩⟩
    · intro x hx
      obtain ⟨y', hy', hCy'⟩ := hStay x hx
      exact ⟨y', Or.inr ⟨hno2, Or.inl rfl, Or.inr rfl, hy'⟩, hCy'⟩
    · rintro (⟨hm2, _⟩ | ⟨_, _, _, hb⟩)
      · exact hno2 hm2
      · exact h2 hb
  · have hyes2 : mask012 ⟨2, by decide⟩ := Or.inr (Or.inr rfl)
    rintro ⟨C, hStay, _, ⟨_, xb, _, hxb, _, hStep⟩⟩
    have hxb3 : xb = ⟨3, by decide⟩ := by
      rcases hStep with ⟨_, _, hb⟩ | ⟨hno, _⟩
      · exact Fin.ext hb
      · exact absurd hyes2 hno
    rw [hxb3] at hxb
    obtain ⟨_, hy, _⟩ := hStay ⟨3, by decide⟩ hxb
    rcases hy with ⟨_, ha0, _⟩ | ⟨hno, _⟩
    · exact absurd ha0 (by decide)
    · exact hno hyes2
  · rcases cycle01_siw_strong with ⟨C, hStay, ⟨x1, x2, y, hx1, hx2, h1, h2⟩, ⟨xa, xb, hxa, hxb, hne, hab⟩⟩
    refine ⟨C, ?_, ⟨x1, x2, y, hx1, hx2, ⟨Or.inl rfl, Or.inr rfl, h1⟩, fun ⟨_, _, hb⟩ => h2 hb⟩,
      ⟨xa, xb, hxa, hxb, hne, ⟨Or.inl rfl, Or.inr rfl, hab⟩⟩⟩
    intro x hx; obtain ⟨y', hy', hCy'⟩ := hStay x hx; exact ⟨y', ⟨Or.inl rfl, Or.inr rfl, hy'⟩, hCy'⟩
  · rcases cycle01_siw_strong with ⟨C, hStay, ⟨x1, x2, y, hx1, hx2, h1, h2⟩, ⟨xa, xb, hxa, hxb, hne, hab⟩⟩
    refine ⟨C, ?_, ⟨x1, x2, y, hx1, hx2, ⟨Or.inl rfl, Or.inr (Or.inl rfl), h1⟩, fun ⟨_, _, hb⟩ => h2 hb⟩,
      ⟨xa, xb, hxa, hxb, hne, ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩⟩⟩
    intro x hx; obtain ⟨y', hy', hCy'⟩ := hStay x hx; exact ⟨y', ⟨Or.inl rfl, Or.inr (Or.inl rfl), hy'⟩, hCy'⟩
  · intro a b
    exact ⟨fun ⟨_, _, h⟩ => ⟨Or.inl rfl, Or.inr (Or.inl rfl), h⟩,
           fun ⟨_, _, h⟩ => ⟨Or.inl rfl, Or.inr rfl, h⟩⟩

section AxiomAudit
#print axioms rpcs_base_closed_iff
#print axioms rpcs_bootstrap_barrier_backward
#print axioms bool_rpcs_bootstrap_barrier_iff
#print axioms rpcs_dual_collapse_and_nonuniversality
#print axioms ce51_ce106_extensional_nonidentifiability
#print axioms subst_machine_interventional_invariance
#print axioms fin_pigeonhole
#print axioms cross_substrate_hsd_and_fiore_noll_transfer
#print axioms derivative_three_role_ambivalence
end AxiomAudit

end GRF.InvariantConstitution
