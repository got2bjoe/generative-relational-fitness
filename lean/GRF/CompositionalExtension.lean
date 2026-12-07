/-
  GRF/CompositionalExtension.lean

  Phase O1 — Atemporal Compositional Extension Benchmarks (Extending Phase H).

  Formalizes strictly atemporal (non-chronological) multi-copy and cross-copy
  compositional extension laws:
    1. `o1_copy_extension_threshold_lower_bound` (`0` axioms):
       If setting count `m ≤ k + 1`, an injective cover `Fin m → Fin (k + 1)`
       covers all `m` settings inside a single `(k + 1)`-copy joint tuple
       (`m_crit(k) ≥ k + 2`, Phase H3 analytic lower bound).
    2. `o1_bfw_single_copy_consistent` (`0` axioms):
       The causally non-separable 3-party Baumeler–Feix–Wolf (`bfw`) deterministic
       process satisfies unique fixed-point consistency across ALL `2^6 = 64`
       single-copy local 1-bit interventions.
    3. `o1_bfw_cross_copy_grandfather_paradox` & `o1_bfw_cross_copy_bootstrap_paradox`
       (`0` axioms): Under parallel self-composition `bfw ⊗ bfw` with local
       joint cross-talk (`swap, swap, swap_not` and `swap, swap_not, not_both_swap`),
       `bfw` suffers both `0`-fixed-point (Grandfather) and `2`-fixed-point
       (Bootstrap) paradoxes — proving single-copy consistency is strictly
       weaker than parallel cross-copy extension (Phase H4).
    4. `o1_fixed_dag_survives_all_cross_talk` (`0` axioms):
       By contrast, ANY pair of acyclic topological DAG processes (`1 → 2 → 3`)
       preserves a unique fixed point under ALL joint cross-talk interventions.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.CompositionalExtension

/-- O1.1 (Copy-Extension Threshold Lower Bound, 0 axioms):
    Whenever `m ≤ k + 1`, the identity embedding maps all `m` measurement
    settings injectively into a single `(k + 1)`-tuple (`m_crit(k) ≥ k + 2`). -/
theorem o1_copy_extension_threshold_lower_bound (k m : Nat) (hm : m ≤ k + 1) :
    ∃ f : Fin m → Fin (k + 1), ∀ i j : Fin m, f i = f j → i = j := by
  refine ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩, ?_⟩
  intro i j hij
  have hval : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ : Fin (k + 1)).val =
      (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin (k + 1)).val := congrArg Fin.val hij
  exact Fin.ext hval

/-- 3-party Baumeler–Feix–Wolf (2014) deterministic process `bfw : Bool^3 → Bool^3`. -/
def bfw (o₁ o₂ o₃ : Bool) : Bool × Bool × Bool :=
  ((!o₂) && o₃, (!o₃) && o₁, (!o₁) && o₂)

/-- Apply a 1-bit deterministic local intervention encoded by `(b0, b1)`. -/
def applyBit (b0 b1 x : Bool) : Bool :=
  if x then b1 else b0

/-- Fixed-point test on one copy of `bfw` under 3 local 1-bit interventions. -/
def bfwSingleFP (f10 f11 f20 f21 f30 f31 i1 i2 i3 : Bool) : Bool :=
  bfw (applyBit f10 f11 i1) (applyBit f20 f21 i2) (applyBit f30 f31 i3) == (i1, i2, i3)

private def count8 (p : Bool → Bool → Bool → Bool) : Nat :=
  (if p false false false then 1 else 0) +
  (if p false false true  then 1 else 0) +
  (if p false true  false then 1 else 0) +
  (if p false true  true  then 1 else 0) +
  (if p true  false false then 1 else 0) +
  (if p true  false true  then 1 else 0) +
  (if p true  true  false then 1 else 0) +
  (if p true  true  true  then 1 else 0)

private def allBool1 (p : Bool → Bool) : Bool :=
  p false && p true

private theorem allBool1_spec {p : Bool → Bool} (h : allBool1 p = true) :
    ∀ b : Bool, p b = true := by
  intro b
  dsimp [allBool1] at h
  cases hf : p false <;> cases ht : p true <;> rw [hf, ht] at h
  · cases h
  · cases h
  · cases h
  · cases b <;> first | exact hf | exact ht

private def allBool6 (q : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  allBool1 fun a => allBool1 fun b => allBool1 fun c =>
    allBool1 fun d => allBool1 fun e => allBool1 fun f => q a b c d e f

private theorem allBool6_spec (q : Bool → Bool → Bool → Bool → Bool → Bool → Bool) :
    allBool6 q = true → ∀ a b c d e f, q a b c d e f = true :=
  fun h a b c d e f =>
    allBool1_spec (allBool1_spec (allBool1_spec (allBool1_spec (allBool1_spec (allBool1_spec h a) b) c) d) e) f

/-- O1.2a (BFW Single-Copy Consistency, 0 axioms):
    Across ALL `2^6 = 64` deterministic 1-bit local intervention triples, `bfw`
    possesses **exactly `1`** fixed point per intervention triple. -/
theorem o1_bfw_single_copy_consistent :
    ∀ f10 f11 f20 f21 f30 f31 : Bool,
      count8 (bfwSingleFP f10 f11 f20 f21 f30 f31) = 1 := by
  have hall : allBool6 (fun f10 f11 f20 f21 f30 f31 =>
      count8 (bfwSingleFP f10 f11 f20 f21 f30 f31) == 1) = true := by
    decide
  intro f10 f11 f20 f21 f30 f31
  exact Nat.eq_of_beq_eq_true (allBool6_spec _ hall f10 f11 f20 f21 f30 f31)

/-- Standard 2-copy joint cross-talk maps used in Phase H4 (`swap`, `swap_not`, `not_both_swap`). -/
def ctSwap (a b : Bool) : Bool × Bool := (b, a)
def ctSwapNot (a b : Bool) : Bool × Bool := (!b, a)
def ctNotBothSwap (a b : Bool) : Bool × Bool := (!b, !a)

/-- Two-copy parallel composition `bfw ⊗ bfw` fixed-point predicate under cross-talk `(F1, F2, F3)`. -/
def bfwTwoCopyFP
    (F1 F2 F3 : Bool → Bool → Bool × Bool)
    (i1A i2A i3A i1B i2B i3B : Bool) : Bool :=
  let (o1A, o1B) := F1 i1A i1B
  let (o2A, o2B) := F2 i2A i2B
  let (o3A, o3B) := F3 i3A i3B
  (bfw o1A o2A o3A == (i1A, i2A, i3A)) && (bfw o1B o2B o3B == (i1B, i2B, i3B))

/-- O1.2b (Parallel Cross-Copy Grandfather Paradox on BFW, 0 axioms):
    Under joint local interventions `(ctSwap, ctSwap, ctSwapNot)`, `bfw ⊗ bfw`
    has **zero** fixed points across all `2^6 = 64` global configurations. -/
theorem o1_bfw_cross_copy_grandfather_paradox :
    ∀ i1A i2A i3A i1B i2B i3B : Bool,
      bfwTwoCopyFP ctSwap ctSwap ctSwapNot i1A i2A i3A i1B i2B i3B = false := by
  intro i1A i2A i3A i1B i2B i3B
  revert i1A i2A i3A i1B i2B i3B
  decide

/-- O1.2c (Parallel Cross-Copy Bootstrap Paradox on BFW, 0 axioms):
    Under `(ctSwap, ctSwapNot, ctNotBothSwap)`, `bfw ⊗ bfw` admits at least two
    **distinct** fixed points, violating unique consistency. -/
theorem o1_bfw_cross_copy_bootstrap_paradox :
    let p₁ := (false, false, false, true, false, false)
    let p₂ := (false, false, true, false, false, false)
    p₁ ≠ p₂ ∧
    bfwTwoCopyFP ctSwap ctSwapNot ctNotBothSwap false false false true false false = true ∧
    bfwTwoCopyFP ctSwap ctSwapNot ctNotBothSwap false false true false false false = true := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  exact Bool.noConfusion (congrArg (fun t => t.2.2.1) h)

/-- Acyclic 3-party DAG fixed-point predicate `(1 → 2 → 3)` on two parallel copies. -/
def dagTwoCopyFixedPt
    (c1A c1B : Bool) (g2A g2B : Bool → Bool) (g3A g3B : Bool → Bool → Bool)
    (F1 F2 F3 : Bool → Bool → Bool × Bool)
    (i1A i2A i3A i1B i2B i3B : Bool) : Prop :=
  let (o1A, o1B) := F1 i1A i1B
  let (o2A, o2B) := F2 i2A i2B
  let (o3A, o3B) := F3 i3A i3B
  let _ := (o3A, o3B)
  (c1A, g2A o1A, g3A o1A o2A) = (i1A, i2A, i3A) ∧
  (c1B, g2B o1B, g3B o1B o2B) = (i1B, i2B, i3B)

/-- O1.3 (Fixed Acyclic Order Rigidity Under Arbitrary Cross-Talk, 0 axioms):
    ANY pair of acyclic DAG processes `(1 → 2 → 3)` retains a **unique** fixed
    point under ALL arbitrary 2-copy cross-talk maps `F1, F2, F3`. -/
theorem o1_fixed_dag_survives_all_cross_talk
    (c1A c1B : Bool) (g2A g2B : Bool → Bool) (g3A g3B : Bool → Bool → Bool)
    (F1 F2 F3 : Bool → Bool → Bool × Bool) :
    ∃ i1A i2A i3A i1B i2B i3B : Bool,
      dagTwoCopyFixedPt c1A c1B g2A g2B g3A g3B F1 F2 F3 i1A i2A i3A i1B i2B i3B ∧
      ∀ j1A j2A j3A j1B j2B j3B : Bool,
        dagTwoCopyFixedPt c1A c1B g2A g2B g3A g3B F1 F2 F3 j1A j2A j3A j1B j2B j3B →
        (j1A, j2A, j3A, j1B, j2B, j3B) = (i1A, i2A, i3A, i1B, i2B, i3B) := by
  let o1 := F1 c1A c1B
  let i2A := g2A o1.1
  let i2B := g2B o1.2
  let o2 := F2 i2A i2B
  let i3A := g3A o1.1 o2.1
  let i3B := g3B o1.2 o2.2
  refine ⟨c1A, i2A, i3A, c1B, i2B, i3B, ⟨rfl, rfl⟩, ?_⟩
  intro j1A j2A j3A j1B j2B j3B ⟨hA, hB⟩
  have hj1A : j1A = c1A := (congrArg Prod.fst hA).symm
  have hj1B : j1B = c1B := (congrArg Prod.fst hB).symm
  subst hj1A
  subst hj1B
  have hj2A : j2A = i2A := (congrArg (fun t => t.2.1) hA).symm
  have hj2B : j2B = i2B := (congrArg (fun t => t.2.1) hB).symm
  subst hj2A
  subst hj2B
  have hj3A : j3A = i3A := (congrArg (fun t => t.2.2) hA).symm
  have hj3B : j3B = i3B := (congrArg (fun t => t.2.2) hB).symm
  subst hj3A
  subst hj3B
  rfl

end GRF.CompositionalExtension
