/-
  GRF/ArbitraryCarrierGeneralizations.lean

  Cycle-2 Consolidation — Polymorphic Arbitrary-Carrier Generalizations of E2, F2, and D2.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - GRF `E2InternalPolarityAndGenerativeInnocence` (Phase E2)
    - GRF `F2WisdomIndividuationAndNovelty` (Phase F2)
    - GRF `D2AppliedWisdomAndMoralParticipation` (Phase D2)
    - GRF `FormalHardening` (`IsSIW_Strong`)

  Scope: Upgrades key finite-witness results from Phases E2, F2, and D2 to universal,
  polymorphic theorems over arbitrary carriers `{... : Type}` with zero finiteness
  assumptions and zero `Classical.choice`:
    1. `e2_gen_no_context_free_binary_classifier`: Universal context-dependence obstruction.
    2. `e2_gen_counterfactual_necessity_antitone`: Universal antitonicity of counterfactual necessity.
    3. `f2_gen_pointwise_preorder_and_incomparability`: Universal multi-clause preorder & incomparability.
    4. `f2_gen_surjective_fiber_lifting_preserves_siw_strong`: Universal fiber-lifting preservation of `IsSIW_Strong`.
    5. `d2_gen_additive_scalar_masks_arbitrary_participant_harm`: Universal masking theorem over any `[DecidableEq I]` participant set.
    6. `d2_gen_anti_self_certification_universal`: Universal anti-self-certification over any agent type.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening

namespace GRF.ArbitraryCarrierGeneralizations

open GRF.FormalHardening

/-- Theorem 1 (Arbitrary-Carrier E2): Whenever a single element `e` takes different polarity
    orientations in two contexts `c1` and `c2`, NO context-free classifier `f : E → Bool`
    can agree with `pol` everywhere. -/
theorem e2_gen_no_context_free_binary_classifier {Ctx E : Type}
    (pol : Ctx → E → Bool) (c1 c2 : Ctx) (e : E)
    (hDiff : pol c1 e ≠ pol c2 e) :
    ¬ ∃ f : E → Bool, ∀ c x, f x = pol c x := by
  rintro ⟨f, hf⟩
  exact hDiff ((hf c1 e).symm.trans (hf c2 e))

/-- Theorem 2 (Arbitrary-Carrier E2): Counterfactual necessity over viable alternatives is
    universally antitone — shrinking the alternative set preserves (never weakens) necessity. -/
theorem e2_gen_counterfactual_necessity_antitone {Alt : Type}
    (Viable Uses : Alt → Prop) (A1 A2 : Alt → Prop)
    (hSub : ∀ a, A1 a → A2 a)
    (hNec : ∀ a, A2 a → Viable a → Uses a) :
    ∀ a, A1 a → Viable a → Uses a :=
  fun a hA1 hV => hNec a (hSub a hA1) hV

/-- Theorem 3 (Arbitrary-Carrier F2): Any indexed family of preorders induces a pointwise
    preorder (`∀ i, le i x y`), and a pair of witnessing indices pointing in opposite
    directions forces mutual non-dominance (incomparability). -/
theorem f2_gen_pointwise_preorder_and_incomparability {Idx α : Type}
    (le : Idx → α → α → Prop)
    (hRefl : ∀ i x, le i x x)
    (hTrans : ∀ i x y z, le i x y → le i y z → le i x z) :
    let ple : α → α → Prop := fun x y => ∀ i, le i x y
    (∀ x, ple x x) ∧
    (∀ x y z, ple x y → ple y z → ple x z) ∧
    (∀ x y i1 i2, ¬ le i1 x y → ¬ le i2 y x → ¬ ple x y ∧ ¬ ple y x) := by
  refine ⟨fun x i => hRefl i x, fun x y z hxy hyz i => hTrans i x y z (hxy i) (hyz i), ?_⟩
  intro x y i1 i2 h1 h2
  exact ⟨fun h => h1 (h i1), fun h => h2 (h i2)⟩

/-- Theorem 4 (Arbitrary-Carrier F2): Surjective relation-reflecting fiber lifting preserves
    `IsSIW_Strong` across arbitrary carriers whenever the non-trivial transition step is not
    collapsed onto a self-loop. -/
theorem f2_gen_surjective_fiber_lifting_preserves_siw_strong {S1 S2 : Type}
    (R1 : S1 → S1 → Prop) (R2 : S2 → S2 → Prop) (q : S1 → S2)
    (_hSurj : ∀ s2, ∃ s1, q s1 = s2)
    (hRel : ∀ x y, R1 x y ↔ R2 (q x) (q y))
    (hNonCollapse : ∀ x y, R1 x y → x ≠ y → q x ≠ q y)
    (hSIW : IsSIW_Strong R1) :
    IsSIW_Strong R2 := by
  rcases hSIW with ⟨Core1, hCont, ⟨x1, x2, y, hx1, hx2, hR1, hNotR1⟩, ⟨xa, xb, hxa, hxb, hNe, hRab⟩⟩
  refine ⟨fun s2 => ∃ s1, Core1 s1 ∧ q s1 = s2, ?_, ?_, ?_⟩
  · rintro s2 ⟨s1, hs1, rfl⟩
    obtain ⟨t1, hRt1, hCt1⟩ := hCont s1 hs1
    exact ⟨q t1, (hRel s1 t1).mp hRt1, t1, hCt1, rfl⟩
  · exact ⟨q x1, q x2, q y, ⟨x1, hx1, rfl⟩, ⟨x2, hx2, rfl⟩,
      (hRel x1 y).mp hR1, fun hR2 => hNotR1 ((hRel x2 y).mpr hR2)⟩
  · exact ⟨q xa, q xb, ⟨xa, hxa, rfl⟩, ⟨xb, hxb, rfl⟩,
      hNonCollapse xa xb hRab hNe, (hRel xa xb).mp hRab⟩

/-- Unit basis vector on an arbitrary `[DecidableEq I]` participant type. -/
def unitVec {I : Type} [DecidableEq I] (k : I) : I → Int :=
  fun x => if x = k then 1 else 0

/-- Constructive `Nat` scalar multiplication on integer vectors. -/
def scaleNat {I : Type} (n : Nat) (f : I → Int) : I → Int :=
  fun x => (n : Int) * f x

private theorem agg_zero {I : Type} (agg : (I → Int) → Int)
    (hAdd : ∀ u w, agg (fun k => u k + w k) = agg u + agg w) :
    agg (fun _ => 0) = 0 := by
  have h := hAdd (fun _ => 0) (fun _ => 0)
  have heq : (fun k : I => (0 : Int) + 0) = (fun _ => 0) := by funext _; rfl
  rw [heq] at h
  omega

private theorem agg_neg {I : Type} (agg : (I → Int) → Int)
    (hAdd : ∀ u w, agg (fun k => u k + w k) = agg u + agg w) (f : I → Int) :
    agg (fun k => -f k) = -agg f := by
  have h0 := agg_zero agg hAdd
  have h := hAdd f (fun k => -f k)
  have heq : (fun k => f k + -f k) = (fun _ => 0) := by
    funext k; omega
  rw [heq, h0] at h
  omega

private theorem agg_scaleNat {I : Type} (agg : (I → Int) → Int)
    (hAdd : ∀ u w, agg (fun k => u k + w k) = agg u + agg w)
    (n : Nat) (f : I → Int) :
    agg (scaleNat n f) = (n : Int) * agg f := by
  induction n with
  | zero =>
    unfold scaleNat
    have heq : (fun x : I => ((0 : Nat) : Int) * f x) = (fun _ => 0) := by
      funext x; simp
    rw [heq, agg_zero agg hAdd]
    simp
  | succ k ih =>
    unfold scaleNat at ih ⊢
    have heq : (fun x : I => ((k + 1 : Nat) : Int) * f x) =
        (fun x => ((k : Nat) : Int) * f x + f x) := by
      funext x
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
    rw [heq, hAdd, ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

/-- Theorem 5 (Arbitrary-Carrier D2): Any additive aggregator that assigns strictly positive
    weight to every individual unit coordinate can mask an arbitrarily severe harm `h < 0` on
    any participant `i` by adding a finite compensating gain `M` on any distinct participant `j`. -/
theorem d2_gen_additive_scalar_masks_arbitrary_participant_harm {I : Type} [DecidableEq I]
    (agg : (I → Int) → Int)
    (hAdd : ∀ u w, agg (fun k => u k + w k) = agg u + agg w)
    (hPos : ∀ k : I, 0 < agg (unitVec k))
    (i j : I) (hne : i ≠ j) (h : Int) (hh : h < 0) :
    ∃ v : I → Int, v i = h ∧ v i < 0 ∧ 0 ≤ agg v := by
  let negUnitI : I → Int := fun k => -(unitVec i k)
  let M : Nat := h.natAbs * (agg (unitVec i)).toNat
  let v : I → Int := fun k => scaleNat h.natAbs negUnitI k + scaleNat M (unitVec j) k
  refine ⟨v, ?_, ?_, ?_⟩
  · simp only [v, scaleNat, negUnitI, unitVec, ↓reduceIte, hne, Int.mul_zero, Int.add_zero]
    omega
  · simp only [v, scaleNat, negUnitI, unitVec, ↓reduceIte, hne, Int.mul_zero, Int.add_zero]
    omega
  · rw [hAdd, agg_scaleNat agg hAdd, agg_scaleNat agg hAdd, agg_neg agg hAdd]
    have hpi : 0 < agg (unitVec i) := hPos i
    have hpj : 0 < agg (unitVec j) := hPos j
    have htoNat : ((agg (unitVec i)).toNat : Int) = agg (unitVec i) := by omega
    have hMcast : (M : Int) = (h.natAbs : Int) * agg (unitVec i) := by
      unfold M
      rw [Int.natCast_mul, htoNat]
    rw [hMcast]
    have hge1 : (1 : Int) ≤ agg (unitVec j) := by omega
    have hnn : (0 : Int) ≤ (h.natAbs : Int) * agg (unitVec i) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
    have hmul : (h.natAbs : Int) * agg (unitVec i) * 1 ≤
        (h.natAbs : Int) * agg (unitVec i) * agg (unitVec j) :=
      Int.mul_le_mul_of_nonneg_left hge1 hnn
    rw [Int.mul_one] at hmul
    rw [Int.mul_neg]
    omega

/-- Theorem 6 (Arbitrary-Carrier D2): Universal anti-self-certification over any agent type. -/
theorem d2_gen_anti_self_certification_universal {Agent : Type}
    (Approved : Agent → Agent → Prop)
    (hIndep : ∀ a cert, Approved a cert → cert ≠ a) :
    ∀ a, ¬ Approved a a :=
  fun a hApp => hIndep a a hApp rfl

end GRF.ArbitraryCarrierGeneralizations
