/-
  GRF/CounterexampleAudit.lean

  Counterexample-driven formal audit modeled on Google DeepMind's Formal Papers:
  Instead of only proving existing claims, we preserve over-broad or under-specified
  formulations verbatim as named `Prop`s, prove their formal negation via explicit
  kernel-checked counterexamples, and state the exact corrected theorems:

    CE1: Unqualified `K2.1` minimal-support hitting-set duality FAILS on infinite
         graphs (`V = Nat`), proving why finiteness / well-foundedness is required.
    CE2: Unqualified `K1.1` factorization FAILS for non-surjective maps (`X = Empty`),
         exposing exact `IsSurjective` (classical) vs. `Quot` (choice-free) dichotomy.
    CE3: Weak (value-only) congruence is INSUFFICIENT for partial compounding (`L2.1`),
         establishing necessity of Strong Partial Congruence `(C1)+(C2)`.
    CE4: Forward-only bisimulation COLLAPSES the unlabeled `Fin 6` role graph (`L3.1`),
         proving bidirectional (`out` AND `in`) co-participation is necessary.
    CE5: One-sided retraction (`g (f x) = x`) fails dual predicate symmetry (`K4.1`),
         fixing `bi_interpretability_symmetric` into exact two-sided bijection symmetry.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FiberFactorization
import GRF.RedundantSupports
import GRF.OpenHierarchyAndLimits
import GRF.InformationalOrganization

namespace GRF.CounterexampleAudit

open GRF.FiberFactorization
open GRF.RedundantSupports
open GRF.OpenHierarchyAndLimits
open GRF.InformationalOrganization

/-! ### CE1: Infinite-Graph Refutation of Unqualified `K2.1` Minimal-Support Duality -/

/-- Original over-broad proposition: Every coherent enabling system that admits some
    maintenance-closed support `K` must admit a `⊆`-minimal closed support (and hitting
    every minimal support implies collapse). -/
def OriginalOverbroadK2Claim : Prop :=
  ∀ (V : Type) (sys : EnablingSystem V),
    (∃ K, MaintenanceClosed sys K) → ∃ K, MinimalSupport sys K

/-- Counterexample network on `V = Nat`:
    `target = {0}`, `0` is maintained by any `n ≥ 1`, and each `n ≥ 1` is maintained
    by `n + 1` (infinite descending chain of open supports `{0} ∪ [m, ∞)`). -/
def infSys : EnablingSystem Nat where
  target u := u = 0
  edges src dst := (dst = 0 ∧ 1 ≤ src) ∨ (1 ≤ dst ∧ src = dst + 1)

theorem infSys_whole_carrier_closed :
    MaintenanceClosed infSys (fun _ => True) := by
  refine ⟨fun _ _ => trivial, ?_⟩
  intro u _
  cases u with
  | zero => exact ⟨1, trivial, Or.inl ⟨rfl, Nat.le_refl 1⟩⟩
  | succ k => exact ⟨k + 2, trivial, Or.inr ⟨Nat.succ_pos k, rfl⟩⟩

private theorem infSys_closed_tail (K : Nat → Prop) (hK : MaintenanceClosed infSys K) :
    ∀ n : Nat, K n → 1 ≤ n → ∀ m : Nat, n ≤ m → K m := by
  intro n hn hn1 m hm
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  subst hd
  induction d with
  | zero => exact hn
  | succ d ih =>
    have hkd : 1 ≤ n + d := by omega
    have hKnd : K (n + d) := ih (by omega)
    obtain ⟨src, hKsrc, hed⟩ := hK.2 (n + d) hKnd
    cases hed with
    | inl h0 => omega
    | inr hstep =>
      have hsrc_eq2 : n + (d + 1) = src := by omega
      rw [hsrc_eq2]
      exact hKsrc

/-- Formal refutation `¬ OriginalOverbroadK2Claim` (**0 axioms**):
    On `infSys`, `S0 = {0}` has a coherent closed support (`fun _ => True`), yet ZERO
    minimal closed supports exist, AND empty deletion `fun _ => False` is vacuously a
    hitting set of all minimal supports! -/
theorem ce1_infinite_enabling_no_minimal_support :
    ¬ OriginalOverbroadK2Claim ∧
    IsHittingSet infSys (fun _ => False) := by
  have noMin : ∀ K, ¬ MinimalSupport infSys K := by
    intro K ⟨hK, hMin⟩
    have hK0 : K 0 := hK.1 0 rfl
    obtain ⟨m, hKm, hed0⟩ := hK.2 0 hK0
    have hm1 : 1 ≤ m := by
      cases hed0 with
      | inl h => exact h.2
      | inr h => omega
    have hTail : ∀ j, m ≤ j → K j := infSys_closed_tail K hK m hKm hm1
    let K' : Nat → Prop := fun u => u = 0 ∨ m + 1 ≤ u
    have hK'closed : MaintenanceClosed infSys K' := by
      refine ⟨fun u hu => Or.inl hu, ?_⟩
      intro u hu
      cases hu with
      | inl hu0 =>
        subst hu0
        exact ⟨m + 1, Or.inr (Nat.le_refl _), Or.inl ⟨rfl, by omega⟩⟩
      | inr hum =>
        exact ⟨u + 1, Or.inr (by omega), Or.inr ⟨by omega, rfl⟩⟩
    have hsub : ∀ u, K' u → K u := by
      intro u hu
      cases hu with
      | inl hu0 => subst hu0; exact hK0
      | inr hum => exact hTail u (by omega)
    have hKm_in_K' : K' m := hMin K' hK'closed hsub m hKm
    cases hKm_in_K' with
    | inl hm0 => omega
    | inr hmm1 => omega
  refine ⟨?_, ?_⟩
  · intro hOrig
    obtain ⟨K, hMinK⟩ := hOrig Nat infSys ⟨fun _ => True, infSys_whole_carrier_closed⟩
    exact noMin K hMinK
  · intro K hMinK
    exact False.elim (noMin K hMinK)

/-! ### CE2: Non-Surjective Refutation of Unqualified `K1.1` Factorization -/

/-- Original unqualified claim: fiber-constancy alone suffices for `w` to factor through `Q`. -/
def OriginalUnqualifiedK1Claim : Prop :=
  ∀ (X Q V : Type) (q : X → Q) (w : X → V),
    (∀ x y : X, q x = q y → w x = w y) →
    ∃ wHat : Q → V, ∀ x : X, w x = wHat (q x)

/-- Formal refutation `¬ OriginalUnqualifiedK1Claim` (**0 axioms**):
    `X = Empty`, `Q = Unit`, `V = Empty`, `q = Empty.elim`, `w = id`.
    Fiber-constancy holds vacuously, yet no map `Unit → Empty` exists!
    Corrected by `fiber_factorization_quot` (`Quot` needs neither surjectivity nor choice)
    and `fiber_factorization_surjective` (needs `IsSurjective q` + `Classical.choice`). -/
theorem ce2_nonsurjective_factorization_fails :
    ¬ OriginalUnqualifiedK1Claim := by
  intro hOrig
  obtain ⟨wHat, _⟩ :=
    hOrig Empty Unit Empty Empty.elim id (fun x _ _ => Empty.elim x)
  exact Empty.elim (wHat ())

/-! ### CE3: Weak-Congruence Refutation of Naïve Partial Compounding (Manuscript §5 / L2.1) -/

/-- Value-only partial congruence (omitting `(C1)` domain compatibility). -/
def WeakPartialCompat {X : Type u} {Q : Type v} (q : X → Q) (op : X → X → Option X) : Prop :=
  ∀ x x' y y' : X, q x = q x' → q y = q y' →
    ∀ z z' : X, op x y = some z → op x' y' = some z' → q z = q z'

def OriginalWeakCompoundingClaim : Prop :=
  ∀ (X Q : Type) (q : X → Q) (op : X → X → Option X),
    WeakPartialCompat q op →
    ∃ hatOp : Q → Q → Option Q,
      ∀ x y : X, hatOp (q x) (q y) = (op x y).map q

/-- Formal refutation `¬ OriginalWeakCompoundingClaim` (**0 axioms**):
    `partialBreakOp` (`compXor` undefined for left operand `(true, true)`) satisfies
    `WeakPartialCompat xorPair partialBreakOp` everywhere, yet admits NO quotient
    operation `hatOp` because `xorPair (false, false) = xorPair (true, true) = false`
    while one is `some` and the other is `none`.
    Corrected by Strong Partial Congruence `l2_strong_partial_congruence_quot`. -/
theorem ce3_weak_partial_congruence_insufficient :
    WeakPartialCompat xorPair partialBreakOp ∧
    ¬ OriginalWeakCompoundingClaim := by
  have hweak : WeakPartialCompat xorPair partialBreakOp := by
    intro x x' y y' hx hy z z' hz hz'
    have extract : ∀ a b c : Bool × Bool, partialBreakOp a b = some c → compXor a b = c := by
      intro a b c hab
      dsimp [partialBreakOp] at hab
      split at hab
      · cases hab
      · exact Option.some.inj hab
    have e1 := extract x y z hz
    have e2 := extract x' y' z' hz'
    subst e1; subst e2
    rw [l1_xor_pair_hom x y, l1_xor_pair_hom x' y', hx, hy]
  refine ⟨hweak, ?_⟩
  intro hOrig
  obtain ⟨hatOp, hfac⟩ := hOrig (Bool × Bool) Bool xorPair partialBreakOp hweak
  have h1 := hfac (false, false) (false, true)
  have h2 := hfac (true, true) (false, true)
  have hq : xorPair (false, false) = xorPair (true, true) := rfl
  rw [hq] at h1
  rw [h1] at h2
  revert h2
  decide

/-! ### CE4: Forward-Only Refutation of `L3.1` Role Constitution on Unlabeled `Fin 6` -/

def forwardBisimStep6 (R : Fin 6 → Fin 6 → Bool) (u v : Fin 6) : Bool :=
  let outMatchUV := Fin.foldl 6 (fun ok u1 => ok && (!edge6 u u1 ||
    Fin.foldl 6 (fun hit v1 => hit || (edge6 v v1 && R u1 v1)) false)) true
  let outMatchVU := Fin.foldl 6 (fun ok v1 => ok && (!edge6 v v1 ||
    Fin.foldl 6 (fun hit u1 => hit || (edge6 u u1 && R u1 v1)) false)) true
  outMatchUV && outMatchVU

/-- Formal counterexample (**0 axioms**): Forward-only bisimulation collapses ALL `6`
    vertices of `edge6` into `1` undifferentiated class, proving bidirectional (`out` AND `in`)
    co-participation is strictly necessary in `l3_unlabeled_fin6_fixed_point`. -/
theorem ce4_forward_only_bisimulation_collapses :
    ∀ u v : Fin 6, forwardBisimStep6 topRel6 u v = true := by
  decide

/-! ### CE5: One-Sided Retraction Refutation of `bi_interpretability_symmetric` (`K4.1`) -/

/-- Original diagnostic check: `bi_interpretability_symmetric` omitted `_hfg` (`f (g y) = y`),
    leaving target-side quantification unguarded when `f` is merely split-injective. -/
def OneSidedDualSymmetryClaim : Prop :=
  ∀ (X Y : Type) (f : X → Y) (g : Y → X),
    (∀ x, g (f x) = x) →
    ∀ Q : Y → Prop, (∀ y, Q y) ↔ (∀ x, Q (f x))

/-- Formal refutation `¬ OneSidedDualSymmetryClaim` (**0 axioms**):
    For `f : Bool → Fin 3` (`false ↦ 0, true ↦ 1`) and `g : Fin 3 → Bool` (`0 ↦ false, _ ↦ true`),
    `g (f x) = x` holds identically, yet `Q y := y.val < 2` holds everywhere on `f Bool`
    while failing at `y = 2`. -/
theorem ce5_one_sided_retraction_breaks_dual_symmetry :
    ¬ OneSidedDualSymmetryClaim := by
  intro hOrig
  let f : Bool → Fin 3 := fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let g : Fin 3 → Bool := fun y => decide (y.val ≠ 0)
  have hgf : ∀ x, g (f x) = x := by decide
  let Q : Fin 3 → Prop := fun y => y.val < 2
  have hiff := hOrig Bool (Fin 3) f g hgf Q
  have hX : ∀ x : Bool, Q (f x) := by
    intro x
    cases x <;> decide
  have hY : ∀ y : Fin 3, Q y := hiff.mpr hX
  have h2 : Q ⟨2, by decide⟩ := hY ⟨2, by decide⟩
  have hlt : (2 : Nat) < 2 := h2
  omega

/-- Corrected Theorem K4.1 (**0 axioms**): Full two-sided bijection (`hfg` AND `hgf`)
    establishes two-sided predicate symmetry symmetrically across both representations. -/
theorem k4_1_full_bi_interpretability_dual_symmetry {X : Type u} {Y : Type v}
    (f : X → Y) (g : Y → X)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x)
    (P : X → Prop) (Q : Y → Prop) :
    ((∀ x, P x) ↔ (∀ y, P (g y))) ∧
    ((∀ y, Q y) ↔ (∀ x, Q (f x))) := by
  refine ⟨⟨fun hx y => hx (g y), fun hy x => ?_⟩,
         ⟨fun hy x => hy (f x), fun hx y => ?_⟩⟩
  · rw [← hgf x]; exact hy (f x)
  · rw [← hfg y]; exact hx (g y)

end GRF.CounterexampleAudit
