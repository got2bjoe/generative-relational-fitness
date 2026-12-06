/-
  GRF/OpenHierarchyAndLimits.lean

  Machine-checked proofs of Phases K3 & K4 (**0 axioms** throughout!):
    - Pure constructive Pigeonhole Principle `no_inj_fin_gt`
    - Unbounded open rule-generated doubling tower (`2^(n+1)`) overflows
      every arbitrary finite `R_3` bound `M`
    - Bi-interpretability deductive symmetry (Theorem K4.1)
    - Zero-constraint bootstrapping limits on `empty` & `total` relations
      vs. symmetry breaking on `cycle4` and static-coherence `0`-becoming (Theorem K4.2)

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.OpenHierarchyAndLimits

/-- Constructive injectivity predicate (no extra imports). -/
def IsInjective {α : Type u} {β : Type v} (f : α → β) : Prop :=
  ∀ ⦃x y : α⦄, f x = f y → x = y

/-- Pure Constructive Pigeonhole Principle (**0 axioms**):
    No injective map exists from `Fin m` into `Fin n` whenever `n < m`. -/
theorem no_inj_fin_gt :
    ∀ {n m : Nat}, n < m → ∀ f : Fin m → Fin n, ¬ IsInjective f := by
  intro n
  induction n with
  | zero =>
    intro m hm f _hinj
    have h0 : 0 < m := hm
    exact Fin.elim0 (f ⟨0, h0⟩)
  | succ n ih =>
    intro m hm f hinj
    have hm1 : 0 < m := Nat.lt_trans (Nat.zero_lt_succ n) hm
    let m' := m - 1
    have hnm' : n < m' := by omega
    let last : Fin m := ⟨m', by omega⟩
    let y0 := f last
    -- Punch out `y0` to build an injective map `g : Fin m' → Fin n`.
    let g : Fin m' → Fin n := fun i =>
      let yi := f ⟨i.val, by omega⟩
      if hlt : yi.val < y0.val then
        ⟨yi.val, by
          have hy0 : y0.val < n + 1 := y0.isLt
          omega⟩
      else
        ⟨yi.val - 1, by
          have hyi : yi.val < n + 1 := yi.isLt
          have hne : yi ≠ y0 := by
            intro heq
            have hi : (⟨i.val, by omega⟩ : Fin m) = last := hinj heq
            have hval : i.val = m' := congrArg Fin.val hi
            have ilt : i.val < m' := i.isLt
            omega
          have hgt : y0.val < yi.val := by
            have : yi.val ≠ y0.val := fun hv => hne (Fin.ext hv)
            omega
          omega⟩
    apply ih hnm' g
    intro a b hab
    let xa : Fin m := ⟨a.val, by omega⟩
    let xb : Fin m := ⟨b.val, by omega⟩
    have hfa_ne : f xa ≠ y0 := by
      intro heq
      have hidx : xa = last := hinj heq
      have hval : a.val = m' := congrArg Fin.val hidx
      have halt : a.val < m' := a.isLt
      omega
    have hfb_ne : f xb ≠ y0 := by
      intro heq
      have hidx : xb = last := hinj heq
      have hval : b.val = m' := congrArg Fin.val hidx
      have hblt : b.val < m' := b.isLt
      omega
    have hvalEq : (g a).val = (g b).val := congrArg Fin.val hab
    have hga : (g a).val = if (f xa).val < y0.val then (f xa).val else (f xa).val - 1 := by
      dsimp [g]; split <;> rfl
    have hgb : (g b).val = if (f xb).val < y0.val then (f xb).val else (f xb).val - 1 := by
      dsimp [g]; split <;> rfl
    have hfa_fb : f xa = f xb := by
      apply Fin.ext
      rw [hga, hgb] at hvalEq
      split at hvalEq <;> split at hvalEq
      · exact hvalEq
      · rename_i ha hb
        have hy0b : y0.val < (f xb).val := by
          have : (f xb).val ≠ y0.val := fun hv => hfb_ne (Fin.ext hv)
          omega
        omega
      · rename_i ha hb
        have hy0a : y0.val < (f xa).val := by
          have : (f xa).val ≠ y0.val := fun hv => hfa_ne (Fin.ext hv)
          omega
        omega
      · rename_i ha hb
        have hy0a : y0.val < (f xa).val := by
          have : (f xa).val ≠ y0.val := fun hv => hfa_ne (Fin.ext hv)
          omega
        have hy0b : y0.val < (f xb).val := by
          have : (f xb).val ≠ y0.val := fun hv => hfb_ne (Fin.ext hv)
          omega
        omega
    have hx : xa = xb := hinj hfa_fb
    have hv : xa.val = xb.val := congrArg Fin.val hx
    exact Fin.ext hv

/-- Inductive bound (**0 axioms**): `M < 2 ^ (M + 1)` for every natural number `M`. -/
theorem nat_lt_two_pow_succ (M : Nat) : M < 2 ^ (M + 1) := by
  induction M with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
    omega

/-- Theorem K3.1 (**0 axioms**): For EVERY arbitrary finite `R_3` bound `M : Nat`,
    there exists a constructive finite stage `n` (`n = M`) where the doubling tower
    `2 ^ (n + 1)` strictly exceeds `M`, forcing a Pigeonhole collision. -/
theorem open_doubling_beats_all_finite_r3 (M : Nat) :
    ∃ n : Nat, M < 2 ^ (n + 1) ∧ ∀ f : Fin (2 ^ (n + 1)) → Fin M, ¬ IsInjective f := by
  refine ⟨M, nat_lt_two_pow_succ M, ?_⟩
  exact no_inj_fin_gt (nat_lt_two_pow_succ M)

/-- Exact tight overflow bound (**choice-free**): for EVERY `M ≥ 1`, stage `n* = Nat.log2 M`
    satisfies `2 ^ n* ≤ M < 2 ^ (n* + 1)`, and no injective map embeds `Fin (2^(n* + 1))` into `Fin M`. -/
theorem nat_log2_bounds : ∀ M : Nat, 1 ≤ M → 2 ^ M.log2 ≤ M ∧ M < 2 ^ (M.log2 + 1) := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM1
    rw [Nat.log2_def]
    if h2 : 2 ≤ M then
      have hdiv_lt : M / 2 < M := Nat.div_lt_self (by omega) (by decide)
      have hdiv_ge : 1 ≤ M / 2 := by omega
      obtain ⟨hl, hr⟩ := ih (M / 2) hdiv_lt hdiv_ge
      have hpow1 : 2 ^ ((M / 2).log2 + 1) = 2 ^ (M / 2).log2 * 2 := Nat.pow_succ 2 _
      have hpow2 : 2 ^ ((M / 2).log2 + 1 + 1) = 2 ^ ((M / 2).log2 + 1) * 2 := Nat.pow_succ 2 _
      simp only [h2, ite_true]
      constructor <;> omega
    else
      have : M = 1 := by omega
      subst this
      decide

theorem open_doubling_tight_log2_bound (M : Nat) (hM : 1 ≤ M) :
    2 ^ M.log2 ≤ M ∧ M < 2 ^ (M.log2 + 1) ∧
    ∀ f : Fin (2 ^ (M.log2 + 1)) → Fin M, ¬ IsInjective f := by
  obtain ⟨hl, hr⟩ := nat_log2_bounds M hM
  exact ⟨hl, hr, no_inj_fin_gt hr⟩

/-- Exact minimal overflow stages verified for `M ∈ {4, 8, 16, 32}` (`n* = 2, 3, 4, 5`). -/
theorem r3_minimal_overflow_stages_checked :
    (2 ^ (1 + 1) ≤ 4  ∧ 4  < 2 ^ (2 + 1)) ∧
    (2 ^ (2 + 1) ≤ 8  ∧ 8  < 2 ^ (3 + 1)) ∧
    (2 ^ (3 + 1) ≤ 16 ∧ 16 < 2 ^ (4 + 1)) ∧
    (2 ^ (4 + 1) ≤ 32 ∧ 32 < 2 ^ (5 + 1)) := by
  decide

/-- Theorem K4.1 (**0 axioms**): Bijective equivalence preserves truth symmetrically
    in both directions, so formal determination alone is structurally symmetric. -/
theorem bi_interpretability_symmetric {X Y : Type u}
    (f : X → Y) (g : Y → X)
    (_hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x)
    (P : X → Prop) :
    (∀ x, P x) ↔ (∀ y, P (g y)) := by
  constructor
  · intro hx y
    exact hx (g y)
  · intro hy x
    rw [← hgf x]
    exact hy (f x)

/-- Theorem K4.2a (**0 axioms**): Both zero-compatibility (`False`) and unconstrained chaos
    (`True`) relations are invariant under EVERY permutation of the carrier `X`. -/
def RelInvariant {X : Type u} (pi : X → X) (R : X → X → Prop) : Prop :=
  ∀ x y, R x y ↔ R (pi x) (pi y)

theorem empty_rel_aut_invariant {X : Type u} (pi : X → X) :
    RelInvariant pi (fun _ _ => False) := by
  intro _x _y
  exact Iff.rfl

theorem total_rel_aut_invariant {X : Type u} (pi : X → X) :
    RelInvariant pi (fun _ _ => True) := by
  intro _x _y
  exact Iff.rfl

/-- Concrete `Fin 4` directed cycle `0 → 1 → 2 → 3 → 0` breaks `S_4` symmetry
    (swapping `0 ↔ 1` fails invariance), while empty & total relations preserve all `24` maps. -/
def cycle4 (x y : Fin 4) : Bool :=
  decide (((x.val + 1) % 4) = y.val)

def swap01 (x : Fin 4) : Fin 4 :=
  if x.val = 0 then ⟨1, by decide⟩
  else if x.val = 1 then ⟨0, by decide⟩
  else x

theorem cycle4_breaks_s4_symmetry :
    cycle4 ⟨1, by decide⟩ ⟨2, by decide⟩ = true ∧
    cycle4 (swap01 ⟨1, by decide⟩) (swap01 ⟨2, by decide⟩) = false := by
  decide

/-- Static-coherence `0`-continuation witness (**0 axioms**):
    All `4` states are statically consistent while admissible continuations vanish identically. -/
theorem static_coherence_zero_becoming :
    ∃ (coherent : Fin 4 → Bool) (next : Fin 4 → Fin 4 → Bool),
      (∀ x, coherent x = true) ∧ (∀ x y, next x y = false) := by
  exact ⟨fun _ => true, fun _ _ => false, fun _ => rfl, fun _ _ => rfl⟩

end GRF.OpenHierarchyAndLimits
