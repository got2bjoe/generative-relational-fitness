/-
  GRF/QuantitativeConstitution.lean

  Phase P1 — Constitution of Quantitative Structure (Counterexamples CE16–CE17).

  Proves constructively (`0` `Classical.choice` throughout) the exact structural
  boundary separating qualitative compatibility from quantitative conservation:
    1. `QualOrdMonoid`: minimal ordered commutative monoid of relational distinctions
       (`0`, `+`, `≤`, `<`, weak right-monotonicity).
    2. Counterexample CE16 (`p1_ce16_weak_monotonicity_admits_idempotent_collapse`, `0` axioms):
       Weak right-monotonicity (`a ≤ b → a + c ≤ b + c`) on Boolean `||` satisfies all
       qualitative order/monoid laws (`false < true`), yet collapses idempotently
       (`nsmul (n + 1) true = true`) with non-unique complements (`true || false = true || true`).
    3. `p1_idempotent_blocks_cancellation` & `p1_cancellation_forces_unique_additive_complement`:
       Cancellation strictly forbids nontrivial idempotence (`a + a = a → a = 0`) and
       forces unique context complements (`a + b1 = u ∧ a + b2 = u → b1 = b2`).
    4. `p1_strict_monotonicity_forces_non_idempotent_accumulation`:
       Strengthening weak monotonicity to strict right-monotonicity (`x < y → x + z < y + z`)
       is sufficient to forbid idempotence (`a < a + a`) and construct a strictly monotone
       injective counting embedding `ℕ ↪ α` (`n ↦ nsmul n a`).
    5. Counterexample CE17 (`p1_ce17_strict_cancellative_admits_non_archimedean`, `0` axioms):
       Lexicographic `Nat × Nat` satisfies BOTH strict monotonicity AND full cancellation
       (and therefore embeds `ℕ`), yet violates Archimedeanity via the infinitesimal `(0, 1)`
       satisfying `nsmul n (0, 1) < (1, 0)` for all `n : Nat` — proving Archimedeanity / ℝ-embedding
       remains an independent quantitative premise.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.QuantitativeConstitution

/-- Minimal qualitative ordered commutative monoid capturing compositional aggregation
    and distinguishability without assuming ℝ, field structure, or Archimedeanity. -/
structure QualOrdMonoid (α : Type) where
  zero : α
  add : α → α → α
  le : α → α → Prop
  lt : α → α → Prop
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  zero_le : ∀ x, le zero x
  lt_iff_le_not_le : ∀ x y, lt x y ↔ le x y ∧ ¬ le y x
  add_le_add_right : ∀ {x y} z, le x y → le (add x z) (add y z)

/-- Constructive `lt`-transitivity from `lt_iff_le_not_le` and `le_trans`. -/
theorem qual_lt_trans {α : Type} (M : QualOrdMonoid α) {x y z : α}
    (hxy : M.lt x y) (hyz : M.lt y z) : M.lt x z := by
  have ⟨hxley, hnyx⟩ := (M.lt_iff_le_not_le x y).mp hxy
  have ⟨hylez, _⟩ := (M.lt_iff_le_not_le y z).mp hyz
  refine (M.lt_iff_le_not_le x z).mpr ⟨M.le_trans hxley hylez, ?_⟩
  intro hzx
  exact hnyx (M.le_trans hylez hzx)

/-- Constructive `lt`-irreflexivity. -/
theorem qual_lt_irrefl {α : Type} (M : QualOrdMonoid α) {x : α} (h : M.lt x x) : False := by
  have ⟨hle, hnle⟩ := (M.lt_iff_le_not_le x x).mp h
  exact hnle hle

/-- Iterative `n`-fold compositional accumulation `n · a` inside `M`. -/
def nsmul {α : Type} (M : QualOrdMonoid α) : Nat → α → α
  | 0, _ => M.zero
  | n + 1, a => M.add (nsmul M n a) a

/-- Boolean `(Bool, false, ||)` as a valid `QualOrdMonoid` with weak monotonicity. -/
def boolQualMonoid : QualOrdMonoid Bool where
  zero := false
  add := (· || ·)
  le a b := a = false ∨ b = true
  lt a b := a = false ∧ b = true
  add_assoc := Bool.or_assoc
  add_comm := Bool.or_comm
  zero_add := Bool.false_or
  le_refl x := by cases x <;> simp
  le_trans := by
    intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp at hxy hyz ⊢
  le_antisymm := by
    intro x y hxy hyx
    cases x <;> cases y <;> simp at hxy hyx ⊢
  zero_le _ := Or.inl rfl
  lt_iff_le_not_le x y := by
    cases x <;> cases y <;> simp
  add_le_add_right := by
    intro x y z hxy
    cases x <;> cases y <;> cases z <;> simp at hxy ⊢

/-- Counterexample CE16 (`0` axioms — Weak monotonicity fails to force quantitative accumulation):
    `boolQualMonoid` exhibits non-trivial distinguishability (`false < true`) while collapsing
    all nonzero multiples of `true` (`nsmul (n + 1) true = true`) and failing unique complements. -/
theorem p1_ce16_weak_monotonicity_admits_idempotent_collapse :
    boolQualMonoid.lt false true ∧
    boolQualMonoid.add true true = true ∧
    (∀ n : Nat, nsmul boolQualMonoid (n + 1) true = true) ∧
    (boolQualMonoid.add true false = true ∧ boolQualMonoid.add true true = true ∧ false ≠ true) := by
  refine ⟨⟨rfl, rfl⟩, rfl, ?_, rfl, rfl, Bool.noConfusion⟩
  intro n
  change nsmul boolQualMonoid n true || true = true
  exact Bool.or_true _

/-- Left-cancellation in any `QualOrdMonoid` forbids nonzero idempotents. -/
theorem p1_idempotent_blocks_cancellation {α : Type} (M : QualOrdMonoid α) (a : α)
    (hIdem : M.add a a = a)
    (hCancel : ∀ x y, M.add a x = M.add a y → x = y) :
    a = M.zero := by
  apply hCancel a M.zero
  rw [hIdem, M.add_comm, M.zero_add]

/-- Left-cancellation forces unique additive context complements (`a + b₁ = u ∧ a + b₂ = u → b₁ = b₂`). -/
theorem p1_cancellation_forces_unique_additive_complement {α : Type} (M : QualOrdMonoid α)
    (a b1 b2 u : α)
    (hCancel : ∀ x y, M.add a x = M.add a y → x = y)
    (h1 : M.add a b1 = u) (h2 : M.add a b2 = u) :
    b1 = b2 :=
  hCancel b1 b2 (h1.trans h2.symm)

/-- Helper: strict accumulation step `nsmul M n a < nsmul M (n + 1) a`. -/
theorem qual_nsmul_lt_succ {α : Type} (M : QualOrdMonoid α) (a : α)
    (hStrict : ∀ x y z, M.lt x y → M.lt (M.add x z) (M.add y z))
    (hPos : M.lt M.zero a) (n : Nat) :
    M.lt (nsmul M n a) (nsmul M (n + 1) a) := by
  have h := hStrict M.zero a (nsmul M n a) hPos
  rw [M.zero_add, M.add_comm] at h
  exact h

/-- Helper: strict monotonicity of `n ↦ nsmul M n a`. -/
theorem qual_nsmul_strict_mono {α : Type} (M : QualOrdMonoid α) (a : α)
    (hStrict : ∀ x y z, M.lt x y → M.lt (M.add x z) (M.add y z))
    (hPos : M.lt M.zero a) :
    ∀ m n : Nat, m < n → M.lt (nsmul M m a) (nsmul M n a) := by
  intro m n
  induction n with
  | zero =>
    intro hlt
    exact False.elim (Nat.not_lt_zero m hlt)
  | succ k ih =>
    intro hlt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hmk
    · rw [heq]; exact qual_nsmul_lt_succ M a hStrict hPos k
    · exact qual_lt_trans M (ih hmk) (qual_nsmul_lt_succ M a hStrict hPos k)

/-- P1.1 (Constructive Derivation of Counting Accumulation from Strict Monotonicity, `0` `Classical.choice`):
    Strengthening weak monotonicity to strict right-monotonicity (`x < y → x + z < y + z`)
    forbids idempotence (`a < a + a` and `a + a ≠ a`), enforces unbounded strict escalation,
    and embeds the natural numbers injectively (`nsmul M m a = nsmul M n a → m = n`). -/
theorem p1_strict_monotonicity_forces_non_idempotent_accumulation
    {α : Type} (M : QualOrdMonoid α) (a : α)
    (hStrict : ∀ x y z, M.lt x y → M.lt (M.add x z) (M.add y z))
    (hPos : M.lt M.zero a) :
    (M.lt a (M.add a a) ∧ M.add a a ≠ a) ∧
    (∀ n : Nat, M.lt (nsmul M n a) (nsmul M (n + 1) a)) ∧
    (∀ m n : Nat, m < n → M.lt (nsmul M m a) (nsmul M n a)) ∧
    (∀ m n : Nat, nsmul M m a = nsmul M n a → m = n) := by
  have hNonIdemLt : M.lt a (M.add a a) := by
    have h := hStrict M.zero a a hPos
    rw [M.zero_add] at h
    exact h
  have hNonIdemNe : M.add a a ≠ a := by
    intro hEq
    rw [hEq] at hNonIdemLt
    exact qual_lt_irrefl M hNonIdemLt
  refine ⟨⟨hNonIdemLt, hNonIdemNe⟩,
          qual_nsmul_lt_succ M a hStrict hPos,
          qual_nsmul_strict_mono M a hStrict hPos, ?_⟩
  intro m n hEq
  match Nat.lt_trichotomy m n with
  | Or.inl hlt =>
    have h := qual_nsmul_strict_mono M a hStrict hPos m n hlt
    rw [hEq] at h
    exact False.elim (qual_lt_irrefl M h)
  | Or.inr (Or.inl hmEq) => exact hmEq
  | Or.inr (Or.inr hgt) =>
    have h := qual_nsmul_strict_mono M a hStrict hPos n m hgt
    rw [hEq] at h
    exact False.elim (qual_lt_irrefl M h)

/-- Lexicographic monoid `Nat × Nat` modeling non-Archimedean two-scale weights. -/
def lexQualMonoid : QualOrdMonoid (Nat × Nat) where
  zero := (0, 0)
  add p q := (p.1 + q.1, p.2 + q.2)
  le p q := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)
  lt p q := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
  add_assoc := by
    intro x y z
    exact Prod.ext (Nat.add_assoc x.1 y.1 z.1) (Nat.add_assoc x.2 y.2 z.2)
  add_comm := by
    intro x y
    exact Prod.ext (Nat.add_comm x.1 y.1) (Nat.add_comm x.2 y.2)
  zero_add := by
    intro x
    exact Prod.ext (Nat.zero_add x.1) (Nat.zero_add x.2)
  le_refl x := Or.inr ⟨rfl, Nat.le_refl x.2⟩
  le_trans := by
    intro x y z hxy hyz
    rcases hxy with hx1 | ⟨hx1, hx2⟩ <;> rcases hyz with hy1 | ⟨hy1, hy2⟩
    · exact Or.inl (Nat.lt_trans hx1 hy1)
    · rw [← hy1]; exact Or.inl hx1
    · rw [hx1]; exact Or.inl hy1
    · exact Or.inr ⟨hx1.trans hy1, Nat.le_trans hx2 hy2⟩
  le_antisymm := by
    intro x y hxy hyx
    rcases hxy with hx1 | ⟨hx1, hx2⟩ <;> rcases hyx with hy1 | ⟨hy1, hy2⟩
    · exact False.elim (Nat.lt_asymm hx1 hy1)
    · rw [hy1] at hx1; exact False.elim (Nat.lt_irrefl _ hx1)
    · rw [hx1] at hy1; exact False.elim (Nat.lt_irrefl _ hy1)
    · exact Prod.ext hx1 (Nat.le_antisymm hx2 hy2)
  zero_le x := by
    rcases Nat.eq_zero_or_pos x.1 with hz | hpos
    · exact Or.inr ⟨hz.symm, Nat.zero_le x.2⟩
    · exact Or.inl hpos
  lt_iff_le_not_le x y := by
    constructor
    · intro hlt
      rcases hlt with hx1 | ⟨hx1, hx2⟩
      · refine ⟨Or.inl hx1, ?_⟩
        intro hyx
        rcases hyx with hy1 | ⟨hy1, _⟩
        · exact Nat.lt_asymm hx1 hy1
        · rw [hy1] at hx1; exact Nat.lt_irrefl _ hx1
      · refine ⟨Or.inr ⟨hx1, Nat.le_of_lt hx2⟩, ?_⟩
        intro hyx
        rcases hyx with hy1 | ⟨hy1, hy2⟩
        · rw [hx1] at hy1; exact Nat.lt_irrefl _ hy1
        · exact Nat.not_le_of_gt hx2 hy2
    · intro ⟨hle, hnle⟩
      rcases hle with hx1 | ⟨hx1, hx2⟩
      · exact Or.inl hx1
      · refine Or.inr ⟨hx1, ?_⟩
        rcases Nat.eq_or_lt_of_le hx2 with heq | hlt
        · exact False.elim (hnle (Or.inr ⟨hx1.symm, Nat.le_of_eq heq.symm⟩))
        · exact hlt
  add_le_add_right := by
    intro x y z hxy
    rcases hxy with hx1 | ⟨hx1, hx2⟩
    · exact Or.inl (Nat.add_lt_add_right hx1 z.1)
    · exact Or.inr ⟨congrArg (· + z.1) hx1, Nat.add_le_add_right hx2 z.2⟩

/-- Exact evaluation of `nsmul lexQualMonoid n (0, 1) = (0, n)` (`0` axioms). -/
theorem lex_nsmul_eq (n : Nat) : nsmul lexQualMonoid n (0, 1) = (0, n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep : nsmul lexQualMonoid (k + 1) (0, 1) =
        lexQualMonoid.add (nsmul lexQualMonoid k (0, 1)) (0, 1) := rfl
    rw [hstep, ih]
    exact Prod.ext (Nat.add_zero 0) rfl

/-- Counterexample CE17 (`0` axioms — Strict monotonicity + cancellation still fail Archimedeanity):
    `lexQualMonoid` is strictly right-monotone and left-cancellative (so it induces full
    non-idempotent counting `ℕ ↪ Nat × Nat`), yet `(0, 1) > (0, 0)` remains strictly bounded
    below `(1, 0)` for ALL `n : Nat`, proving ℝ-embedding requires independent Archimedeanity. -/
theorem p1_ce17_strict_cancellative_admits_non_archimedean :
    (∀ x y z : Nat × Nat, lexQualMonoid.lt x y →
      lexQualMonoid.lt (lexQualMonoid.add x z) (lexQualMonoid.add y z)) ∧
    (∀ a x y : Nat × Nat, lexQualMonoid.add a x = lexQualMonoid.add a y → x = y) ∧
    lexQualMonoid.lt (0, 0) (0, 1) ∧
    (∀ n : Nat, nsmul lexQualMonoid n (0, 1) = (0, n) ∧
      lexQualMonoid.lt (nsmul lexQualMonoid n (0, 1)) (1, 0)) := by
  refine ⟨?_, ?_, Or.inr ⟨rfl, Nat.zero_lt_one⟩, ?_⟩
  · intro x y z hxy
    rcases hxy with hx1 | ⟨hx1, hx2⟩
    · exact Or.inl (Nat.add_lt_add_right hx1 z.1)
    · exact Or.inr ⟨congrArg (· + z.1) hx1, Nat.add_lt_add_right hx2 z.2⟩
  · intro a x y hEq
    have h1 : a.1 + x.1 = a.1 + y.1 := congrArg Prod.fst hEq
    have h2 : a.2 + x.2 = a.2 + y.2 := congrArg Prod.snd hEq
    exact Prod.ext (Nat.add_left_cancel h1) (Nat.add_left_cancel h2)
  · intro n
    refine ⟨lex_nsmul_eq n, ?_⟩
    rw [lex_nsmul_eq n]
    exact Or.inl Nat.zero_lt_one

end GRF.QuantitativeConstitution
