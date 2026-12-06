/-
  GRF/OrganizationOfOrganization.lean

  Phase M2 — The Organization of Organization.

  Investigates how informational organization can participate in reconditioning
  its own organizing constraints, and establishes the exact boundary between:
    1. Externally fixed rules (recursion over predetermined operative partitions),
    2. Endogenous rule-transforming organization on a finite carrier (which can
       genuinely break out of fixed-rule bounds and expand operative resolution),
    3. Counterexample CE7 (Constructive Finite Pigeonhole): ANY deterministic
       endogenous rule-transforming system confined to a finite closed state×rule
       carrier MUST eventually cycle and cannot sustain unbounded novelty.
    4. Unbounded / open carriers (extending K3.2 & K4.2) escape this cycle barrier.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.OrganizationOfOrganization

/-- Reflexive informational organization whose participation both transforms
    state `S` under active rule `R` and endogenously updates the active rule `R`. -/
structure EndogenousOrg (S : Type u) (R : Type v) (O : Type w) where
  probe : S → R → O
  applyRule : R → S → S
  reconditionRule : R → S → R

/-- One step of reflexive co-evolution of `(state, activeRule)`. -/
def stepOrg (org : EndogenousOrg S R O) (p : S × R) : S × R :=
  (org.applyRule p.2 p.1, org.reconditionRule p.2 p.1)

/-- Frozen-rule baseline: same `probe` and `applyRule`, but rule cannot self-modify. -/
def fixedRuleOrg (org : EndogenousOrg S R O) : EndogenousOrg S R O where
  probe := org.probe
  applyRule := org.applyRule
  reconditionRule := fun r _ => r

/-- `n`-fold deterministic iteration of `step`. -/
def iterStep {α : Type u} (step : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => step (iterStep step n x)

private theorem iterStep_add {α : Type u} (step : α → α) (k d : Nat) (x : α) :
    iterStep step (k + d) x = iterStep step d (iterStep step k x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change iterStep step ((k + d) + 1) x = step (iterStep step d (iterStep step k x))
    rw [iterStep, ih]

/-- Finite witness `recondOrg : EndogenousOrg (Fin 4) Bool (Fin 4)`:
    - Under rule `false`: parity probe (`% 2`), toggle dynamics (`0 ↔ 1`).
    - Under rule `true`: full 4-way probe, 4-cycle dynamics (`0 → 1 → 2 → 3 → 0`).
    - When `r = false` meets state `1`, participation endogenously reconditions
      the rule from `false` to `true`. -/
def recondOrg : EndogenousOrg (Fin 4) Bool (Fin 4) where
  probe := fun s r =>
    if r then s
    else ⟨s.val % 2, Nat.lt_trans (Nat.mod_lt s.val (by decide)) (by decide)⟩
  applyRule := fun r s =>
    if r then ⟨(s.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    else ⟨(s.val + 1) % 2, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  reconditionRule := fun r s =>
    if !r && s.val == 1 then true else r

private theorem fixedRuleOrg_keeps_false (n : Nat) :
    (iterStep (stepOrg (fixedRuleOrg recondOrg)) n (⟨0, by decide⟩, false)).2 = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (stepOrg (fixedRuleOrg recondOrg)
      (iterStep (stepOrg (fixedRuleOrg recondOrg)) n (⟨0, by decide⟩, false))).2 = false
    simp only [stepOrg, fixedRuleOrg]
    exact ih

/-- M2.1a (Fixed-Rule Ceiling, 0 axioms):
    Without endogenous reconditioning of constraints, iterating from `(0, false)`
    remains permanently trapped below resolution `2` for ALL `n : Nat`. -/
theorem m2_fixed_rule_bounded_two_classes (n : Nat) :
    let p := iterStep (stepOrg (fixedRuleOrg recondOrg)) n (⟨0, by decide⟩, false)
    (recondOrg.probe p.1 p.2).val < 2 := by
  intro p
  have hrule : p.2 = false := fixedRuleOrg_keeps_false n
  change (if p.2 then p.1 else
    ⟨p.1.val % 2, Nat.lt_trans (Nat.mod_lt p.1.val (by decide)) (by decide)⟩).val < 2
  rw [hrule]
  exact Nat.mod_lt p.1.val (by decide)

/-- M2.1b (Endogenous Constraint Transformation, 0 axioms):
    With endogenous reconditioning active, the same initial condition `(0, false)`
    switches its own rule (`false → true`) and realizes all 4 distinct operative
    classes `{0, 1, 2, 3}` across steps `0, 1, 4, 5`. -/
theorem m2_endogenous_constraint_transformation :
    let run := fun n => iterStep (stepOrg recondOrg) n (⟨0, by decide⟩, false)
    (run 0).2 = false ∧
    (run 2).2 = true ∧
    recondOrg.probe (run 0).1 (run 0).2 = ⟨0, by decide⟩ ∧
    recondOrg.probe (run 1).1 (run 1).2 = ⟨1, by decide⟩ ∧
    recondOrg.probe (run 4).1 (run 4).2 = ⟨2, by decide⟩ ∧
    recondOrg.probe (run 5).1 (run 5).2 = ⟨3, by decide⟩ := by
  decide

/-! ## Constructive Finite Pigeonhole (Zero Classical.choice) & Counterexample CE7 -/

/-- Constructive search over indices `< k` returning a match `f i = target` if one exists. -/
def findMatchAux {m n : Nat} (f : Fin m → Fin n) (target : Fin n) :
    (k : Nat) → k ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
    let idx : Fin m := ⟨k, hk⟩
    if f idx = target then some idx
    else findMatchAux f target k (Nat.le_of_lt hk)

private theorem findMatchAux_spec {m n : Nat} (f : Fin m → Fin n) (target : Fin n) :
    ∀ (k : Nat) (hk : k ≤ m),
      (∃ i : Fin m, findMatchAux f target k hk = some i ∧ i.val < k ∧ f i = target) ∨
      (findMatchAux f target k hk = none ∧ ∀ i : Fin m, i.val < k → f i ≠ target)
  | 0, _ => by
    right
    refine ⟨rfl, ?_⟩
    intro i hi
    exact False.elim (Nat.not_lt_zero i.val hi)
  | k + 1, hk => by
    dsimp [findMatchAux]
    by_cases hhit : f ⟨k, hk⟩ = target
    · left
      refine ⟨⟨k, hk⟩, ?_, Nat.lt_succ_self k, hhit⟩
      simp only [hhit, ↓reduceIte]
    · simp only [hhit, ↓reduceIte]
      rcases findMatchAux_spec f target k (Nat.le_of_lt hk) with
        ⟨i, hsome, hilt, hval⟩ | ⟨hnone, hall⟩
      · left
        exact ⟨i, hsome, Nat.lt_trans hilt (Nat.lt_succ_self k), hval⟩
      · right
        refine ⟨hnone, ?_⟩
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | heq
        · exact hall i hilt
        · have heqFin : i = ⟨k, hk⟩ := Fin.ext heq
          rw [heqFin]
          exact hhit

/-- Injectively remove element `v` from `Fin (m + 1)`, collapsing into `Fin m`. -/
def punchOut {m : Nat} (v x : Fin (m + 1)) (hneq : x ≠ v) : Fin m :=
  if hlt : x.val < v.val then
    ⟨x.val, by
      have hv : v.val < m + 1 := v.isLt
      omega⟩
  else
    ⟨x.val - 1, by
      have hx : x.val < m + 1 := x.isLt
      have hne : x.val ≠ v.val := fun h => hneq (Fin.ext h)
      omega⟩

private theorem punchOut_val {m : Nat} (v x : Fin (m + 1)) (hx : x ≠ v) :
    (punchOut v x hx).val = if x.val < v.val then x.val else x.val - 1 := by
  dsimp [punchOut]
  split <;> rfl

private theorem punchOut_inj {m : Nat} (v x y : Fin (m + 1)) (hx : x ≠ v) (hy : y ≠ v) :
    punchOut v x hx = punchOut v y hy → x = y := by
  intro heq
  have hval : (punchOut v x hx).val = (punchOut v y hy).val := congrArg Fin.val heq
  rw [punchOut_val, punchOut_val] at hval
  apply Fin.ext
  have hxne : x.val ≠ v.val := fun h => hx (Fin.ext h)
  have hyne : y.val ≠ v.val := fun h => hy (Fin.ext h)
  split at hval <;> split at hval <;> omega

/-- Constructive Finite Pigeonhole Principle (0 axioms, choice-free):
    Any function `f : Fin (n + 1) → Fin n` constructively yields a collision
    `i < j` with `f i = f j`. -/
theorem constructive_pigeonhole_fin :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
      ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, by decide⟩)
  | m + 1, f => by
    let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    rcases findMatchAux_spec f (f last) (m + 1) (Nat.le_of_lt (Nat.lt_succ_self (m + 1))) with
      ⟨i, _, hilt, hval⟩ | ⟨_, hnone⟩
    · exact ⟨i, last, hilt, hval⟩
    · have hneq : ∀ k : Fin (m + 1), f ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self (m + 1))⟩ ≠ f last := by
        intro k
        exact hnone ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self (m + 1))⟩ k.isLt
      let g : Fin (m + 1) → Fin m := fun k =>
        punchOut (f last) (f ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self (m + 1))⟩) (hneq k)
      rcases constructive_pigeonhole_fin m g with ⟨a, b, hab, hgab⟩
      refine ⟨⟨a.val, Nat.lt_trans a.isLt (Nat.lt_succ_self (m + 1))⟩,
              ⟨b.val, Nat.lt_trans b.isLt (Nat.lt_succ_self (m + 1))⟩,
              hab, ?_⟩
      exact punchOut_inj (f last) _ _ (hneq a) (hneq b) hgab

/-- Counterexample CE7 (0 axioms — Refutes the unqualified claim that endogenous
    rule-modification on a finite closed carrier can generate unbounded novel
    organization):
    ANY deterministic transition `step : Fin N → Fin N` (representing any finite
    closed `(state, rule)` space of size `N`) starting from ANY `x₀ : Fin N`
    MUST enter a periodic cycle by step `N`. -/
theorem m2_ce7_finite_closed_endogenous_must_cycle
    (N : Nat) (step : Fin N → Fin N) (x₀ : Fin N) :
    ∃ i j : Nat, i < j ∧ j ≤ N ∧
      iterStep step i x₀ = iterStep step j x₀ ∧
      ∀ d : Nat, iterStep step (j + d) x₀ = iterStep step (i + d) x₀ := by
  let trace : Fin (N + 1) → Fin N := fun k => iterStep step k.val x₀
  rcases constructive_pigeonhole_fin N trace with ⟨i, j, hij, hEq⟩
  refine ⟨i.val, j.val, hij, Nat.le_of_lt_succ j.isLt, hEq, ?_⟩
  intro d
  rw [iterStep_add step j.val d x₀, iterStep_add step i.val d x₀]
  have htrace : iterStep step j.val x₀ = iterStep step i.val x₀ := hEq.symm
  rw [htrace]

/-- M2.2 (Open Carrier Unbounded Escape, 0 axioms):
    By contrast, an unbounded/open carrier (`Nat`) admits strictly non-repeating
    trajectories `i ≠ j → state i ≠ state j` for all `i < j`. -/
theorem m2_open_carrier_unbounded_novelty :
    ∀ i j : Nat, i < j → iterStep (· + 1) i 0 ≠ iterStep (· + 1) j 0 := by
  have hId : ∀ n : Nat, iterStep (· + 1) n 0 = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change iterStep (· + 1) n 0 + 1 = n + 1
      rw [ih]
  intro i j hij hEq
  rw [hId i, hId j] at hEq
  omega

end GRF.OrganizationOfOrganization
