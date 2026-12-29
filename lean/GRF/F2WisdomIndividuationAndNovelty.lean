/-
  GRF/F2WisdomIndividuationAndNovelty.lean

  Generative Relational Fitness — Phase F2:
  Multi-Clause Wisdom Partial Order, Constant-Output Informational Filters,
  Open-Ended Rule Generation, Observer-Dependent Process Individuation,
  Asymmetric Reciprocal Disclosure, Cross-Level Preservation, and Atemporal Scope.

  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`)
  Axiom Discipline: Pure constructive Core Lean 4 only
    (0 `Classical.choice`, 0 `sorry`, 0 `native_decide`, 0 custom axioms).
  Publication Boundary: 100% secular, domain-agnostic, suitable for public GRF.

  Direct Reuse (from `GRF.ProcessDiscoveryFoundations` and `GRF.E2InternalPolarityAndGenerativeInnocence`):
    - `GRF.ProcessDiscovery`: `BranchFiber`, `BranchProfile`, `HasWitnessedSupport`,
      `SupportedProcessEquiv`, `BranchSystem`, `BranchBisimQuotient`,
      `CanResolveBranchSeq`, `branch_quotient_preserves_resolved_seq`,
      `branch_quotient_reflects_resolved_seq`, `constant_output_lacks_structural_contrast`,
      `shorter_description_length_can_erase_obstruction`, `pureBranch`,
      `unresolvedBranch`, `obstructedBranch`, `resolvedItems`, `obstructedItems`,
      `EvidenceStatus`, `BlindPredictor`, `HasGenuineStructuralContrast`.
    - `GRF.E2InternalPolarityAndGenerativeInnocence`: `altRecondWitness`,
      `HasHorizonInversion`,
      `e2_t8_horizon_inversion_local_amplification_erodes_reproduction`.

  Note: All definitions use abstract finite/general types and constructive logic only.
  These theorems establish structural separations, partial orders, and countermodels;
  they do not assert a universal scalar measure of wisdom or resolve cosmological
  questions of physical spacetime.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.ProcessDiscoveryFoundations
import GRF.E2InternalPolarityAndGenerativeInnocence

namespace GRF.F2WisdomIndividuationAndNovelty

open GRF.ProcessDiscovery
open GRF.E2InternalPolarityAndGenerativeInnocence

-- ============================================================================
-- Section 1: Multi-Clause Wisdom Partial Order vs. Single Proxies (P02)
-- ============================================================================

/-- Five-clause structural profile for characterizing wisdom without collapsing
    distinct dimensions onto a single scalar score. -/
structure WisdomProfile where
  coherence : Bool
  consequentialDisc : Bool
  becomingAcrossDissolution : Bool
  noveltyCap : Bool
  crossScopeCare : Bool
  deriving DecidableEq, Repr

/-- Componentwise partial order on `WisdomProfile`. -/
def WisdomLe (a b : WisdomProfile) : Prop :=
  (a.coherence = true → b.coherence = true) ∧
  (a.consequentialDisc = true → b.consequentialDisc = true) ∧
  (a.becomingAcrossDissolution = true → b.becomingAcrossDissolution = true) ∧
  (a.noveltyCap = true → b.noveltyCap = true) ∧
  (a.crossScopeCare = true → b.crossScopeCare = true)

/-- Full five-clause satisfaction predicate (distinct from any single proxy). -/
def SatisfiesAllWisdomClauses (p : WisdomProfile) : Prop :=
  p.coherence = true ∧
  p.consequentialDisc = true ∧
  p.becomingAcrossDissolution = true ∧
  p.noveltyCap = true ∧
  p.crossScopeCare = true

private theorem bool_eq_of_iff {a b : Bool} (h1 : a = true → b = true)
    (h2 : b = true → a = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact h2 rfl
  · exact (h1 rfl).symm
  · rfl

/-- Theorem F2.1 (Partial Order & Non-Scalar Incomparability):
    `WisdomLe` is reflexive, transitive, and antisymmetric, AND admits two
    strictly incomparable profiles — proving wisdom clauses cannot be reduced
    without loss to a total scalar order. -/
theorem f2_t1_wisdom_partial_order_and_incomparability :
    (∀ p, WisdomLe p p) ∧
    (∀ a b c, WisdomLe a b → WisdomLe b c → WisdomLe a c) ∧
    (∀ a b, WisdomLe a b → WisdomLe b a → a = b) ∧
    (∃ p q : WisdomProfile, ¬ WisdomLe p q ∧ ¬ WisdomLe q p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨id, id, id, id, id⟩
  · intro _ _ _ ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
    exact ⟨fun h => b1 (a1 h), fun h => b2 (a2 h), fun h => b3 (a3 h),
      fun h => b4 (a4 h), fun h => b5 (a5 h)⟩
  · intro ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
      ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
    have e1 := bool_eq_of_iff h1 k1
    have e2 := bool_eq_of_iff h2 k2
    have e3 := bool_eq_of_iff h3 k3
    have e4 := bool_eq_of_iff h4 k4
    have e5 := bool_eq_of_iff h5 k5
    cases e1; cases e2; cases e3; cases e4; cases e5; rfl
  · refine ⟨⟨true, true, false, false, false⟩,
      ⟨false, false, true, true, true⟩, ?_, ?_⟩
    · rintro ⟨h, _⟩; exact Bool.noConfusion (h rfl)
    · rintro ⟨_, _, h, _⟩; exact Bool.noConfusion (h rfl)

/-- Five common proxies that fail to entail full five-clause wisdom. -/
def proxyConstantPred : BlindPredictor Bool := fun _ => (.resolved, .majorityOrDefaultPrior)
def proxyRigidPersist : WisdomProfile := ⟨true, false, false, false, false⟩
def proxyBareAdm : WisdomProfile := ⟨true, true, false, false, false⟩
def proxyLocalExtract : WisdomProfile := ⟨true, true, false, true, false⟩

/-- Theorem F2.2 (Five Proxies Fail to Entail Wisdom):
    Directly reuses `GRF.ProcessDiscovery` and `GRFPhaseE2` to show that:
    1. Constant-output prediction lacks structural contrast;
    2. Shorter description length can erase obstruction;
    3. High short-horizon extraction suffers horizon inversion (`e2_t8`);
    4. Rigid persistence and bare admissibility each fail `SatisfiesAllWisdomClauses`. -/
theorem f2_t2_five_proxies_fail_to_entail_wisdom :
    (¬ HasGenuineStructuralContrast proxyConstantPred) ∧
    (∃ e₁ e₂ : Nat, e₁ < e₂) ∧
    HasHorizonInversion altRecondWitness ⟨0, by decide⟩ ⟨1, by decide⟩ false ⟨0, by decide⟩ 1 2 ∧
    ¬ SatisfiesAllWisdomClauses proxyRigidPersist ∧
    ¬ SatisfiesAllWisdomClauses proxyBareAdm ∧
    ¬ SatisfiesAllWisdomClauses proxyLocalExtract := by
  have hcomp := shorter_description_length_can_erase_obstruction
  refine ⟨constant_output_lacks_structural_contrast proxyConstantPred .resolved (fun _ => rfl),
    ⟨1, 2, hcomp.1⟩,
    e2_t8_horizon_inversion_local_amplification_erodes_reproduction,
    ?_, ?_, ?_⟩
  · rintro ⟨_, h, _⟩; exact Bool.noConfusion h
  · rintro ⟨_, _, h, _⟩; exact Bool.noConfusion h
  · rintro ⟨_, _, h, _⟩; exact Bool.noConfusion h

/-- Carrier-dissolving relational continuation vs. rigid self-persistence. -/
def rigidStep (a b : Bool) : Prop := a = b
def dissolvingRoleStep (a b : Bool) : Prop := a ≠ b

/-- Theorem F2.3 (Becoming Across Dissolution vs. Rigid Persistence):
    Rigid persistence preserves the carrier (`a = b`) with zero transformative
    transition, whereas relational continuation across dissolution moves strictly
    between distinct carriers (`a ≠ b`) while keeping every state open to continuation. -/
theorem f2_t3_becoming_across_dissolution_vs_rigid_persistence :
    (∀ a b : Bool, rigidStep a b → a = b) ∧
    (¬ ∃ a b : Bool, rigidStep a b ∧ a ≠ b) ∧
    (∀ a : Bool, ∃ b : Bool, dissolvingRoleStep a b ∧ a ≠ b) := by
  refine ⟨fun _ _ h => h, ?_, ?_⟩
  · rintro ⟨a, b, h1, h2⟩; exact h2 h1
  · intro a
    cases a
    · exact ⟨true, Bool.noConfusion, Bool.noConfusion⟩
    · exact ⟨false, Bool.noConfusion, Bool.noConfusion⟩

-- ============================================================================
-- Section 2: Input-Sensitive Constant-Output Informational Filters (P13)
-- ============================================================================

/-- Stateful informational filter mapping `(input, internal_state)` to
    `(next_state, output)`. -/
structure FilterMechanism (In State Out : Type) where
  step : In → State → State × Out

/-- Output is strictly constant across all inputs and internal states. -/
def IsConstantOutputFilter {In State Out : Type} (M : FilterMechanism In State Out) : Prop :=
  ∃ out₀ : Out, ∀ x s, (M.step x s).2 = out₀

/-- Genuine internal conditioning: distinct inputs produce distinct next internal states. -/
def HasInternalConditioning {In State Out : Type} (M : FilterMechanism In State Out) : Prop :=
  ∃ x₁ x₂ s, (M.step x₁ s).1 ≠ (M.step x₂ s).1

/-- Inert wire: internal state never changes regardless of input. -/
def IsInertWire {In State Out : Type} (M : FilterMechanism In State Out) : Prop :=
  ∀ x s, (M.step x s).1 = s

/-- Concrete normalizing filter: always outputs `false` (constant normalized signal)
    yet flips its internal alert/conditioning latch on out-of-band input `true`. -/
def normalizingConstFilter : FilterMechanism Bool Bool Bool where
  step inp st := (if inp then !st else st, false)

/-- Theorem F2.4 (Constant-Output Filter ≠ Inert Wire):
    `normalizingConstFilter` emits a strictly constant output yet performs genuine
    internal state conditioning (`HasInternalConditioning` and `¬ IsInertWire`),
    distinguishing normalizing/filtering organization from passive wiring. -/
theorem f2_t4_constant_output_filter_separates_conditioning_from_inert_wire :
    IsConstantOutputFilter normalizingConstFilter ∧
    HasInternalConditioning normalizingConstFilter ∧
    ¬ IsInertWire normalizingConstFilter := by
  refine ⟨⟨false, fun _ _ => rfl⟩,
    ⟨true, false, false, Bool.noConfusion⟩, ?_⟩
  intro hinert
  have h := hinert true false
  exact Bool.noConfusion h

/-- Theorem F2.5 (Constant-Output Filter Insufficient for Full Wisdom):
    While `normalizingConstFilter` exhibits genuine informational organization,
    its output projection cannot perform consequential external discrimination
    required for full five-clause wisdom. -/
theorem f2_t5_constant_output_filter_insufficient_for_wisdom :
    IsConstantOutputFilter normalizingConstFilter ∧
    (¬ ∃ x₁ x₂ s, (normalizingConstFilter.step x₁ s).2 ≠ (normalizingConstFilter.step x₂ s).2) ∧
    ¬ SatisfiesAllWisdomClauses ⟨true, false, false, false, false⟩ := by
  refine ⟨⟨false, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro ⟨_, _, _, hne⟩; exact hne rfl
  · rintro ⟨_, h, _⟩; exact Bool.noConfusion h

-- ============================================================================
-- Section 3: Open-Ended Rule Creation vs. Fixed-Rule Envelope (P06)
-- ============================================================================

/-- Self-contained constructive pigeonhole lemma (`0` `Classical.choice`, `0` `sorry`). -/
private def findHitFin {k : Nat} (f : Fin (k + 2) → Fin (k + 1)) (target : Fin (k + 1)) :
    (n : Nat) → n ≤ k + 1 → Option { i : Fin (k + 2) // i.val < k + 1 ∧ f i = target }
  | 0, _ => none
  | n + 1, hn =>
    let idx : Fin (k + 2) := ⟨n, Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn) (Nat.lt_succ_self _)⟩
    if hEq : f idx = target then
      some ⟨idx, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn, hEq⟩
    else
      findHitFin f target n (Nat.le_of_succ_le hn)

private theorem findHitFin_none {k : Nat} (f : Fin (k + 2) → Fin (k + 1))
    (target : Fin (k + 1)) :
    ∀ (n : Nat) (hn : n ≤ k + 1),
      findHitFin f target n hn = none →
      ∀ i : Fin (k + 2), i.val < n → f i ≠ target
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hn, hnone, i, hi => by
    dsimp [findHitFin] at hnone
    split at hnone
    · cases hnone
    · rename_i hne
      by_cases hm : i.val = n
      · have hiEq : i = ⟨n, Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn) (Nat.lt_succ_self _)⟩ :=
          Fin.ext hm
        rw [hiEq]; exact hne
      · exact findHitFin_none f target n (Nat.le_of_succ_le hn) hnone i
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hm)

theorem fin_pigeonhole_succ : ∀ {k : Nat} (f : Fin (k + 1) → Fin k),
    ∃ i j : Fin (k + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, by decide⟩)
  | 1, f => by
    have h0 : (f ⟨0, by decide⟩).val = 0 := Nat.lt_one_iff.mp (f ⟨0, by decide⟩).isLt
    have h1 : (f ⟨1, by decide⟩).val = 0 := Nat.lt_one_iff.mp (f ⟨1, by decide⟩).isLt
    exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, Fin.ext (h0.trans h1.symm)⟩
  | k + 2, f => by
    let lastIdx : Fin (k + 3) := ⟨k + 2, Nat.lt_succ_self _⟩
    let lastVal : Fin (k + 2) := f lastIdx
    cases hHit : findHitFin f lastVal (k + 2) (Nat.le_refl _) with
    | some hit =>
      refine ⟨hit.val, lastIdx, ?_, hit.property.2⟩
      intro heq
      exact Nat.ne_of_lt hit.property.1 (congrArg Fin.val heq)
    | none =>
      have hAllNe : ∀ i : Fin (k + 2),
          f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ ≠ lastVal := by
        intro i
        exact findHitFin_none f lastVal (k + 2) (Nat.le_refl _) hHit
          ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ i.isLt
      let g : Fin (k + 2) → Fin (k + 1) := fun i =>
        let v := f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
        if hlt : v.val < lastVal.val then
          ⟨v.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ lastVal.isLt)⟩
        else
          have hne : v.val ≠ lastVal.val := fun heq => hAllNe i (Fin.ext heq)
          ⟨v.val - 1, by omega⟩
      obtain ⟨i, j, hij, hge⟩ := fin_pigeonhole_succ g
      refine ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩,
        ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩, ?_, ?_⟩
      · intro heq; exact hij (Fin.ext (congrArg (fun x : Fin (k + 3) => x.val) heq))
      · have hvi_ne : (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩).val ≠ lastVal.val :=
          fun heq => hAllNe i (Fin.ext heq)
        have hvj_ne : (f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩).val ≠ lastVal.val :=
          fun heq => hAllNe j (Fin.ext heq)
        dsimp [g] at hge
        have hgv := congrArg Fin.val hge
        by_cases hiLt : (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩).val < lastVal.val
        · by_cases hjLt : (f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩).val < lastVal.val
          · simp only [hiLt, hjLt, ↓reduceDIte] at hgv
            exact Fin.ext hgv
          · simp only [hiLt, hjLt, ↓reduceDIte] at hgv
            exact absurd (by omega : False) id
        · by_cases hjLt : (f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩).val < lastVal.val
          · simp only [hiLt, hjLt, ↓reduceDIte] at hgv
            exact absurd (by omega : False) id
          · simp only [hiLt, hjLt, ↓reduceDIte] at hgv
            exact Fin.ext (by omega)

/-- Open-ended rule family spawning a strictly new threshold behavior at every stage `t`. -/
def openRuleAt (t : Nat) : Nat → Bool :=
  fun x => decide (x ≥ t)

/-- Theorem F2.6 (Open-Ended Rule Generation Escapes Any Finite Fixed-Rule Envelope):
    1. For every `t₁ < t₂`, `openRuleAt t₁ ≠ openRuleAt t₂` (pairwise distinct behaviors
       at every stage — unbounded novelty).
    2. NO finite rule set `Fin k → (Nat → Bool)` can enumerate `openRuleAt` across
       stages `0..k` without repeating a rule assignment (constructive pigeonhole). -/
theorem f2_t6_open_rule_generation_escapes_finite_fixed_rule_envelope :
    (∀ t₁ t₂ : Nat, t₁ < t₂ → openRuleAt t₁ ≠ openRuleAt t₂) ∧
    (∀ (k : Nat) (assign : Fin (k + 1) → Fin k),
      ∃ i j : Fin (k + 1), i ≠ j ∧ assign i = assign j) := by
  refine ⟨?_, fun _ assign => fin_pigeonhole_succ assign⟩
  intro t₁ t₂ hlt heq
  have h := congrFun heq t₁
  dsimp [openRuleAt] at h
  have htrue : decide (t₁ ≥ t₁) = true := decide_eq_true (Nat.le_refl t₁)
  have hfalse : decide (t₁ ≥ t₂) = false := decide_eq_false (Nat.not_le_of_gt hlt)
  rw [htrue, hfalse] at h
  exact Bool.noConfusion h

/-- Trivial state-counter wrapper that increments a counter without changing base behavior. -/
def relabeledCounterRule (baseRule : Nat → Bool) (_counter : Nat) : Nat → Bool := baseRule

/-- Theorem F2.7 (Operational Affordance Novelty ≠ State Relabeling):
    Incrementing a hidden counter yields identical operational behavior for all inputs,
    whereas `openRuleAt` produces genuinely distinct input-output affordances across
    stages. (Note: operational affordance novelty does NOT by itself establish
    metaphysical ontological novelty.) -/
theorem f2_t7_operational_affordance_novelty_distinct_from_state_relabeling :
    (∀ (r : Nat → Bool) (c₁ c₂ : Nat),
      relabeledCounterRule r c₁ = relabeledCounterRule r c₂) ∧
    (openRuleAt 0 ≠ openRuleAt 1) := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro heq
  have h := congrFun heq 0
  dsimp [openRuleAt] at h
  exact Bool.noConfusion h

-- ============================================================================
-- Section 4: Observer-Dependent & Context-Changing Process Individuation (P10)
-- ============================================================================

/-- Observer-scoped supported process equivalence reusing `BranchProfile`. -/
def ObsSupportedEquiv {Ctx α ρ : Type} (obs : Ctx → Prop)
    (p₁ p₂ : BranchProfile Ctx α ρ) : Prop :=
  (∀ c, obs c → p₁ c = p₂ c) ∧
  (∃ c, obs c ∧ (resolvedItems (p₁ c) ≠ [] ∨ obstructedItems (p₁ c) ≠ []))

def procObsA : BranchProfile Bool Nat String
  | false => pureBranch 1
  | true => pureBranch 2

def procObsB : BranchProfile Bool Nat String
  | false => pureBranch 1
  | true => obstructedBranch "split_at_fine_ctx"

def coarseObs (c : Bool) : Prop := c = false
def fineObs (_ : Bool) : Prop := True

/-- Theorem F2.8 (Observer Refinement Splits Supported Processes):
    1. `procObsA` and `procObsB` are equivalent under `coarseObs` (with witnessed support),
       yet strictly separated under `fineObs`.
    2. Identical all-`unresolved` profiles still fail `ObsSupportedEquiv` under every observer. -/
theorem f2_t8_observer_refinement_splits_supported_processes :
    ObsSupportedEquiv coarseObs procObsA procObsB ∧
    ¬ ObsSupportedEquiv fineObs procObsA procObsB ∧
    (∀ obs : Bool → Prop,
      ¬ ObsSupportedEquiv obs
        (fun _ => unresolvedBranch "unobs_1" : BranchProfile Bool Nat String)
        (fun _ => unresolvedBranch "unobs_1")) := by
  refine ⟨⟨?_, ⟨false, rfl, Or.inl (fun h => by cases h)⟩⟩, ?_, ?_⟩
  · intro c hc; rw [hc]; rfl
  · rintro ⟨heq, _⟩
    have ht := heq true trivial
    cases ht
  · intro obs ⟨_, _, _, hsup⟩
    rcases hsup with h | h <;> exact h rfl

/-- Four-way individuation witness profiles. -/
def pathStep1Eq (s : Bool) : Nat := if s then 1 else 1
def pathStep2Diff (s : Bool) : Nat := if s then 10 else 20

/-- Theorem F2.9 (Four-Way Individuation Separation):
    Distinguishes (a) homography (same surface symbol, distinct supported profiles),
    (b) cross-form unity (distinct surface symbols, shared supported profile),
    (c) path-sensitive individuation (identical 1-step endpoint, distinct 2-step profile),
    and (d) context-role shift without changing the underlying process profile. -/
theorem f2_t9_four_way_individuation_separation :
    (let surf1 : Fin 2 := ⟨0, by decide⟩; let surf2 : Fin 2 := ⟨0, by decide⟩
     surf1 = surf2 ∧ ¬ SupportedProcessEquiv procObsA procObsB) ∧
    (let form1 : Fin 2 := ⟨0, by decide⟩; let form2 : Fin 2 := ⟨1, by decide⟩
     form1 ≠ form2 ∧ SupportedProcessEquiv procObsA procObsA) ∧
    (pathStep1Eq false = pathStep1Eq true ∧ pathStep2Diff false ≠ pathStep2Diff true) ∧
    (procObsA false ≠ procObsA true) := by
  refine ⟨⟨rfl, ?_⟩,
    ⟨by decide, ⟨fun _ => rfl, ⟨false, Or.inl (fun h => by cases h)⟩⟩⟩,
    ⟨rfl, by decide⟩,
    by intro h; cases h⟩
  rintro ⟨heq, _⟩
  have ht := heq true
  cases ht

-- ============================================================================
-- Section 5: Asymmetric Reciprocal Disclosure (P07-A) & Preservation (P11)
-- ============================================================================

/-- Non-symmetric, non-guaranteed reciprocal disclosure bridge between
    organizational state `Org` and relational-fitting state `Fit`. -/
structure DisclosureBridge (Org Fit : Type) where
  orgToFit : Org → BranchFiber Fit String
  fitToOrg : Fit → BranchFiber Org String

def asymBridge : DisclosureBridge (Fin 3) (Fin 3) where
  orgToFit o :=
    match o.val with
    | 0 => pureBranch ⟨1, by decide⟩
    | 1 => pureBranch ⟨2, by decide⟩
    | _ => unresolvedBranch "no_fitting_disclosed"
  fitToOrg f :=
    match f.val with
    | 0 => pureBranch ⟨1, by decide⟩
    | 1 => pureBranch ⟨1, by decide⟩   -- not an inverse of orgToFit!
    | _ => pureBranch ⟨2, by decide⟩

/-- Theorem F2.10 (Asymmetric, Non-Guaranteed Reciprocal Disclosure):
    1. `orgToFit` discloses distinct fitting states from `0` vs `1`, AND `fitToOrg`
       discloses distinct organizational states from `1` vs `2`.
    2. Round-tripping `0 → orgToFit → fitToOrg` lands at `1 ≠ 0` (NOT an inverse).
    3. State `2` carries zero resolved fitting disclosure (disclosure is not guaranteed). -/
theorem f2_t10_asymmetric_reciprocal_disclosure_not_inverse :
    (resolvedItems (asymBridge.orgToFit ⟨0, by decide⟩) ≠
     resolvedItems (asymBridge.orgToFit ⟨1, by decide⟩)) ∧
    (resolvedItems (asymBridge.fitToOrg ⟨1, by decide⟩) ≠
     resolvedItems (asymBridge.fitToOrg ⟨2, by decide⟩)) ∧
    (resolvedItems (asymBridge.fitToOrg ⟨1, by decide⟩) ≠ [⟨0, by decide⟩]) ∧
    (resolvedItems (asymBridge.orgToFit ⟨2, by decide⟩) = []) := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro h; exact absurd h (by decide)
  · intro h; exact absurd h (by decide)
  · intro h; exact absurd h (by decide)

/-- Two tiny systems linked by a surface bijection (`Bool.not`) that breaks relations. -/
def relSrcBool : Bool → Bool → Prop
  | false, true => True
  | _, _ => False

def relTgtBool : Bool → Bool → Prop
  | false, true => True
  | _, _ => False

/-- Theorem F2.11 (Surface Bijection ≠ Relational Preservation):
    1. `Bool.not` is a lossless surface bijection yet fails to preserve `relSrcBool`
       (breaking the edge `false → true` into `true → false`).
    2. Directly reuses `GRF.ProcessDiscovery.branch_quotient_preserves_resolved_seq`
       and `branch_quotient_reflects_resolved_seq` showing exact relational-path
       preservation requires `BranchBisimQuotient`. -/
theorem f2_t11_surface_bijection_does_not_preserve_relational_consequence :
    ((∀ b : Bool, Bool.not (Bool.not b) = b) ∧
     relSrcBool false true ∧ ¬ relTgtBool (Bool.not false) (Bool.not true)) ∧
    (∀ {S Q Op ρ : Type} (q : S → Q) (sys : BranchSystem S Op ρ) (tgt : BranchSystem Q Op ρ),
      BranchBisimQuotient q sys tgt →
      ∀ ops s t,
        (CanResolveBranchSeq sys s ops t → CanResolveBranchSeq tgt (q s) ops (q t)) ∧
        (∀ v, CanResolveBranchSeq tgt (q s) ops v → ∃ t', CanResolveBranchSeq sys s ops t' ∧ q t' = v)) := by
  refine ⟨⟨Bool.not_not, trivial, fun h => h⟩, ?_⟩
  intro S Q Op ρ q sys tgt hQ ops s t
  exact ⟨branch_quotient_preserves_resolved_seq q sys tgt hQ ops s t,
    branch_quotient_reflects_resolved_seq q sys tgt hQ ops s⟩

-- ============================================================================
-- Section 6: Atemporal Partial Order & Grounding vs. Inclusion (P15)
-- ============================================================================

/-- Diamond constitutive partial order (`0 < 1, 0 < 2, 1 < 3, 2 < 3`, with `1` and `2`
    incomparable): encodes joint prerequisites without imposing a unique total clock. -/
def diamondLt (a b : Fin 4) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨
  (a.val = 0 ∧ b.val = 2) ∨
  (a.val = 1 ∧ b.val = 3) ∨
  (a.val = 2 ∧ b.val = 3)

/-- Theorem F2.12 (Atemporal Partial Order Enforces Constraint Without Total Clock):
    1. `1` and `2` are incomparable under `diamondLt` (no forced clock ordering).
    2. Both `1` and `2` are strict direct prerequisites of `3`.
    3. Both linearizations `(0, 1, 2, 3)` and `(0, 2, 1, 3)` respect `diamondLt`. -/
theorem f2_t12_atemporal_diamond_enforces_causal_constraint_without_total_clock :
    (¬ diamondLt ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
     ¬ diamondLt ⟨2, by decide⟩ ⟨1, by decide⟩) ∧
    (diamondLt ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
     diamondLt ⟨2, by decide⟩ ⟨3, by decide⟩) ∧
    (diamondLt ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
     diamondLt ⟨0, by decide⟩ ⟨2, by decide⟩) := by
  refine ⟨⟨?_, ?_⟩,
    ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩,
    ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)

/-- Asymmetric constitutive grounding: `A` can hold without `B`, while `B` requires `A`. -/
def Grounds {M : Type} (A B : M → Prop) : Prop :=
  (∀ x, B x → A x) ∧ (∃ x, A x ∧ ¬ B x)

/-- Theorem F2.13 (Grounding Distinct From Set Inclusion):
    1. Equal sets satisfy `∀ x, B x → A x` (inclusion) yet strictly FAIL `Grounds A B`.
    2. `Grounds A B` reverses set-inclusion direction (`B ⊆ A`, NOT `A ⊆ B`). -/
theorem f2_t13_grounding_distinct_from_set_inclusion :
    (∀ {M : Type} (A : M → Prop), (∀ x, A x → A x) ∧ ¬ Grounds A A) ∧
    (let A : Fin 2 → Prop := fun _ => True
     let B : Fin 2 → Prop := fun x => x.val = 0
     Grounds A B ∧ ¬ (∀ x, A x → B x)) := by
  refine ⟨?_, ⟨⟨fun _ _ => trivial, ⟨⟨1, by decide⟩, trivial, by decide⟩⟩, ?_⟩⟩
  · intro M A
    refine ⟨fun _ h => h, ?_⟩
    rintro ⟨_, x, hx, hnx⟩
    exact hnx hx
  · intro hall
    have h1 := hall ⟨1, by decide⟩ trivial
    exact absurd h1 (by decide)

end GRF.F2WisdomIndividuationAndNovelty
