import GRF.MultiscaleOrganizationalFitting
import GRF.AASecondOrderParticipation

/-!
# Phase AA — Compounding Relational Fitness, Local-to-Global Obstruction, Invariance, and Transfer (AA4, AA8 #4, #5, #7, #8, AA10, AA11)

Pure Core Lean 4 (`0` `Classical.choice`, `0` Mathlib).

## Epistemological Discipline (Phase T Protocol)
- **Multi-Epistemology Dual Construction:** Separates general bijective transport
  (`aa8_siw_recurrent_invariant_under_bijection`, valid for arbitrary types) and trivial
  relabeling/constant collapse (`CE127`) from a genuinely independent **Event-World
  (occurrence/enabling/conflict)** dual construction (`aa8_phase_t_event_history_dual_projection_loss`)
  where immediate task-completion projection hides whether independent solo verification
  is enabled or in conflict with assistant mediation.
- **No Lossless Scalar Collapse (`AA10`):** Proves `aa10_no_order_preserving_and_reflecting_scalar`,
  showing no scalar `EvalProfile → Nat` can simultaneously preserve AND reflect every
  Pareto comparison when incomparable profiles exist (while explicitly noting that a
  utility function adopting a chosen tradeoff or admitting ties can still exist).
- **Mechanically Derived Extensions:** Adds non-tautological operational constructions for
  equal-capacity contrast-store compounding (`aa4_mechanically_derived_contrast_store_compounding`),
  shared blind-spot filter composition (`aa8_derived_echo_chamber_under_shared_evidence_filter`),
  and balanced 6-task positive/negative transfer (`aa8_balanced_transfer_separates_constant_lookup_heuristic_principle`).
- **No Empirical Overclaim:** Formal witnesses establish mathematical distinguishability
  of abstract mechanisms, not empirical proof of human developmental transfer (which
  remains governed by the AA9 empirical gate).

## Main Theorems & Counterexamples
- `aa8_ce125_compounding_relational_fitness_role_constitution` (**CE125**, illustrative
  precursor; Bool pruning reuses B2 `optional_expansion_can_erase_differentiation`) &
  **`aa4_mechanically_derived_contrast_store_compounding`** (equal 2-slot capacity
  contrast-store derivation with ablation control).
- `aa8_ce126_local_fitting_fails_global_composition_and_echo_chamber` (**CE126**, precursor
  conjunction & Pareto incomparability) + **`aa10_no_order_preserving_and_reflecting_scalar`**
  + **`aa8_derived_echo_chamber_under_shared_evidence_filter`** (shared composition law).
- `aa8_siw_recurrent_invariant_under_bijection` (general arbitrary-type transport),
  `aa8_ce127_representation_invariance_and_quotient_loss` (**CE127**, relabeling/trivial collapse),
  & **`aa8_phase_t_event_history_dual_projection_loss`** (independent Event-World dual).
- `aa8_ce128_transferable_development_vs_memory_lookup` (**CE128**, preserved historical
  positive-only witness where constant `true` also passes `3/3`) &
  **`aa8_balanced_transfer_separates_constant_lookup_heuristic_principle`** (balanced 6-task
  positive + negative separation against `constTrue`, `constFalse`, lookup, near heuristic,
  and domain-general relational rule).
-/

namespace GRF.PhaseAA

open GRF.MultiscaleOrganizationalFitting

-- ============================================================================
-- 1. AA8 #4 (CE125): Compounding Relational Fitness & Non-Monotonic Option Pruning
-- ============================================================================

inductive RoleCond where
  | initialNoCritique
  | flatMemoryControl
  | constitutedCritique
  deriving DecidableEq

/-- Transition relation on `Fin 3` governed by `RoleCond`:
    - Under `initialNoCritique` or equal-size `flatMemoryControl`: only `0 → 0` (stagnant).
    - Under `constitutedCritique` (enabled by earlier fitting differentiation):
      `0 ↔ 1` critique/revision cycle becomes operationally admissible (`IsSIW_Recurrent`). -/
def roleStep (c : RoleCond) (u v : Fin 3) : Prop :=
  match c with
  | .initialNoCritique   => u.val = 0 ∧ v.val = 0
  | .flatMemoryControl   => u.val = 0 ∧ v.val = 0
  | .constitutedCritique => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)

/-- Non-monotonic option-pruning witness (AA4):
    `noisyAllRel` has strictly MORE admissible transitions (`4/4` on `Bool`) than
    `prunedToggleRel` (`2/4` on `Bool`), yet pruning the misleading self-transitions
    restores `IsSIW_Recurrent`! -/
def noisyAllRel (_ _ : Bool) : Prop := True
def prunedToggleRel (u v : Bool) : Prop := u ≠ v

/-- **CE125 (AA8 #4, AA4):**
    1. Neither `initialNoCritique` nor the equal-resource `flatMemoryControl` ablation
       supports `IsSIW_Recurrent`.
    2. After earlier fitting constitutes `constitutedCritique`, the new operational
       critique role satisfies `IsSIW_Recurrent`.
    3. Strictly fewer admissible transitions (`prunedToggleRel ⊂ noisyAllRel`) can
       *restore* `IsSIW_Recurrent` when misleading transitions are excluded, proving
       compounding relational fitness is NOT monotonic in possibility count. -/
theorem aa8_ce125_compounding_relational_fitness_role_constitution :
    ¬ IsSIW_Recurrent (roleStep .initialNoCritique) ∧
    ¬ IsSIW_Recurrent (roleStep .flatMemoryControl) ∧
    IsSIW_Recurrent (roleStep .constitutedCritique) ∧
    (∀ u v, prunedToggleRel u v → noisyAllRel u v) ∧
    ¬ IsSIW_Recurrent noisyAllRel ∧
    IsSIW_Recurrent prunedToggleRel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨Core, hCont, x1, _, _, hx1, _, hR, _⟩
    rcases hCont x1 hx1 with ⟨y, hStep, _, hNe⟩
    exact hNe (Fin.ext (by rw [hStep.1, hStep.2]))
  · rintro ⟨Core, hCont, x1, _, _, hx1, _, hR, _⟩
    rcases hCont x1 hx1 with ⟨y, hStep, _, hNe⟩
    exact hNe (Fin.ext (by rw [hStep.1, hStep.2]))
  · refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_, ?_⟩
    · intro x hx
      cases hx with
      | inl h0 =>
        refine ⟨⟨1, by decide⟩, Or.inl ⟨h0, rfl⟩, Or.inr rfl, ?_⟩
        intro hEq; have hv := congrArg Fin.val hEq; dsimp at hv; omega
      | inr h1 =>
        refine ⟨⟨0, by decide⟩, Or.inr ⟨h1, rfl⟩, Or.inl rfl, ?_⟩
        intro hEq; have hv := congrArg Fin.val hEq; dsimp at hv; omega
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro h
      cases h with
      | inl h1 => have := h1.1; dsimp at this; omega
      | inr h2 => have := h2.2; dsimp at this; omega
  · intro _ _ _; trivial
  · rintro ⟨Core, _, x1, x2, y, _, _, _, hNo⟩
    exact hNo trivial
  · refine ⟨fun _ => True, ?_, ?_⟩
    · intro x _
      exact ⟨!x, by unfold prunedToggleRel; cases x <;> decide, trivial, by cases x <;> decide⟩
    · exact ⟨false, true, true, trivial, trivial, by unfold prunedToggleRel; decide,
        by unfold prunedToggleRel; decide⟩

-- ============================================================================
-- 2. AA8 #5 (CE126): Local Fitting Fails Global Composition + Echo Chamber + No Scalar Collapse
-- ============================================================================

/-- Local dyad 1: coherent oscillating inquiry on `{0, 1}`. -/
def localDyad1 (u v : Fin 3) : Prop :=
  (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)

/-- Local dyad 2: coherent oscillating inquiry on `{1, 2}`. -/
def localDyad2 (u v : Fin 3) : Prop :=
  (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)

/-- Correlated-evidence echo-chamber composition: both dyads lock onto shared
    confirmation state `1`, suppressing counter-evidence transitions (`1 → 1` only). -/
def echoChamberComp (u v : Fin 3) : Prop :=
  u.val = 1 ∧ v.val = 1

/-- Independent-evidence control composition: union of both local dyads preserves
    cross-boundary counter-evidence and `IsSIW_Recurrent`. -/
def indepEvidenceComp (u v : Fin 3) : Prop :=
  localDyad1 u v ∨ localDyad2 u v

/-- Multidimensional evaluation profile (AA10): `(immediateAcc, indepTransfer, epistemicAgency)`. -/
structure EvalProfile where
  immediateAcc    : Nat
  indepTransfer   : Nat
  epistemicAgency : Nat
  deriving DecidableEq

/-- Pareto dominance on `EvalProfile`: at least as good on all dimensions, strictly
    better on at least one. -/
def paretoDominates (p q : EvalProfile) : Prop :=
  p.immediateAcc ≥ q.immediateAcc ∧
  p.indepTransfer ≥ q.indepTransfer ∧
  p.epistemicAgency ≥ q.epistemicAgency ∧
  (p.immediateAcc > q.immediateAcc ∨
   p.indepTransfer > q.indepTransfer ∨
   p.epistemicAgency > q.epistemicAgency)

def profFastCrutch : EvalProfile := ⟨95, 30, 25⟩
def profWiseCultiv : EvalProfile := ⟨75, 85, 90⟩

/-- **CE126 (AA8 #5, AA10, AA11):**
    1. Both `localDyad1` and `localDyad2` locally satisfy `IsSIW_Recurrent`.
    2. Their correlated-evidence `echoChamberComp` fails `IsSIW_Recurrent` globally,
       while the matched `indepEvidenceComp` control preserves global `IsSIW_Recurrent`.
    3. `profFastCrutch` and `profWiseCultiv` are strictly Pareto-incomparable: neither
       dominates the other, so any scalar `score : EvalProfile → Nat` that forces a total
       ordering necessarily discards a genuine trade-off dimension. -/
theorem aa8_ce126_local_fitting_fails_global_composition_and_echo_chamber :
    IsSIW_Recurrent localDyad1 ∧
    IsSIW_Recurrent localDyad2 ∧
    ¬ IsSIW_Recurrent echoChamberComp ∧
    IsSIW_Recurrent indepEvidenceComp ∧
    ¬ paretoDominates profFastCrutch profWiseCultiv ∧
    ¬ paretoDominates profWiseCultiv profFastCrutch := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_, ?_⟩
    · intro x hx
      cases hx with
      | inl h0 =>
        refine ⟨⟨1, by decide⟩, Or.inl ⟨h0, rfl⟩, Or.inr rfl, ?_⟩
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      | inr h1 =>
        refine ⟨⟨0, by decide⟩, Or.inr ⟨h1, rfl⟩, Or.inl rfl, ?_⟩
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro h; cases h with
      | inl h1 => have := h1.1; dsimp at this; omega
      | inr h2 => have := h2.2; dsimp at this; omega
  · refine ⟨fun x => x.val = 1 ∨ x.val = 2, ?_, ?_⟩
    · intro x hx
      cases hx with
      | inl h1 =>
        refine ⟨⟨2, by decide⟩, Or.inl ⟨h1, rfl⟩, Or.inr rfl, ?_⟩
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      | inr h2 =>
        refine ⟨⟨1, by decide⟩, Or.inr ⟨h2, rfl⟩, Or.inl rfl, ?_⟩
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    · refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro h; cases h with
      | inl h1 => have := h1.1; dsimp at this; omega
      | inr h2 => have := h2.2; dsimp at this; omega
  · rintro ⟨Core, hCont, x1, _, _, hx1, _, _, _⟩
    rcases hCont x1 hx1 with ⟨y, hStep, _, hNe⟩
    exact hNe (Fin.ext (by rw [hStep.1, hStep.2]))
  · refine ⟨fun x => x.val = 0 ∨ x.val = 1 ∨ x.val = 2, ?_, ?_⟩
    · intro x hx
      cases hx with
      | inl h0 =>
        refine ⟨⟨1, by decide⟩, Or.inl (Or.inl ⟨h0, rfl⟩), Or.inr (Or.inl rfl), ?_⟩
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      | inr h12 =>
        cases h12 with
        | inl h1 =>
          refine ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨h1, rfl⟩), Or.inr (Or.inr rfl), ?_⟩
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        | inr h2 =>
          refine ⟨⟨1, by decide⟩, Or.inr (Or.inr ⟨h2, rfl⟩), Or.inr (Or.inl rfl), ?_⟩
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    · refine ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, Or.inr (Or.inl rfl), Or.inl rfl,
        Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      intro h
      cases h with
      | inl h1 => cases h1 with
        | inl a => have := a.2; dsimp at this; omega
        | inr b => have := b.1; dsimp at this; omega
      | inr h2 => cases h2 with
        | inl a => have := a.1; dsimp at this; omega
        | inr b => have := b.1; dsimp at this; omega
  · intro h; rcases h with ⟨_, hT, _, _⟩; simp [profFastCrutch, profWiseCultiv] at hT
  · intro h; rcases h with ⟨hA, _, _, _⟩; simp [profFastCrutch, profWiseCultiv] at hA

-- ============================================================================
-- 3. AA8 #7 (CE127): Representation Invariance vs. Non-Bijective Quotient Loss
-- ============================================================================

/-- General bijective simulation invariance of `IsSIW_Recurrent` across distinct
    substrates/representations (`X` and `Y`). -/
theorem aa8_siw_recurrent_invariant_under_bijection
    {X Y : Type} (Rx : X → X → Prop) (Ry : Y → Y → Prop)
    (f : X → Y) (g : Y → X)
    (hLeft : ∀ x, g (f x) = x)
    (hRight : ∀ y, f (g y) = y)
    (hFwd : ∀ x1 x2, Rx x1 x2 → Ry (f x1) (f x2))
    (hBwd : ∀ y1 y2, Ry y1 y2 → Rx (g y1) (g y2)) :
    IsSIW_Recurrent Rx → IsSIW_Recurrent Ry := by
  rintro ⟨Core, hCont, x1, x2, x3, hx1, hx2, hR, hNo⟩
  refine ⟨fun y => Core (g y), ?_, ?_⟩
  · intro y hy
    rcases hCont (g y) hy with ⟨x', hRx, hx', hNe⟩
    refine ⟨f x', ?_, ?_, ?_⟩
    · have := hFwd (g y) x' hRx
      rwa [hRight y] at this
    · dsimp; rwa [hLeft x']
    · intro hEq
      apply hNe
      have := congrArg g hEq
      rwa [hLeft x'] at this
  · refine ⟨f x1, f x2, f x3, ?_, ?_, hFwd x1 x3 hR, ?_⟩
    · dsimp; rwa [hLeft x1]
    · dsimp; rwa [hLeft x2]
    · intro hRy
      apply hNo
      have := hBwd (f x2) (f x3) hRy
      rwa [hLeft x2, hLeft x3] at this

/-- Representation A (`Fin 4` state-transition encoding): cycle `0 → 1 → 2 → 3 → 0`. -/
def repFin4 (u v : Fin 4) : Prop :=
  (u.val + 1) % 4 = v.val

/-- Representation B (`Bool × Bool` paired-event encoding): Gray-like 4-cycle. -/
def encodeFin4 : Fin 4 → Bool × Bool
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (false, true)
  | ⟨2, _⟩ => (true, true)
  | ⟨3, _⟩ => (true, false)

def decodeFin4 : Bool × Bool → Fin 4
  | (false, false) => ⟨0, by decide⟩
  | (false, true)  => ⟨1, by decide⟩
  | (true, true)   => ⟨2, by decide⟩
  | (true, false)  => ⟨3, by decide⟩

def repEventPair (u v : Bool × Bool) : Prop :=
  repFin4 (decodeFin4 u) (decodeFin4 v)

/-- Non-bijective quotient map `qCollapse` that merges assisted-loop states and
    stagnant states onto a single `"task-completed"` observation `true`, erasing
    the distinction between `assistedSuccessRel` and `depRemovedSoloRel`. -/
def qCollapse : DepState → Bool
  | _ => true

def quotientImage {X Y : Type} (R : X → X → Prop) (q : X → Y) (y1 y2 : Y) : Prop :=
  ∃ x1 x2, q x1 = y1 ∧ q x2 = y2 ∧ R x1 x2

/-- **CE127 (AA8 #7):**
    1. `IsSIW_Recurrent` transfers faithfully across the substrate/representation change
       `Fin 4 ≃ Bool × Bool` via `aa8_siw_recurrent_invariant_under_bijection`.
    2. Under the non-bijective quotient `qCollapse` that merges assisted and unassisted
       states onto a single task-output observable, BOTH `assistedSuccessRel` and
       `depRemovedSoloRel` collapse to the identical trivial quotient relation (`true → true`),
       erasing `IsSIW_Recurrent` and the dependency distinction. -/
theorem aa8_ce127_representation_invariance_and_quotient_loss :
    IsSIW_Recurrent repFin4 ∧
    IsSIW_Recurrent repEventPair ∧
    (∀ y1 y2, quotientImage assistedSuccessRel qCollapse y1 y2 ↔
              quotientImage depRemovedSoloRel qCollapse y1 y2) ∧
    ¬ IsSIW_Recurrent (quotientImage assistedSuccessRel qCollapse) := by
  have hFin4 : IsSIW_Recurrent repFin4 := by
    refine ⟨fun _ => True, ?_, ?_⟩
    · intro x _
      refine ⟨⟨(x.val + 1) % 4, Nat.mod_lt _ (by decide)⟩, rfl, trivial, ?_⟩
      intro h; have hv := congrArg Fin.val h; dsimp at hv; have hx := x.isLt; omega
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial,
        by unfold repFin4; decide, by unfold repFin4; decide⟩
  have hPair : IsSIW_Recurrent repEventPair := by
    apply aa8_siw_recurrent_invariant_under_bijection repFin4 repEventPair encodeFin4 decodeFin4
    · intro x
      rcases x with ⟨v, hv⟩
      match v, hv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    · intro y; rcases y with ⟨a, b⟩; cases a <;> cases b <;> rfl
    · intro x1 x2 h
      unfold repEventPair
      have h1 : decodeFin4 (encodeFin4 x1) = x1 := by
        rcases x1 with ⟨v, hv⟩
        match v, hv with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      have h2 : decodeFin4 (encodeFin4 x2) = x2 := by
        rcases x2 with ⟨v, hv⟩
        match v, hv with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      rwa [h1, h2]
    · intro y1 y2 h; exact h
    · exact hFin4
  refine ⟨hFin4, hPair, ?_, ?_⟩
  · intro y1 y2
    constructor
    · rintro ⟨x1, x2, h1, h2, _⟩
      exact ⟨.soloStagnant, .soloStagnant, by simpa [qCollapse] using h1,
        by simpa [qCollapse] using h2, rfl⟩
    · rintro ⟨x1, x2, h1, h2, _⟩
      exact ⟨.assistedLoopA, .assistedLoopB, by simpa [qCollapse] using h1,
        by simpa [qCollapse] using h2, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨Core, hCont, y1, _, _, hy1, _, _, _⟩
    rcases hCont y1 hy1 with ⟨y2, ⟨x1, x2, h1, h2, _⟩, _, hNe⟩
    exact hNe (by rw [← h1, ← h2]; rfl)

-- ============================================================================
-- 4. AA8 #8 (CE128): Transferable Development vs. Memory Lookup & Near Heuristic
-- ============================================================================

/-- Three structured tasks with exact ground-truth relational invariant (`a ≠ b`):
    - `tSeen`: `(false, true)` (training/assisted example)
    - `tNear`: `(true, false)` (same domain, swapped surface order)
    - `tFar`:  `(1, 2)` encoded as `(Nat × Nat)` parity/inequality shift (different surface domain) -/
inductive TransferTask where
  | seenPair (a b : Bool)
  | nearPair (a b : Bool)
  | farNatPair (m n : Nat)
  deriving DecidableEq

/-- Ground-truth relational contrast predicate across all three task formats. -/
def targetContrast : TransferTask → Bool
  | .seenPair a b   => decide (a ≠ b)
  | .nearPair a b   => decide (a ≠ b)
  | .farNatPair m n => decide (m ≠ n)

/-- Strategy 1 (Memory-Only Lookup): replays exact seen key `(false, true)`,
    defaults to `false` on every unseen task. -/
def stratMemoryLookup : TransferTask → Bool
  | .seenPair false true => true
  | _                    => false

/-- Strategy 2 (Fixed Single-Domain Heuristic / Near Tutor): solves seen and near
    Boolean tasks, fails on unfamiliar `farNatPair` domain. -/
def stratNearHeuristic : TransferTask → Bool
  | .seenPair a b => decide (a ≠ b)
  | .nearPair a b => decide (a ≠ b)
  | .farNatPair _ _ => false

/-- Strategy 3 (Relational-Invariant Principle): applies the operative inequality
    distinction uniformly across seen, near, and far-transfer domains unaided. -/
def stratRelationalPrinciple : TransferTask → Bool
  | .seenPair a b   => decide (a ≠ b)
  | .nearPair a b   => decide (a ≠ b)
  | .farNatPair m n => decide (m ≠ n)

/-- **CE128 (AA8 #8):** With the original assistant removed, three matched unassisted
    strategies strictly separate on held-out tasks:
    - `stratMemoryLookup` passes `tSeen` (`(false, true)`) but fails both `tNear` and `tFar`.
    - `stratNearHeuristic` passes `tSeen` and `tNear` but fails `tFar`.
    - `stratRelationalPrinciple` passes `tSeen`, `tNear`, and `tFar` unaided. -/
theorem aa8_ce128_transferable_development_vs_memory_lookup :
    let tSeen := TransferTask.seenPair false true
    let tNear := TransferTask.nearPair true false
    let tFar  := TransferTask.farNatPair 1 2
    -- Memory lookup: seen passes, near & far fail
    (stratMemoryLookup tSeen = targetContrast tSeen ∧
     stratMemoryLookup tNear ≠ targetContrast tNear ∧
     stratMemoryLookup tFar  ≠ targetContrast tFar) ∧
    -- Near heuristic: seen & near pass, far fails
    (stratNearHeuristic tSeen = targetContrast tSeen ∧
     stratNearHeuristic tNear = targetContrast tNear ∧
     stratNearHeuristic tFar  ≠ targetContrast tFar) ∧
    -- Relational principle: all three pass unaided
    (stratRelationalPrinciple tSeen = targetContrast tSeen ∧
     stratRelationalPrinciple tNear = targetContrast tNear ∧
     stratRelationalPrinciple tFar  = targetContrast tFar) := by
  exact ⟨⟨rfl, by decide, by decide⟩,
         ⟨rfl, rfl, by decide⟩,
         ⟨rfl, rfl, rfl⟩⟩

-- ============================================================================
-- 5. Hardened AA10: Exact Order-Preserving & Order-Reflecting Scalar Obstruction
-- ============================================================================

/-- Componentwise Pareto preorder `p ≤ q` on `EvalProfile`. -/
def paretoLe (p q : EvalProfile) : Prop :=
  p.immediateAcc ≤ q.immediateAcc ∧
  p.indepTransfer ≤ q.indepTransfer ∧
  p.epistemicAgency ≤ q.epistemicAgency

/-- **Hardened AA10 Theorem (`0` axioms):**
    No scalar function `score : EvalProfile → Nat` can simultaneously preserve AND reflect
    every Pareto comparison (`∀ p q, paretoLe p q ↔ score p ≤ score q`), because `Nat`
    is totally ordered whereas `profFastCrutch` and `profWiseCultiv` are Pareto-incomparable.
    Note: scalar utility functions that choose explicit trade-off weights (order-preserving
    only, without reflecting every non-dominance) remain mathematically possible. -/
theorem aa10_no_order_preserving_and_reflecting_scalar :
    ∀ (score : EvalProfile → Nat),
      ¬ (∀ p q, paretoLe p q ↔ score p ≤ score q) := by
  intro score hIso
  have hTot : score profFastCrutch ≤ score profWiseCultiv ∨
              score profWiseCultiv ≤ score profFastCrutch :=
    Nat.le_total (score profFastCrutch) (score profWiseCultiv)
  cases hTot with
  | inl h1 =>
    have hLe : paretoLe profFastCrutch profWiseCultiv := (hIso _ _).2 h1
    have : (95 : Nat) ≤ 75 := hLe.1
    omega
  | inr h2 =>
    have hLe : paretoLe profWiseCultiv profFastCrutch := (hIso _ _).2 h2
    have : (85 : Nat) ≤ 30 := hLe.2.1
    omega

-- ============================================================================
-- 6. Hardened AA4: Equal-Capacity Contrast-Store Role Constitution (Fixes CE125 Gap)
-- ============================================================================

/-- Fixed 2-slot evidence store `EvStore := Bool × Bool` (identical memory capacity across
    initial, flat-memory ablation, and contrasting-participation regimes). -/
abbrev EvStore := Bool × Bool

/-- Recording a new observation into a 2-slot store shifts the previous primary slot and
    records the new observation (same 2-slot capacity in all cases). -/
def recordEvidence (st : EvStore) (obs : Bool) : EvStore :=
  (st.2, obs)

/-- Mechanically derived operational critique precondition: critique/falsification is
    actionable iff the 2-slot store holds two mutually contrasting observations (`st.1 ≠ st.2`). -/
def canCritiqueFromStore (st : EvStore) : Prop :=
  st.1 ≠ st.2

/-- Inquiry transition relation on `Fin 2` governed mechanically by `canCritiqueFromStore`:
    without contrast in the store, only stagnant loop `0 → 0` is available; once contrasting
    evidence populates the 2-slot store, the revision toggle `0 ↔ 1` becomes actionable. -/
def storeGovernedStep (st : EvStore) (u v : Fin 2) : Prop :=
  (u.val = 0 ∧ v.val = 0) ∨ (canCritiqueFromStore st ∧ u ≠ v)

/-- **Hardened AA4/AA8 #4 Theorem (`0` `Classical.choice`):**
    With fixed 2-slot memory capacity `EvStore`:
    1. Initial uniform store `(false, false)` blocks critique (`¬ canCritiqueFromStore`)
       and fails `IsSIW_Recurrent`.
    2. Equal-capacity flat-memory accumulation (`recordEvidence (false, false) false`)
       still blocks critique and fails `IsSIW_Recurrent`.
    3. Earlier fitting participation recording a contrasting witness
       (`recordEvidence (false, false) true = (false, true)`) mechanically enables
       `canCritiqueFromStore` and `IsSIW_Recurrent` (with Core = `{0, 1}`).
    4. Ablating the contrasting witness back to a duplicate (`recordEvidence (false, true) true`
       — same 2-slot capacity) immediately disables critique and collapses `IsSIW_Recurrent`.
    Scope note: ordinary double-loop learning or hypothesis testing can also instantiate
    this contrast-storing mechanism; this is a mechanically derived finite witness, not
    proof of GRF exclusivity. -/
theorem aa4_mechanically_derived_contrast_store_compounding :
    let stInit := (false, false)
    let stFlat := recordEvidence stInit false
    let stFit  := recordEvidence stInit true
    let stAbl  := recordEvidence stFit true
    (¬ canCritiqueFromStore stInit ∧ ¬ IsSIW_Recurrent (storeGovernedStep stInit)) ∧
    (¬ canCritiqueFromStore stFlat ∧ ¬ IsSIW_Recurrent (storeGovernedStep stFlat)) ∧
    (canCritiqueFromStore stFit    ∧   IsSIW_Recurrent (storeGovernedStep stFit)) ∧
    (¬ canCritiqueFromStore stAbl  ∧ ¬ IsSIW_Recurrent (storeGovernedStep stAbl)) := by
  have hNoRec : ∀ st : EvStore, ¬ canCritiqueFromStore st →
      ¬ IsSIW_Recurrent (storeGovernedStep st) := by
    intro st hNoC
    rintro ⟨Core, hCont, x1, _, _, hx1, _, _, _⟩
    rcases hCont x1 hx1 with ⟨y, hStep, _, hNe⟩
    cases hStep with
    | inl h00 => exact hNe (Fin.ext (by rw [h00.1, h00.2]))
    | inr hC  => exact hNoC hC.1
  have hFF : ¬ canCritiqueFromStore (false, false) := fun h => h rfl
  have hTT : ¬ canCritiqueFromStore (true, true)   := fun h => h rfl
  have hFT : canCritiqueFromStore (false, true)    := by unfold canCritiqueFromStore; decide
  refine ⟨⟨hFF, hNoRec (false, false) hFF⟩,
          ⟨hFF, hNoRec (false, false) hFF⟩,
          ⟨hFT, ?_⟩,
          ⟨hTT, hNoRec (true, true) hTT⟩⟩
  refine ⟨fun _ => True, ?_, ?_⟩
  · intro x _
    rcases x with ⟨v, hv⟩
    match v, hv with
    | 0, _ =>
      refine ⟨⟨1, by decide⟩, Or.inr ⟨hFT, ?_⟩, trivial, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
    | 1, _ =>
      refine ⟨⟨0, by decide⟩, Or.inr ⟨hFT, ?_⟩, trivial, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · -- Contrast inside Core: 0 → 1 holds, 1 → 1 does NOT hold!
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial,
      Or.inr ⟨hFT, by decide⟩, ?_⟩
    intro h
    cases h with
    | inl h00 => have := h00.1; dsimp at this; omega
    | inr hNe => exact hNe.2 rfl

-- ============================================================================
-- 7. Hardened AA8 #5: Derived Echo-Chamber Collapse Under Shared Evidence Filter
-- ============================================================================

/-- Shared composition law combining two local inquiry relations `R1, R2` under an
    external-evidence accessibility filter `evFilter`. -/
def composeUnderEvidenceFilter {X : Type} (R1 R2 evFilter : X → X → Prop) (u v : X) : Prop :=
  (R1 u v ∨ R2 u v) ∧ evFilter u v

/-- Correlated blind-spot filter: suppresses all counter-evidence transitions leaving
    the shared consensus state `1` (`v.val = 1` only). -/
def sharedBlindSpotFilter (_u v : Fin 3) : Prop :=
  v.val = 1

/-- Independent-evidence filter: leaves cross-boundary transitions open (`True`). -/
def openEvidenceFilter (_u _v : Fin 3) : Prop :=
  True

/-- **Hardened AA8 #5 Theorem (`0` `Classical.choice`):**
    Under the exact same composition law `composeUnderEvidenceFilter` applied to the two
    locally fitting dyads `localDyad1` and `localDyad2`:
    - Applying `sharedBlindSpotFilter` mechanically forces state `1` into a zero-escape
      sink, destroying global `IsSIW_Recurrent`.
    - Applying `openEvidenceFilter` preserves global `IsSIW_Recurrent`. -/
theorem aa8_derived_echo_chamber_under_shared_evidence_filter :
    ¬ IsSIW_Recurrent (composeUnderEvidenceFilter localDyad1 localDyad2 sharedBlindSpotFilter) ∧
    IsSIW_Recurrent (composeUnderEvidenceFilter localDyad1 localDyad2 openEvidenceFilter) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Core, hCont, x1, _, _, hx1, _, _, _⟩
    -- From x1 ∈ Core, step to y ∈ Core with y.val = 1; then from y, step to z with z.val = 1 → y = z!
    rcases hCont x1 hx1 with ⟨y, hStep1, hy, _⟩
    rcases hCont y hy with ⟨z, hStep2, _, hNe⟩
    exact hNe (Fin.ext (by rw [hStep1.2, hStep2.2]))
  · refine ⟨fun x => x.val = 0 ∨ x.val = 1 ∨ x.val = 2, ?_, ?_⟩
    · intro x hx
      cases hx with
      | inl h0 =>
        refine ⟨⟨1, by decide⟩, ⟨Or.inl (Or.inl ⟨h0, rfl⟩), trivial⟩, Or.inr (Or.inl rfl), ?_⟩
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      | inr h12 =>
        cases h12 with
        | inl h1 =>
          refine ⟨⟨2, by decide⟩, ⟨Or.inr (Or.inl ⟨h1, rfl⟩), trivial⟩, Or.inr (Or.inr rfl), ?_⟩
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        | inr h2 =>
          refine ⟨⟨1, by decide⟩, ⟨Or.inr (Or.inr ⟨h2, rfl⟩), trivial⟩, Or.inr (Or.inl rfl), ?_⟩
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    · refine ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, Or.inr (Or.inl rfl), Or.inl rfl,
        ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), trivial⟩, ?_⟩
      rintro ⟨h, _⟩
      cases h with
      | inl h1 => cases h1 with
        | inl a => have := a.2; dsimp at this; omega
        | inr b => have := b.1; dsimp at this; omega
      | inr h2 => cases h2 with
        | inl a => have := a.1; dsimp at this; omega
        | inr b => have := b.1; dsimp at this; omega

-- ============================================================================
-- 8. Hardened Phase T Dual Construction: Independent Event-History World (Fixes CE127 Gap)
-- ============================================================================

/-- Primitive occurrence types in a zero-state Event-World (Phase T World B style,
    independent of state-machine pullbacks). -/
inductive PartEvent where
  | assistComplete
  | soloVerify
  deriving DecidableEq

/-- An event-history specification defined purely by enabling and mutual conflict among
    occurrences (no primitive state carrier). -/
structure PartEventWorld where
  conflicts : PartEvent → PartEvent → Prop
  enables   : PartEvent → PartEvent → Prop

/-- A two-event occurrence trace `[e1, e2]` is admissible iff `e1` enables `e2` and
    they do not conflict. -/
def admissibleTwoEvent (W : PartEventWorld) (e1 e2 : PartEvent) : Prop :=
  W.enables e1 e2 ∧ ¬ W.conflicts e1 e2

/-- Immediate observable: whether the single completion event `.assistComplete` is
    self-consistent (`¬ conflicts .assistComplete .assistComplete`). -/
def immediateAssistObservable (W : PartEventWorld) : Prop :=
  ¬ W.conflicts .assistComplete .assistComplete

/-- Event-world crutch: `.assistComplete` is self-consistent, yet conflicts with
    `.soloVerify` (suppressing independent verification). -/
def evWorldCrutch : PartEventWorld where
  conflicts e1 e2 := (e1 = .assistComplete ∧ e2 = .soloVerify)
  enables _ _     := True

/-- Event-world scaffold: `.assistComplete` enables `.soloVerify` with zero conflict. -/
def evWorldScaffold : PartEventWorld where
  conflicts _ _ := False
  enables _ _   := True

/-- **Hardened Phase T Dual Theorem (`0` axioms):**
    In a state-free occurrence/conflict world (`PartEventWorld`, independently defined
    from `PartSys`), `evWorldCrutch` and `evWorldScaffold` yield the exact same
    non-trivial immediate completion observable `immediateAssistObservable`, yet diverge
    on whether the independent verification trace `[.assistComplete, .soloVerify]` is
    admissible (`admissibleTwoEvent`). -/
theorem aa8_phase_t_event_history_dual_projection_loss :
    immediateAssistObservable evWorldCrutch ∧
    immediateAssistObservable evWorldScaffold ∧
    admissibleTwoEvent evWorldScaffold .assistComplete .soloVerify ∧
    ¬ admissibleTwoEvent evWorldCrutch .assistComplete .soloVerify := by
  refine ⟨?_, ?_, ⟨trivial, ?_⟩, ?_⟩
  · intro h; exact absurd h.2 (by decide)
  · intro h; exact h
  · intro h; exact h
  · rintro ⟨_, hNoConf⟩
    exact hNoConf ⟨rfl, rfl⟩

-- ============================================================================
-- 9. Hardened AA8 #8: Balanced Positive + Negative Transfer Suite (Fixes CE128 Defect)
-- ============================================================================

def stratConstTrue  (_ : TransferTask) : Bool := true
def stratConstFalse (_ : TransferTask) : Bool := false

/-- **Hardened AA8 #8 Theorem (`0` axioms):**
    Tests 6 balanced tasks (`seenPos/seenNeg`, `nearPos/nearNeg`, `farPos/farNeg`) with
    both `true` and `false` ground truth (`targetContrast`), repairing the positive-only
    defect of `CE128`:
    - `stratConstTrue` fails all 3 negative tasks (`seenNeg`, `nearNeg`, `farNeg`).
    - `stratConstFalse` fails all 3 positive tasks (`seenPos`, `nearPos`, `farPos`).
    - `stratMemoryLookup` passes `seenPos` & `seenNeg` via exact key match, fails unseen
      positives `nearPos` & `farPos`.
    - `stratNearHeuristic` passes seen± and near±, fails `farPos`.
    - `stratRelationalPrinciple` (equivalently any ordinary domain-general inequality rule)
      matches `targetContrast` on all 6 balanced tasks. -/
theorem aa8_balanced_transfer_separates_constant_lookup_heuristic_principle :
    let seenPos := TransferTask.seenPair false true
    let seenNeg := TransferTask.seenPair false false
    let nearPos := TransferTask.nearPair true false
    let nearNeg := TransferTask.nearPair true true
    let farPos  := TransferTask.farNatPair 1 2
    let farNeg  := TransferTask.farNatPair 2 2
    -- Constant baselines fail opposite polarity
    (stratConstTrue  seenNeg ≠ targetContrast seenNeg ∧
     stratConstTrue  nearNeg ≠ targetContrast nearNeg ∧
     stratConstTrue  farNeg  ≠ targetContrast farNeg) ∧
    (stratConstFalse seenPos ≠ targetContrast seenPos ∧
     stratConstFalse nearPos ≠ targetContrast nearPos ∧
     stratConstFalse farPos  ≠ targetContrast farPos) ∧
    -- Memory lookup passes seen±, fails unseen positives nearPos & farPos
    (stratMemoryLookup seenPos = targetContrast seenPos ∧
     stratMemoryLookup seenNeg = targetContrast seenNeg ∧
     stratMemoryLookup nearPos ≠ targetContrast nearPos ∧
     stratMemoryLookup farPos  ≠ targetContrast farPos) ∧
    -- Near heuristic passes seen± and near±, fails farPos
    (stratNearHeuristic seenPos = targetContrast seenPos ∧
     stratNearHeuristic seenNeg = targetContrast seenNeg ∧
     stratNearHeuristic nearPos = targetContrast nearPos ∧
     stratNearHeuristic nearNeg = targetContrast nearNeg ∧
     stratNearHeuristic farPos  ≠ targetContrast farPos) ∧
    -- Domain-general relational inequality passes all 6 balanced tasks
    (stratRelationalPrinciple seenPos = targetContrast seenPos ∧
     stratRelationalPrinciple seenNeg = targetContrast seenNeg ∧
     stratRelationalPrinciple nearPos = targetContrast nearPos ∧
     stratRelationalPrinciple nearNeg = targetContrast nearNeg ∧
     stratRelationalPrinciple farPos  = targetContrast farPos  ∧
     stratRelationalPrinciple farNeg  = targetContrast farNeg) := by
  exact ⟨⟨by decide, by decide, by decide⟩,
         ⟨by decide, by decide, by decide⟩,
         ⟨rfl, rfl, by decide, by decide⟩,
         ⟨rfl, rfl, rfl, rfl, by decide⟩,
         ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end GRF.PhaseAA
