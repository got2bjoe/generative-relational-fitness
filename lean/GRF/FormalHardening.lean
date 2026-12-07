/-
  GRF/FormalHardening.lean

  Phase W+ — Formal Hardening Pass Closing Four Identified Definitional Gaps (CE53–CE56).

  Directly tightens the four formal weaknesses exposed during critical cybernetic review
  of *Wisdom Beyond Substrate* against Phases A–W:
    1. `CE53` (`wplus_ce53_weak_siw_admits_stagnant_loop_refuted_by_strong_siw`):
       Exposes that weak `IsSIW` admits a degenerate stagnant self-loop + isolated vertex
       (`LoopDot`), defines non-trivial core criterion `IsSIW_Strong`, proves `LoopDot` fails
       `IsSIW_Strong`, and re-establishes `IsSIW_Strong` independently across all three
       non-isomorphic substrates (`Cycle3Rel`, `ChemExch`, `TreeStep`) + bijection invariance.
    2. `CE54` (`wplus_ce54_depth_existential_allows_dying_branches_vs_trajectory`):
       Constructs infinitely branching dying-tree `dyingGRF` where depth-existential
       `SustainedInfo` holds (`∀ n`, finite branch of length `n+1`) while ZERO infinite
       continuing trajectories exist (`¬ TrajectorySustainedInfo dyingGRF .root`), and proves
       universally that `TrajectorySustainedInfo` implies both `SustainedInfo` and a
       differentiated `ViableKernel`.
    3. `CE55` (`wplus_ce55_uncoupled_infoorg_vs_coupled_infoorg_and_boundary_compounding`):
       Tightens uncoupled `IsGenuineIntel` (satisfied by trivial constant-output `stagnantIntel`)
       to probe-coupled `IsCoupledInfoOrg`, shows even coupled intelligence can be destructive
       (`coupledDestIntel`), and integrates Phase L2's `(C1)` boundary-fitting requirement (`CE3`)
       for higher-order compounding intelligence.
    4. `CE56` (`wplus_ce56_fixed_rule_tree_bounded_roles_vs_rule_emergent_renewal`):
       Proves `TreeStep` has at most 3 `TreeSameRole` operational classes despite unbounded nodes,
       whereas `ruleEmergGRF` (`Fit k p k' := k' = k + 1 ∧ p ≤ k`) dissolves every stage
       irreversibly, satisfies `TrajectorySustainedInfo`, and strictly unlocks genuinely new
       admissible participations unavailable at every earlier stage (`j < k → ¬ Admissible j k`).
    5. `wplus_hardened_synthesis_bridge`:
       Unites `IsSIW_Strong`, `TrajectorySustainedInfo`, and `IsCoupledInfoOrg` on `ruleEmergGRF`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.Foundations
import GRF.GRFWorldCore
import GRF.AtemporalRenewal
import GRF.CompositionalCatalysisTheory
import GRF.WisdomAndInformation
import GRF.WisdomAndIntelligence
import GRF.SubstrateIndependentWisdom
import GRF.CounterexampleAudit

namespace GRF.FormalHardening

open GRF.Foundations
open GRF.GRFWorldCore
open GRF.AtemporalRenewal
open GRF.CompositionalCatalysisTheory
open GRF.WisdomAndInformation
open GRF.WisdomAndIntelligence
open GRF.SubstrateIndependentWisdom
open GRF.CounterexampleAudit

/-! ### W+1 / CE53: Tightening `IsSIW` to Non-Trivial Generative Core `IsSIW_Strong` -/

/-- Degenerate loop+dot relation: `false` loops silently to `false` while `true` stays isolated. -/
inductive LoopDot : Bool → Bool → Prop
  | selfFalse : LoopDot false false

/-- Hardened substrate-independent relational fitness criterion (`IsSIW_Strong`):
    requires an invariant continuing `Core` that ITSELF contains non-degenerate differentiation
    (`x1, x2 ∈ Core` distinguished by target `y`) AND genuine relational transition (`x ≠ y` in `Core`),
    blocking isolated dead loops (`LoopDot`). -/
def IsSIW_Strong {X : Type} (R : X → X → Prop) : Prop :=
  ∃ Core : X → Prop,
    (∀ x, Core x → ∃ y, R x y ∧ Core y) ∧
    (∃ x1 x2 y, Core x1 ∧ Core x2 ∧ R x1 y ∧ ¬ R x2 y) ∧
    (∃ x y, Core x ∧ Core y ∧ x ≠ y ∧ R x y)

private theorem loopdot_fst_false {a b : Bool} (h : LoopDot a b) : a = false := by cases h; rfl

private theorem cycle3_irrefl {a b : Mode3} (h : Cycle3Rel a b) : a ≠ b := by
  cases h <;> exact Mode3.noConfusion

private theorem chem_irrefl {p q : Nat × Nat} (h : ChemExch p q) : p ≠ q := by
  cases h with
  | l2r a b => intro hEq; exact Nat.not_succ_le_self a (Nat.le_of_eq (congrArg Prod.fst hEq))
  | r2l a b => intro hEq; exact Nat.not_succ_le_self a (Nat.le_of_eq (congrArg Prod.fst hEq).symm)

private theorem tree_left_ne (t : TreeNode) : t.left ≠ t := by
  induction t with
  | root => exact TreeNode.noConfusion
  | left t' ih => intro h; exact ih (TreeNode.left.inj h)
  | right t' _ => exact TreeNode.noConfusion

private theorem tree_right_ne (t : TreeNode) : t.right ≠ t := by
  induction t with
  | root => exact TreeNode.noConfusion
  | left t' _ => exact TreeNode.noConfusion
  | right t' ih => intro h; exact ih (TreeNode.right.inj h)

private theorem tree_irrefl {x y : TreeNode} (h : TreeStep x y) : x ≠ y := by
  cases h with
  | goL => intro hEq; exact tree_left_ne x hEq.symm
  | goR => intro hEq; exact tree_right_ne x hEq.symm

/-- Counterexample CE53 (`0` axioms — Weak `IsSIW` Refuted by `LoopDot`; `IsSIW_Strong` Verified):
    1. `LoopDot` satisfies weak `IsSIW` yet fails `IsSIW_Strong`;
    2. `Cycle3Rel`, `ChemExch`, and `TreeStep` ALL satisfy `IsSIW_Strong`;
    3. `IsSIW_Strong` is universally preserved under relation-preserving bijections. -/
theorem wplus_ce53_weak_siw_admits_stagnant_loop_refuted_by_strong_siw :
    (IsSIW LoopDot ∧ ¬ IsSIW_Strong LoopDot) ∧
    (IsSIW_Strong Cycle3Rel ∧ IsSIW_Strong ChemExch ∧ IsSIW_Strong TreeStep) ∧
    (∀ {X Y : Type} (R1 : X → X → Prop) (R2 : Y → Y → Prop)
      (σ : X → Y) (σInv : Y → X),
      (∀ x, σInv (σ x) = x) →
      (∀ y, σ (σInv y) = y) →
      (∀ x y, R2 (σ x) (σ y) ↔ R1 x y) →
      IsSIW_Strong R1 → IsSIW_Strong R2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨⟨false, false, .selfFalse⟩, ?_, ⟨false, true, false, .selfFalse, fun h => Bool.noConfusion (loopdot_fst_false h)⟩⟩
    intro x ⟨y, hxy⟩
    cases hxy
    exact ⟨false, .selfFalse, false, .selfFalse⟩
  · rintro ⟨_, _, _, ⟨x, y, _, _, hNe, hLoop⟩⟩
    cases hLoop
    exact hNe rfl
  · refine ⟨fun _ => True, ?_, ⟨.m0, .m1, .m1, trivial, trivial, .c01, fun h => cycle3_irrefl h rfl⟩,
      ⟨.m0, .m1, trivial, trivial, Mode3.noConfusion, .c01⟩⟩
    intro x _
    cases x
    · exact ⟨.m1, .c01, trivial⟩
    · exact ⟨.m2, .c12, trivial⟩
    · exact ⟨.m0, .c20, trivial⟩
  · refine ⟨fun p => p = (1, 0) ∨ p = (0, 1), ?_,
      ⟨(1, 0), (0, 1), (0, 1), Or.inl rfl, Or.inr rfl, .l2r 0 0, fun h => chem_irrefl h rfl⟩,
      ⟨(1, 0), (0, 1), Or.inl rfl, Or.inr rfl, fun h => Nat.noConfusion (congrArg Prod.fst h), .l2r 0 0⟩⟩
    intro p hp
    cases hp with
    | inl h10 => rw [h10]; exact ⟨(0, 1), .l2r 0 0, Or.inr rfl⟩
    | inr h01 => rw [h01]; exact ⟨(1, 0), .r2l 0 0, Or.inl rfl⟩
  · refine ⟨fun _ => True, ?_, ⟨.root, .left .root, .left .root, trivial, trivial, .goL .root, fun h => tree_irrefl h rfl⟩,
      ⟨.root, .left .root, trivial, trivial, TreeNode.noConfusion, .goL .root⟩⟩
    intro x _
    exact ⟨.left x, .goL x, trivial⟩
  · intro X Y R1 R2 σ σInv hL hR hPres ⟨Core, hStay, ⟨x1, x2, y0, hx1, hx2, h1, hn1⟩, ⟨xa, xb, hxa, hxb, hNe, hab⟩⟩
    refine ⟨fun y => Core (σInv y), ?_, ⟨σ x1, σ x2, σ y0, ?_, ?_, (hPres x1 y0).mpr h1, ?_⟩,
      ⟨σ xa, σ xb, ?_, ?_, ?_, (hPres xa xb).mpr hab⟩⟩
    · intro y hy
      obtain ⟨xNext, hRx, hxNext⟩ := hStay (σInv y) hy
      refine ⟨σ xNext, ?_, ?_⟩
      · have hb := (hPres (σInv y) xNext).mpr hRx
        rw [hR y] at hb
        exact hb
      · dsimp
        rw [hL xNext]
        exact hxNext
    · dsimp; rw [hL x1]; exact hx1
    · dsimp; rw [hL x2]; exact hx2
    · intro h2; exact hn1 ((hPres x2 y0).mp h2)
    · dsimp; rw [hL xa]; exact hxa
    · dsimp; rw [hL xb]; exact hxb
    · intro hEq
      exact hNe (by calc xa = σInv (σ xa) := (hL xa).symm
        _ = σInv (σ xb) := congrArg σInv hEq
        _ = xb := hL xb)

/-! ### W+2 / CE54: Infinite-Branching Dying Tree vs. Single Continuing Trajectory -/

/-- State space of infinitely branching finite-length tree `dyingGRF`. -/
inductive BranchState
  | root
  | node (branchLen : Nat) (rem : Nat)

/-- Entering branch `k` reaches `.node k k` (terminating after `k` steps at `.node k 0`). -/
inductive DyingFit : BranchState → Option Nat → BranchState → Prop
  | enter (k : Nat) : DyingFit .root (some k) (.node k k)
  | down (k r : Nat) : DyingFit (.node k (r + 1)) (some 0) (.node k r)

def dyingGRF : GRFSpace BranchState (Option Nat) where
  Fit := DyingFit

private theorem reachN_down (k r d : Nat) :
    ReachN dyingGRF d (.node k (r + d)) (.node k r) := by
  induction d with
  | zero => exact ReachN.zero (BranchState.node k r)
  | succ d' ih => exact ReachN.succ (.down k (r + d')) ih

private theorem dying_not_none {s1 s2 : BranchState} {p : Option Nat} (h : DyingFit s1 p s2) : p ≠ none := by
  cases h <;> exact fun hEq => by cases hEq

private theorem dying_from_root {s1 s2 : BranchState} {p : Option Nat}
    (h : DyingFit s1 p s2) (h1 : s1 = .root) : ∃ k, s2 = .node k k := by
  cases h with
  | enter k => exact ⟨k, rfl⟩
  | down _ _ => exact BranchState.noConfusion h1

private theorem dying_from_node_zero {s1 s2 : BranchState} {p : Option Nat} {k : Nat}
    (h : DyingFit s1 p s2) (h1 : s1 = .node k 0) : False := by
  cases h with
  | enter _ => exact BranchState.noConfusion h1
  | down _ r => exact Nat.noConfusion (BranchState.node.inj h1).2

private theorem dying_from_node_succ {s1 s2 : BranchState} {p : Option Nat} {k r' : Nat}
    (h : DyingFit s1 p s2) (h1 : s1 = .node k (r' + 1)) : s2 = .node k r' := by
  cases h with
  | enter _ => exact BranchState.noConfusion h1
  | down k2 r2 =>
    have ⟨hk, hr⟩ := BranchState.node.inj h1
    have hr' := Nat.succ.inj hr
    rw [hk, hr']

private theorem no_inf_from_node (traj : Nat → BranchState)
    (hStep : ∀ n, ∃ p, dyingGRF.Fit (traj n) p (traj (n + 1))) (k : Nat) :
    ∀ r t0, traj t0 = .node k r → False := by
  intro r
  induction r with
  | zero =>
    intro t0 ht0
    obtain ⟨p, hFit⟩ := hStep t0
    exact dying_from_node_zero hFit ht0
  | succ r' ih =>
    intro t0 ht0
    obtain ⟨p, hFit⟩ := hStep t0
    exact ih (t0 + 1) (dying_from_node_succ hFit ht0)

/-- Single-history sustained informational differentiation: guarantees an actual unending
    trajectory `traj : Nat → W` differentiating participations at every single step. -/
def TrajectorySustainedInfo {W P : Type} (G : GRFSpace W P) (w0 : W) : Prop :=
  ∃ traj : Nat → W,
    traj 0 = w0 ∧
    ∀ n : Nat, (∃ p, G.Fit (traj n) p (traj (n + 1))) ∧
               (∃ p q, Differentiates G (traj n) p q)

private theorem reachN_traj {W P : Type} (G : GRFSpace W P) (traj : Nat → W)
    (hStep : ∀ n, ∃ p, G.Fit (traj n) p (traj (n + 1))) :
    ∀ (d t0 : Nat), ReachN G d (traj t0) (traj (t0 + d)) := by
  intro d
  induction d with
  | zero =>
    intro t0
    exact ReachN.zero (traj t0)
  | succ d' ih =>
    intro t0
    obtain ⟨p, hFit⟩ := hStep t0
    have hRest := ih (t0 + 1)
    have hIdx : t0 + 1 + d' = t0 + (d' + 1) := Nat.add_right_comm t0 1 d' ▸ rfl
    have hReachSucc : ReachN G (d' + 1) (traj t0) (traj (t0 + 1 + d')) :=
      ReachN.succ hFit hRest
    rw [hIdx] at hReachSucc
    exact hReachSucc

/-- Counterexample CE54 (`0` axioms — Depth-Existential `SustainedInfo` Strictly Weaker Than `TrajectorySustainedInfo`):
    1. `dyingGRF` satisfies weak depth-existential `SustainedInfo dyingGRF .root` (branches of
       arbitrary length exist);
    2. Yet ZERO infinite continuing histories start at `.root` (`¬ TrajectorySustainedInfo dyingGRF .root`);
    3. Every `TrajectorySustainedInfo G w0` strictly implies BOTH `SustainedInfo G w0` AND an explicit
       differentiated `ViableKernel` along `traj`. -/
theorem wplus_ce54_depth_existential_allows_dying_branches_vs_trajectory :
    (SustainedInfo dyingGRF .root ∧ ¬ TrajectorySustainedInfo dyingGRF .root) ∧
    (∀ {W P : Type} (G : GRFSpace W P) (w0 : W),
      TrajectorySustainedInfo G w0 →
      SustainedInfo G w0 ∧
      ∃ S : W → Prop, S w0 ∧ ViableKernel G S ∧ (∀ w, S w → ∃ p q, Differentiates G w p q)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n
    cases n with
    | zero =>
      refine ⟨BranchState.root, some 0, none, ReachN.zero BranchState.root, BranchState.node 0 0, .enter 0, fun h => dying_not_none h rfl⟩
    | succ d =>
      have hDown := reachN_down (d + 1) 1 d
      rw [Nat.add_comm 1 d] at hDown
      have hReach : ReachN dyingGRF (d + 1) BranchState.root (BranchState.node (d + 1) 1) :=
        ReachN.succ (.enter (d + 1)) hDown
      refine ⟨BranchState.node (d + 1) 1, some 0, none, hReach, BranchState.node (d + 1) 0, .down (d + 1) 0, fun h => dying_not_none h rfl⟩
  · rintro ⟨traj, h0, hStep⟩
    obtain ⟨p, hFit0⟩ := (hStep 0).1
    obtain ⟨k, h1⟩ := dying_from_root hFit0 h0
    exact no_inf_from_node traj (fun n => (hStep n).1) k k 1 h1
  · intro W P G w0 ⟨traj, h0, hStep⟩
    refine ⟨?_, fun w => ∃ n : Nat, traj n = w, ⟨0, h0⟩, ?_, ?_⟩
    · intro n
      obtain ⟨p, q, hDiff⟩ := (hStep n).2
      have hRn := reachN_traj G traj (fun k => (hStep k).1) n 0
      rw [h0, Nat.zero_add] at hRn
      exact ⟨traj n, p, q, hRn, hDiff⟩
    · rintro w ⟨n, rfl⟩
      obtain ⟨p, hFit⟩ := (hStep n).1
      exact ⟨p, traj (n + 1), hFit, ⟨n + 1, rfl⟩⟩
    · rintro w ⟨n, rfl⟩
      exact (hStep n).2

/-! ### W+3 / CE55: Probe-Coupled Intelligence `IsCoupledInfoOrg` & Boundary Compounding `(C1)` -/

/-- Probe-coupled informational organization: `op` produces outputs that actually realize
    differentiable `probe` values (`probe z1 ≠ probe z2`), preventing inert/uncoupled pairing. -/
def IsCoupledInfoOrg {X O : Type} (org : InfoOrg X O) : Prop :=
  ∃ x1 y1 z1 x2 y2 z2,
    org.op x1 y1 = some z1 ∧ org.op x2 y2 = some z2 ∧ org.probe z1 ≠ org.probe z2

/-- Probe-coupled yet destructive `InfoOrg`: produces BOTH `.b` (`true`) and dead `.sink` (`false`). -/
def coupledDestOp : DestNode → DestNode → Option DestNode
  | .a, _ => some .b
  | .b, _ => some .sink
  | .sink, _ => none

def coupledDestIntel : InfoOrg DestNode Bool where
  probe := destProbe
  op := coupledDestOp

/-- Counterexample CE55 (`0` axioms — Uncoupled `IsGenuineIntel` vs. `IsCoupledInfoOrg` & `(C1)` Boundary Fitting):
    1. Every `IsCoupledInfoOrg` satisfies `IsGenuineIntel`;
    2. `stagnantIntel` satisfies weak `IsGenuineIntel` yet fails `IsCoupledInfoOrg` (`CE55`);
    3. Even probe-coupled `coupledDestIntel` can destroy continuation (`¬ HasFuture` at `.sink`);
    4. Higher-order compounding into role-level organization fails without boundary compatibility `(C1)` (`CE3`). -/
theorem wplus_ce55_uncoupled_infoorg_vs_coupled_infoorg_and_boundary_compounding :
    (∀ {X O : Type} (org : InfoOrg X O), IsCoupledInfoOrg org → IsGenuineIntel org) ∧
    (IsGenuineIntel stagnantIntel ∧ ¬ IsCoupledInfoOrg stagnantIntel) ∧
    (IsCoupledInfoOrg coupledDestIntel ∧
      (coupledDestIntel.op .b .b = some .sink ∧ ¬ HasFuture destructiveGRF .sink)) ∧
    ¬ OriginalWeakCompoundingClaim := by
  refine ⟨?_, ?_, ?_, ce3_weak_partial_congruence_insufficient.2⟩
  · intro X O org ⟨_, _, z1, _, _, z2, _, _, hNe⟩
    refine ⟨⟨z1, z2, hNe⟩, ?_⟩
    exact ⟨_, _, z1, ‹_›⟩
  · refine ⟨⟨⟨false, true, Bool.noConfusion⟩, ⟨false, false, false, rfl⟩⟩, ?_⟩
    rintro ⟨x1, y1, z1, x2, y2, z2, h1, h2, hNe⟩
    have hz1 : z1 = false := (Option.some.inj h1).symm
    have hz2 : z2 = false := (Option.some.inj h2).symm
    subst hz1; subst hz2
    exact hNe rfl
  · refine ⟨⟨.a, .a, .b, .b, .b, .sink, rfl, rfl, Bool.noConfusion⟩, rfl, ?_⟩
    rintro ⟨_, _, h⟩
    cases h

/-! ### W+4 / CE56: Fixed-Rule Bounded Roles (`TreeStep`) vs. Rule-Emergent Renewal -/

/-- Rule-emergent transition system over natural operational stages:
    stage `k` unlocks admissible participation `p ≤ k` and transitions to `k + 1` with NO fixed cap. -/
def ruleEmergGRF : GRFSpace Nat Nat where
  Fit k p k' := k' = k + 1 ∧ p ≤ k

private theorem reachN_ruleEmerg_strict_gt {k u v : Nat}
    (h : ReachN ruleEmergGRF k u v) (hk : 1 ≤ k) : u < v := by
  induction h with
  | zero _ => exact absurd hk (Nat.not_succ_le_zero 0)
  | @succ n x y z p hf hRest ih =>
    have hlt : x < y := by rw [hf.1]; exact Nat.lt_succ_self x
    cases hRest with
    | zero _ => exact hlt
    | succ _ _ => exact Nat.lt_trans hlt (ih (Nat.succ_le_succ (Nat.zero_le _)))

/-- Counterexample CE56 (`0` axioms — Fixed-Rule `TreeStep` Has 3 Operational Classes vs. `ruleEmergGRF` Unbounded Condition Expansion):
    1. Every `.left u` in `TreeNode` shares the exact same operational role `TreeSameRole (.left u) (.left .root)`,
       and every `.right u` shares `TreeSameRole (.right u) (.right .root)` (at most 3 classes under a fixed rule);
    2. By contrast, `ruleEmergGRF`:
       - dissolves every stage irreversibly (`∀ n k, ¬ ReachN ruleEmergGRF (n + 1) k k`),
       - sustains an explicit infinite differentiating trajectory (`TrajectorySustainedInfo ruleEmergGRF 1`), AND
       - strictly expands conditions of possibility (`j < k → Admissible ruleEmergGRF k k ∧ ¬ Admissible ruleEmergGRF j k`). -/
theorem wplus_ce56_fixed_rule_tree_bounded_roles_vs_rule_emergent_renewal :
    ((∀ u : TreeNode, TreeSameRole (.left u) (.left .root)) ∧
     (∀ u : TreeNode, TreeSameRole (.right u) (.right .root))) ∧
    ((∀ n k : Nat, ¬ ReachN ruleEmergGRF (n + 1) k k) ∧
     TrajectorySustainedInfo ruleEmergGRF 1 ∧
     (∀ j k : Nat, j < k → Admissible ruleEmergGRF k k ∧ ¬ Admissible ruleEmergGRF j k)) := by
  refine ⟨⟨fun u => .sameLeft u .root, fun u => .sameRight u .root⟩, ?_, ?_, ?_⟩
  · intro n k hLoop
    exact Nat.lt_irrefl k (reachN_ruleEmerg_strict_gt hLoop (Nat.succ_le_succ (Nat.zero_le n)))
  · refine ⟨fun n => n + 1, rfl, ?_⟩
    intro n
    refine ⟨⟨0, rfl, Nat.zero_le _⟩, 0, n + 2, n + 1 + 1, ⟨rfl, Nat.zero_le _⟩, ?_⟩
    rintro ⟨_, hLe⟩
    exact Nat.not_succ_le_self (n + 1) hLe
  · intro j k hLt
    refine ⟨⟨k + 1, rfl, Nat.le_refl k⟩, ?_⟩
    rintro ⟨_, _, hLe⟩
    exact Nat.not_le_of_gt hLt hLe

/-- W+5 (`0` axioms — Unified Bridge Across All Four Hardened Criteria):
    `ruleEmergGRF`'s transition incidence (`fun k k' => k' = k + 1`) satisfies `IsSIW_Strong`,
    and `ruleEmergGRF` sustains `TrajectorySustainedInfo ruleEmergGRF 1` while `coupledDestIntel`
    demonstrates that even probe-coupled `InfoOrg` separates evaluatively from `IsSIW_Strong`. -/
theorem wplus_hardened_synthesis_bridge :
    IsSIW_Strong (fun k k' : Nat => k' = k + 1) ∧
    TrajectorySustainedInfo ruleEmergGRF 1 ∧
    (IsCoupledInfoOrg coupledDestIntel ∧ ¬ HasFuture destructiveGRF .sink) := by
  refine ⟨⟨fun _ => True, fun k _ => ⟨k + 1, rfl, trivial⟩,
      ⟨0, 1, 1, trivial, trivial, rfl, fun h => Nat.noConfusion (Nat.succ.inj h)⟩,
      ⟨0, 1, trivial, trivial, Nat.noConfusion, rfl⟩⟩,
    wplus_ce56_fixed_rule_tree_bounded_roles_vs_rule_emergent_renewal.2.2.1,
    wplus_ce55_uncoupled_infoorg_vs_coupled_infoorg_and_boundary_compounding.2.2.1.1,
    wplus_ce55_uncoupled_infoorg_vs_coupled_infoorg_and_boundary_compounding.2.2.1.2.2⟩

end GRF.FormalHardening
