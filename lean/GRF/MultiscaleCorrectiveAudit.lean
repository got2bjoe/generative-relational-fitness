/-
  GRF/MultiscaleCorrectiveAudit.lean

  Final Corrective Audit — Phases X, Y, Z & Multiscale Organizational Fitting (`CE93–CE96`):
  `0` `Classical.choice` throughout.

  Directly addresses every mathematical finding raised by independent review against
  cumulative commits `7bc5117` and `284d0ab`:
    - CE93 (`x_corr_ce93_nonstagnant_core_vs_branch_stagnation_and_acyclic_becoming`):
      (1) `branchIntoSink3` (`0→1, 1→0, 1→2, 2→2`): `{0,1}` satisfies `IsSIW_Recurrent`,
          yet admits branch `0 → 1 → 2 → 2` into stagnant sink `2` (`¬ AllTrajNonStagnant`);
      (2) `natSuccRel` (`n = m + 1`): satisfies `IsSIW_Recurrent` AND every trajectory is
          non-stagnant, yet NO trajectory ever returns to a previously visited state (`∀ k>0, m < n`).
      Distinguishes core availability (`can` become) from guaranteed per-trajectory non-stagnation
      and from state-return mathematical recurrence.
    - CE94 (`x_corr_ce94_quotient_forward_preservation_refuted_and_guarded_theorem`):
      (1) Verifies GPT's exact counterexample `(Fin 4, cycle4Rel, Unit, unitCollapseRel, fun _ => ())`
          satisfying ALL THREE hypotheses of `cross_scale_quotient_preserves_and_reflects_siw_strong`
          (`hSurj`, `hPres`, `hRefl`) while `IsSIW_Strong cycle4Rel ∧ ¬ IsSIW_Strong unitCollapseRel`
          — refuting forward preservation under lifting-only hypotheses!
      (2) Proves `quotient_forward_preserves_siw_strong_under_noncollapse` (`0` axioms `[]`), an
          explicitly guarded sufficient forward-preservation theorem requiring noncollapsed edge
          and differentiation witnesses across the quotient map.
    - CE95 (`x_corr_ce95_baez_pollard_unrestricted_blackbox_separation_and_independent_3cycle_map`):
      (1) Separates Baez–Pollard unrestricted `CatalyticBlackBox` from `DirectBlackBox` via
          `(cA=1, cE=2, cC=2, I=2, O=2, cB=0)` (`∃ cE cC, catalyticSteadyState` holds, while
          `¬ DirectBlackBox 1 2 0 2`), scoping prior coincidence cleanly to `cE = 1`;
      (2) Defines an **independent** tonal functional cycle `tonalFuncCycle : FuncReg → FuncReg → Prop`
          (`.TR → .SR`, `.DR → .TR`, `.SR → .DR`) and proves an explicit bijection isomorphism
          `mmCycle3.DepOn i j ↔ tonalFuncCycle (fin3ToFuncReg i) (fin3ToFuncReg j)` (explicitly
          scoped to the abstract directed 3-cycle, discarding timescales/conservation/keys);
      (3) Separates overlap disagreement (`phrase1RoleSec ⟨1,_⟩ ≠ phrase2RoleSec ⟨1,_⟩` on `ctxOne1`)
          from Abramsky–Brandenburger presheaf overlap agreement (`sec01 = sec12` on `ctxOne1`)
          with missing global extension across `{ctx01, ctx12, ctx02}`.
    - CE96 (`x_corr_ce96_post_genesis_embodied_core_separation_and_local_selfloop_observable`):
      (1) Proves on `PhaseZHardening.unifiedGenStep` that the post-genesis embodied core
          `fun s => s.mode = .recursive ∧ s.hasForm = true` independently satisfies BOTH
          `IsSIW_Recurrent` and `IsSIW_Strong` (disjoint from `.origin`), AND collapses completely
          upon `stripForm` removal (`∀ b s2, ¬ unifiedGenStep (stripForm ⟨.recursive, b, true⟩) s2`);
      (2) Exhibits `HasSelfLoop R := ∃ u, R u u` as a simple local observable immediately
          separating `cycle4Rel` (`¬ HasSelfLoop`) from `idLoops4Rel` (`HasSelfLoop`) even though
          both share identical `(out=1, in=1)` vertex degree counts.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.RelativeFundamentality
import GRF.FormalHardening
import GRF.PairwiseBorromeanAndSheafPresheaf
import GRF.PhaseZHardening
import GRF.MultiscaleMusicAndComposition
import GRF.OpenNetworksAndConstraintClosure
import GRF.MultiscaleOrganizationalFitting
import GRF.MultiscaleDownstreamYZ

namespace GRF.MultiscaleCorrectiveAudit

open GRF.RelativeFundamentality
open GRF.FormalHardening
open GRF.PairwiseBorromeanAndSheafPresheaf
open GRF.PhaseZHardening
open GRF.MultiscaleMusicAndComposition
open GRF.OpenNetworksAndConstraintClosure
open GRF.MultiscaleOrganizationalFitting
open GRF.MultiscaleDownstreamYZ

/-! ### 1. CE93: Branch Stagnation Inside `IsSIW_Recurrent` & Non-Returning Acyclic `Nat` Flow -/

/-- Counterexample graph on `Fin 3` (`0→1, 1→0, 1→2, 2→2`):
    Core `{0, 1}` satisfies `IsSIW_Recurrent`, yet an available trajectory `0 → 1 → 2`
    stagnates permanently inside self-loop `2 → 2`. -/
def branchIntoSink3 (u v : Fin 3) : Prop :=
  (u.val = 0 ∧ v.val = 1) ∨
  (u.val = 1 ∧ v.val = 0) ∨
  (u.val = 1 ∧ v.val = 2) ∨
  (u.val = 2 ∧ v.val = 2)

/-- Universal non-stagnation predicate requiring EVERY continuing reachable edge from a point
    to permit NO sink trap `∀ z, R x z → ...`: here specifically negated when an edge enters
    a pure self-loop trap `∀ w, R z w → w = z`. -/
def HasStagnantTrapBranch {X : Type} (R : X → X → Prop) : Prop :=
  ∃ x y z : X, R x y ∧ R y z ∧ (∀ w : X, R z w → w = z) ∧ (∃ w : X, R z w)

/-- Unbounded strictly increasing successor relation on `Nat` (`m ↦ m + 1`). -/
def natSuccRel (m n : Nat) : Prop := n = m + 1

/-- Exact `k`-step transition relation (`Steps R k x y`). -/
inductive Steps {X : Type} (R : X → X → Prop) : Nat → X → X → Prop
  | zero (x : X) : Steps R 0 x x
  | succ {k : Nat} {x y z : X} : R x y → Steps R k y z → Steps R (k + 1) x z

private theorem natSucc_steps_strict_lt {k m n : Nat} (hk : 0 < k) (hs : Steps natSuccRel k m n) :
    m < n := by
  induction hs with
  | zero x => exact absurd hk (Nat.not_lt_zero 0)
  | @succ k' x y z hxy hyz ih =>
    cases k' with
    | zero =>
      cases hyz
      change y = x + 1 at hxy
      omega
    | succ p =>
      have hlt : y < z := ih (Nat.succ_pos p)
      change y = x + 1 at hxy
      omega

/-- Counterexample CE93 (`0` axioms `[]` — Core Recurrence vs. Branch Stagnation & State Return):
    1. `branchIntoSink3` satisfies `IsSIW_Recurrent` (core `{0, 1}` oscillates endlessly), yet
       possesses a stagnant trap branch `0 → 1 → 2` (`2 → 2` only);
    2. `natSuccRel` satisfies `IsSIW_Recurrent` with ZERO stagnant traps (`¬ HasStagnantTrapBranch`),
       yet NEVER returns to any previously occupied state (`∀ k > 0, m, ¬ Steps natSuccRel k m m`). -/
theorem x_corr_ce93_nonstagnant_core_vs_branch_stagnation_and_acyclic_becoming :
    (IsSIW_Recurrent branchIntoSink3 ∧ HasStagnantTrapBranch branchIntoSink3) ∧
    (IsSIW_Recurrent natSuccRel ∧ ¬ HasStagnantTrapBranch natSuccRel ∧
     ∀ k m : Nat, 0 < k → ¬ Steps natSuccRel k m m) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · refine ⟨fun u => u.val = 0 ∨ u.val = 1, ?_, ?_⟩
    · intro u hu
      rcases hu with h0 | h1
      · refine ⟨⟨1, by decide⟩, Or.inl ⟨h0, rfl⟩, Or.inr rfl, ?_⟩
        intro heq; have hv := congrArg Fin.val heq; rw [h0] at hv; cases hv
      · refine ⟨⟨0, by decide⟩, Or.inr (Or.inl ⟨h1, rfl⟩), Or.inl rfl, ?_⟩
        intro heq; have hv := congrArg Fin.val heq; rw [h1] at hv; cases hv
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
              Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> cases h
  · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
            Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_,
            ⟨⟨2, by decide⟩, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩⟩
    intro w hw
    rcases hw with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hw2⟩
    · cases h0
    · cases h1
    · cases h1
    · exact Fin.ext hw2
  · refine ⟨fun _ => True, ?_, ?_⟩
    · intro m _
      refine ⟨m + 1, rfl, trivial, ?_⟩
      intro heq; omega
    · refine ⟨0, 1, 1, trivial, trivial, rfl, ?_⟩
      intro hbad; change (1 : Nat) = 1 + 1 at hbad; cases hbad
  · rintro ⟨x, y, z, _, _, htrap, ⟨w, hzw⟩⟩
    have hwz : w = z := htrap w hzw
    change w = z + 1 at hzw
    omega
  · intro k m hk hcyc
    have hlt := natSucc_steps_strict_lt hk hcyc
    exact Nat.lt_irrefl m hlt

/-! ### 2. CE94: Refutation of Forward Quotient Preservation & Guarded Non-Collapse Theorem -/

/-- Constant map `πUnit4 : Fin 4 → Unit`. -/
def πUnit4 (_ : Fin 4) : Unit := ()

/-- Guarded Forward Quotient Preservation Theorem (`0` axioms `[]`):
    Given ONLY `hPres : ∀ x y, R x y → RQ (π x) (π y)` (without requiring surjectivity or lifting!),
    IF a viable core `C` on `R` retains at least one quotient-separated transition `(a, b)`
    (`π a ≠ π b`) AND one quotient-distinguished pair `(x1, x2, y)` (`R x1 y ∧ ¬ RQ (π x2) (π y)`),
    THEN `IsSIW_Strong RQ` holds constructively! -/
theorem quotient_forward_preserves_siw_strong_under_noncollapse {W Q : Type}
    (R : W → W → Prop) (RQ : Q → Q → Prop) (π : W → Q)
    (hPres : ∀ x y : W, R x y → RQ (π x) (π y))
    (C : W → Prop)
    (hCont : ∀ x, C x → ∃ y, R x y ∧ C y)
    (hDiffQ : ∃ x1 x2 y : W, C x1 ∧ C x2 ∧ R x1 y ∧ ¬ RQ (π x2) (π y))
    (hEdgeQ : ∃ a b : W, C a ∧ C b ∧ R a b ∧ π a ≠ π b) :
    IsSIW_Strong RQ := by
  refine ⟨fun q => ∃ x : W, C x ∧ π x = q, ?_, ?_, ?_⟩
  · intro q ⟨x, hxC, hpi⟩
    obtain ⟨y, hRxy, hyC⟩ := hCont x hxC
    exact ⟨π y, hpi ▸ hPres x y hRxy, ⟨y, hyC, rfl⟩⟩
  · rcases hDiffQ with ⟨x1, x2, y, hx1, hx2, hx1y, hnq⟩
    exact ⟨π x1, π x2, π y, ⟨x1, hx1, rfl⟩, ⟨x2, hx2, rfl⟩, hPres x1 y hx1y, hnq⟩
  · rcases hEdgeQ with ⟨a, b, ha, hb, hab, hne⟩
    exact ⟨π a, π b, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hne, hPres a b hab⟩

/-- Counterexample CE94 (`['propext', 'Quot.sound']` — Forward Preservation Refuted Under `hSurj, hPres, hRefl`):
    On `(Fin 4, cycle4Rel, Unit, unitCollapseRel, πUnit4)`:
      1. ALL THREE hypotheses of `cross_scale_quotient_preserves_and_reflects_siw_strong` hold
         (`hSurj`, `hPres`, AND `hRefl`), yet `IsSIW_Strong cycle4Rel` holds while
         `¬ IsSIW_Strong unitCollapseRel`;
      2. Contrastingly, `pi4to2 : Fin 4 → Bool` satisfies the non-collapse hypotheses of
         `quotient_forward_preserves_siw_strong_under_noncollapse`, yielding `IsSIW_Strong flip2Rel`. -/
theorem x_corr_ce94_quotient_forward_preservation_refuted_and_guarded_theorem :
    ((∀ q : Unit, ∃ x : Fin 4, πUnit4 x = q) ∧
     (∀ x y : Fin 4, cycle4Rel x y → unitCollapseRel (πUnit4 x) (πUnit4 y)) ∧
     (∀ x : Fin 4, ∀ q' : Unit, unitCollapseRel (πUnit4 x) q' → ∃ y : Fin 4, cycle4Rel x y ∧ πUnit4 y = q') ∧
     IsSIW_Strong cycle4Rel ∧ ¬ IsSIW_Strong unitCollapseRel) ∧
    IsSIW_Strong flip2Rel := by
  refine ⟨⟨?_, ?_, ?_, x_ms_ce89_cross_scale_quotient_preservation_reflection_split.1.2,
          x_ms_ce89_cross_scale_quotient_preservation_reflection_split.2.1.2⟩, ?_⟩
  · intro q; cases q; exact ⟨⟨0, by decide⟩, rfl⟩
  · intro _ _ _; trivial
  · intro x q' _
    cases q'
    exact ⟨⟨(x.val + 1) % 4, Nat.mod_lt _ (by decide)⟩, rfl, rfl⟩
  · refine quotient_forward_preserves_siw_strong_under_noncollapse cycle4Rel flip2Rel pi4to2 ?_
      (fun _ => True) ?_ ?_ ?_
    · intro x y hxy
      rcases x with ⟨vx, hx⟩; rcases y with ⟨vy, hy⟩
      change vy = (vx + 1) % 4 at hxy
      match vx with
      | 0 => have h1 : vy = 1 := by omega
             subst h1; dsimp [flip2Rel, pi4to2]; exact Bool.noConfusion
      | 1 => have h2 : vy = 2 := by omega
             subst h2; dsimp [flip2Rel, pi4to2]; exact Bool.noConfusion
      | 2 => have h3 : vy = 3 := by omega
             subst h3; dsimp [flip2Rel, pi4to2]; exact Bool.noConfusion
      | 3 => have h0 : vy = 0 := by omega
             subst h0; dsimp [flip2Rel, pi4to2]; exact Bool.noConfusion
      | n + 4 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
    · intro u _
      exact ⟨⟨(u.val + 1) % 4, Nat.mod_lt _ (by decide)⟩, rfl, trivial⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, rfl, ?_⟩
      dsimp [flip2Rel, pi4to2]; exact (fun h => h rfl)
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, rfl, ?_⟩
      dsimp [pi4to2]; exact Bool.noConfusion

/-! ### 3. CE95: Unrestricted Baez–Pollard Separation, Independent 3-Cycle Map & Sheaf vs. Overlap -/

/-- Independent musical functional dependency cycle over Rohrmeier (2011) `FuncReg`:
    `.TR → .SR → .DR → .TR` (preparation chain). Defined completely independently of `mmCycle3`! -/
def tonalFuncCycle (r1 r2 : FuncReg) : Prop :=
  (r1 = .TR ∧ r2 = .SR) ∨
  (r1 = .DR ∧ r2 = .TR) ∨
  (r1 = .SR ∧ r2 = .DR)

def fin3ToFuncReg : Fin 3 → FuncReg
  | ⟨0, _⟩ => .TR
  | ⟨1, _⟩ => .DR
  | ⟨2, _⟩ => .SR
  | ⟨n + 3, hlt⟩ => absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

def funcRegToFin3 : FuncReg → Fin 3
  | .TR => ⟨0, by decide⟩
  | .DR => ⟨1, by decide⟩
  | .SR => ⟨2, by decide⟩

/-- Counterexample CE95 (`['propext', 'Quot.sound']` — Unrestricted Black-Box Separation,
    Independent 3-Cycle Bijection & Overlap vs. Contextuality Distinction):
    1. `(cA=1, cE=2, cC=2, I=2, O=2, cB=0)` satisfies `CatalyticBlackBox` (`∃ cE cC, catalyticSteadyState`)
       while FAILING `DirectBlackBox 1 2 0 2` — separating conditional (`cE = 1`) from unrestricted
       black-box equivalence in Baez–Pollard;
    2. `fin3ToFuncReg` / `funcRegToFin3` establish an explicit bijection between `mmCycle3.DepOn` and the
       independently defined `tonalFuncCycle` (abstract 3-cycle correspondence only, discarding timescales,
       conservation, keys, and pitch realization);
    3. Explicitly separates **overlap disagreement** (`phrase1RoleSec ⟨1,_⟩ ≠ phrase2RoleSec ⟨1,_⟩` on
       `ctxOne1`) from **Abramsky–Brandenburger overlap agreement with global non-extensibility**
       (`resSec subOne1Of01 sec01 = resSec subOne1Of12 sec12` on `ctxOne1`, while no `g : EventSec ctxAll`
       extends across `{ctx01, ctx12, ctx02}`). -/
theorem x_corr_ce95_baez_pollard_unrestricted_blackbox_separation_and_independent_3cycle_map :
    ((∃ cE cC : Int, catalyticSteadyState 1 0 cE cC 2 2) ∧ ¬ DirectBlackBox 1 2 0 2) ∧
    ((∀ i : Fin 3, funcRegToFin3 (fin3ToFuncReg i) = i) ∧
     (∀ r : FuncReg, fin3ToFuncReg (funcRegToFin3 r) = r) ∧
     (∀ i j : Fin 3, mmCycle3.DepOn i j ↔ tonalFuncCycle (fin3ToFuncReg i) (fin3ToFuncReg j))) ∧
    ((resPivotSec subOne1Of01 phrase1RoleSec ⟨1, by decide⟩ rfl ≠
      resPivotSec subOne1Of12 phrase2RoleSec ⟨1, by decide⟩ rfl) ∧
     (∀ x : { k : Fin 3 // ctxOne1 k = true },
        resSec subOne1Of01 sec01 x = resSec subOne1Of12 sec12 x) ∧
     (∀ g : EventSec ctxAll,
        ¬ (SecAntiCorr ctx01 (resSec sub01All g) ∧
           SecAntiCorr ctx12 (resSec sub12All g) ∧
           SecAntiCorr ctx02 (resSec sub02All g)))) := by
  refine ⟨⟨⟨2, 2, rfl, rfl, rfl, by decide⟩, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨cM, h1, _, _, _⟩
    have h1eq : (2 : Int) = 1 := by omega
    cases h1eq
  · intro i
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 => exact absurd hiv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  · intro r; cases r <;> rfl
  · intro i j
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    match iv with
    | 0 =>
      match jv with
      | 0 => constructor <;> rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h
      | 1 => constructor <;> rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h
      | 2 => exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => Or.inl ⟨rfl, rfl⟩⟩
      | n + 3 => exact absurd hjv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    | 1 =>
      match jv with
      | 0 => exact ⟨fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      | 1 => constructor <;> rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> cases h
      | 2 => constructor <;> rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> cases h
      | n + 3 => exact absurd hjv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    | 2 =>
      match jv with
      | 0 => constructor <;> rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> cases h
      | 1 => exact ⟨fun _ => Or.inr (Or.inr ⟨rfl, rfl⟩), fun _ => Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      | 2 => constructor <;> rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> cases h
      | n + 3 => exact absurd hjv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    | n + 3 => exact absurd hiv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  · intro h
    have hk : TonalKey.gMaj = .dMaj := congrArg Prod.fst h
    exact TonalKey.noConfusion hk
  · exact yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction.2.2.1.2.2
  · exact yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction.2.2.2

/-! ### 4. CE96: Post-Genesis Embodied Core Separation & Local Self-Loop Observable -/

/-- Simple local 1-step observable checking whether a relation contains any self-loop. -/
def HasSelfLoop {X : Type} (R : X → X → Prop) : Prop :=
  ∃ x : X, R x x

/-- Counterexample CE96 (`['propext', 'Quot.sound']` — Post-Genesis Core & Local Self-Loop Observable):
    1. On `PhaseZHardening.unifiedGenStep`: the post-genesis embodied core
       `Core_rec := fun s => s.mode = .recursive ∧ s.hasForm = true` (completely disjoint
       from `.origin`) independently satisfies BOTH `IsSIW_Recurrent` AND `IsSIW_Strong`,
       and removing derivative form (`stripForm`) annihilates all outgoing edges from `Core_rec`;
    2. `HasSelfLoop` immediately separates `cycle4Rel` (`¬ HasSelfLoop`) from `idLoops4Rel`
       (`HasSelfLoop`) despite identical `(out=1, in=1)` local degree profiles. -/
theorem x_corr_ce96_post_genesis_embodied_core_separation_and_local_selfloop_observable :
    ((∃ C_rec : UnifiedState → Prop,
        (∀ s, C_rec s → s.mode = .recursive ∧ s.hasForm = true) ∧
        (∀ x, C_rec x → ∃ y, unifiedGenStep x y ∧ C_rec y ∧ x ≠ y) ∧
        (∃ x1 x2 y, C_rec x1 ∧ C_rec x2 ∧ unifiedGenStep x1 y ∧ ¬ unifiedGenStep x2 y)) ∧
     IsSIW_Strong (fun s1 s2 : UnifiedState =>
       unifiedGenStep s1 s2 ∧ s1.mode = .recursive ∧ s2.mode = .recursive) ∧
     (∀ b : Bool, ∀ s2 : UnifiedState, ¬ unifiedGenStep (stripForm ⟨.recursive, b, true⟩) s2)) ∧
    (¬ HasSelfLoop cycle4Rel ∧ HasSelfLoop idLoops4Rel) := by
  refine ⟨⟨?_, zplus_ce86_single_architecture_form_genesis_intervention_and_xy_integration.1.2.2.1,
           zplus_ce86_single_architecture_form_genesis_intervention_and_xy_integration.1.2.2.2.1⟩,
          ⟨?_, ⟨⟨0, by decide⟩, rfl⟩⟩⟩
  · refine ⟨fun s => s.mode = .recursive ∧ s.hasForm = true, fun _ h => h, ?_, ?_⟩
    · intro s ⟨hm, hf⟩
      refine ⟨⟨.recursive, !s.phaseBit, true⟩, Or.inr (Or.inr (Or.inl ⟨hm, rfl, hf, rfl, rfl⟩)),
              ⟨rfl, rfl⟩, ?_⟩
      intro heq
      have hb : s.phaseBit = !s.phaseBit := congrArg UnifiedState.phaseBit heq
      cases hpb : s.phaseBit <;> rw [hpb] at hb <;> cases hb
    · refine ⟨⟨.recursive, false, true⟩, ⟨.recursive, true, true⟩, ⟨.recursive, true, true⟩,
              ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)), ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h⟩ | ⟨h, _⟩) <;> cases h
  · rintro ⟨x, hx⟩
    change x.val = (x.val + 1) % 4 at hx
    have hlt := x.isLt
    omega

end GRF.MultiscaleCorrectiveAudit
