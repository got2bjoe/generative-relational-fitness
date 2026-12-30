/-
  GRF/ProvisionalMemoryAndTraceInvariance.lean

  Unified Participatory Core (Pass 9) — Future-Proof Forgetting, Layered Provisional
  Memory, Interventional Distinction Certification, Full Intermediate Path-Trace
  Invariance, and Quantitative Conservation Transfer Across Scales.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - John Myhill (1957) & Anil Nerode (1958), *Proc. AMS* 9, 541–544
      (behavioral equivalence and lossless abstraction)
    - David Park (1981), *LNCS* 104, 167–183 & Robin Milner (1989), *Communication and Concurrency*
      (trace preservation under relational bisimulation)
    - GRF Phases O, P, W, C2, and Unified Participatory Core Passes 1–8

  Scope:
    Every theorem in this module is fully universal over arbitrary `{P : Type}` /
    `{P1 P2 : Type}` and uses ZERO axioms (`[]`):
      1. Future-proof permanent forgetting holds across all environments iff `FullCtxEq`
         (Theorem 1).
      2. Layered provisional memory (`summary` + `prov`) preserves compact reconstruction
         on `Env1` while remaining losslessly refinable under any expanded `Env2` (Theorem 2).
      3. An interventional split under a single added probe permanently certifies
         `¬ FullCtxEq` and `¬ EnvCtxEq` across all superset environments (Theorem 3).
      4. `StepBisim` preserves and reflects full intermediate `PathTrace` lists (Theorem 4),
         and `ExactContrastBisim` preserves every nonempty `TraceDiff` simultaneously (Theorem 5).
      5. Value-preserving bisimulations transfer balanced conservation, strict monotonic
         conservation, upper ceilings, and quantitative differences across scales (Theorem 6).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.UnifiedParticipatoryCore
import GRF.UnifiedCoreTheory
import GRF.RecursiveConstitutionAndInvariance
import GRF.CrossScaleFitnessAndConservation
import GRF.TrackedInvarianceAndMinimalHistory
import GRF.ThreeRoleQuotientAndExactInvariance
import GRF.DynamicSplittingAndMultiStepInvariance

namespace GRF.ProvisionalMemoryAndTraceInvariance

open GRF.FormalHardening
open GRF.UnifiedParticipatoryCore
open GRF.UnifiedCoreTheory
open GRF.RecursiveConstitutionAndInvariance
open GRF.CrossScaleFitnessAndConservation
open GRF.TrackedInvarianceAndMinimalHistory
open GRF.ThreeRoleQuotientAndExactInvariance
open GRF.DynamicSplittingAndMultiStepInvariance

/-! ### Section 1: Future-Proof Forgetting, Layered Memory & Interventional Certification (Theorems 1–3) -/

/-- Theorem 1 (Future-Proof Permanent Forgetting Iff Global `FullCtxEq`, Arbitrary `{P : Type}`):
    Two participants remain indistinguishable under *every* possible environment `Env`
    **if and only if** they are globally indistinguishable across all three roles (`FullCtxEq`). -/
theorem safe_permanent_forgetting_iff_global_fullCtxEq {P : Type}
    (C : ParticipatoryCore P) (x y : P) :
    (∀ Env : P → Prop, EnvCtxEq C Env x y) ↔ FullCtxEq C x y := by
  constructor
  · intro hAll
    exact (envCtxEq_antitone_and_full_limit C).2.2 x y |>.mpr (hAll (fun _ => True))
  · intro hFull Env
    exact (envCtxEq_antitone_and_full_limit C).2.1 Env (fun _ => True)
      (fun _ _ => trivial) x y ((envCtxEq_antitone_and_full_limit C).2.2 x y |>.mp hFull)

/-- Layered provisional memory retaining both a compressed summary and underlying provenance. -/
structure LayeredMem (Q P : Type) where
  summary : Q
  prov    : P

/-- Theorem 2 (Layered Provisional Memory Refines Without Loss Under Environment Expansion,
    Arbitrary `{P Q : Type}`):
    Pairing a compressed `Env1` summary `q` with retained provenance `x` simultaneously
    supports compact reconstruction on `Env1` via `.summary` AND exact reconstruction on
    any expanded `Env2` via `.prov` — never blocking future distinctions even when `q x = q y`. -/
theorem layered_memory_refines_without_loss_under_expansion {P Q : Type}
    (C : ParticipatoryCore P) (Env1 : P → Prop)
    (q : P → Q) (F1 : Q → Q → Q → Prop)
    (hOn1 : ∀ x y : P, ReconstructsOnPair C Env1 q F1 x y) :
    let enc : P → LayeredMem Q P := fun x => ⟨q x, x⟩
    (∀ x y : P, ReconstructsOnPair C Env1 (fun u => (enc u).summary) F1 x y) ∧
    (∀ (Env2 : P → Prop) (x y : P),
      ReconstructsOnPair C Env2 enc (fun a b c => C.comp a.prov b.prov c.prov) x y) ∧
    (∀ x y : P, x ≠ y → enc x ≠ enc y) := by
  refine ⟨hOn1, ?_, ?_⟩
  · intro _ _ _ _ _ _ _
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  · intro _ _ hNe hEq
    exact hNe (congrArg LayeredMem.prov hEq)

/-- Theorem 3 (Interventional Split Permanently Certifies Global Distinction, Arbitrary `{P : Type}`):
    If adjoining a single probe `d` splits `x` and `y`, then `x` and `y` are permanently
    distinguished globally (`¬ FullCtxEq`) and across every superset environment `Env'`. -/
theorem interventional_split_certifies_permanent_global_distinction {P : Type}
    (C : ParticipatoryCore P) (Env : P → Prop) (d x y : P)
    (hSplit : ¬ EnvCtxEq C (addEnv Env d) x y) :
    ¬ FullCtxEq C x y ∧
    ∀ Env' : P → Prop, (∀ u : P, addEnv Env d u → Env' u) → ¬ EnvCtxEq C Env' x y := by
  have hSup : ∀ Env' : P → Prop, (∀ u : P, addEnv Env d u → Env' u) → ¬ EnvCtxEq C Env' x y := by
    intro Env' hSub hEq
    exact hSplit ((envCtxEq_antitone_and_full_limit C).2.1 (addEnv Env d) Env' hSub x y hEq)
  refine ⟨?_, hSup⟩
  intro hFull
  exact hSup (fun _ => True) (fun _ _ => trivial)
    (((envCtxEq_antitone_and_full_limit C).2.2 x y).mp hFull)

/-! ### Section 2: Full Intermediate Path-Trace Invariance (Theorems 4–5) -/

/-- Elementwise relational correspondence between two lists (pure Core Lean 4). -/
inductive RelList {A B : Type} (R : A → B → Prop) : List A → List B → Prop where
  | nil : RelList R [] []
  | cons {a : A} {b : B} {la : List A} {lb : List B} :
      R a b → RelList R la lb → RelList R (a :: la) (b :: lb)

/-- Full intermediate transition trace through `R`. -/
def PathTrace {P : Type} (R : P → P → Prop) : List P → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => R x y ∧ PathTrace R (y :: rest)

/-- A full-trace differentiation: `x :: tail` is a valid trace while `x' :: tail` is not. -/
def TraceDiff {P : Type} (R : P → P → Prop) (x x' : P) (tail : List P) : Prop :=
  PathTrace R (x :: tail) ∧ ¬ PathTrace R (x' :: tail)

/-- Theorem 4 (`StepBisim` Preserves and Reflects Full Intermediate Traces,
    Arbitrary `{P1 P2 : Type}`): -/
theorem stepBisim_preserves_and_reflects_full_intermediate_traces {P1 P2 : Type}
    (R1 : P1 → P1 → Prop) (R2 : P2 → P2 → Prop) (B : P1 → P2 → Prop)
    (hB : StepBisim R1 R2 B) :
    (∀ (rest1 : List P1) (x1 : P1) (x2 : P2),
      B x1 x2 → PathTrace R1 (x1 :: rest1) →
      ∃ rest2 : List P2, PathTrace R2 (x2 :: rest2) ∧ RelList B (x1 :: rest1) (x2 :: rest2)) ∧
    (∀ (rest2 : List P2) (x1 : P1) (x2 : P2),
      B x1 x2 → PathTrace R2 (x2 :: rest2) →
      ∃ rest1 : List P1, PathTrace R1 (x1 :: rest1) ∧ RelList B (x1 :: rest1) (x2 :: rest2)) := by
  refine ⟨?_, ?_⟩
  · intro rest1
    induction rest1 with
    | nil =>
      intro x1 x2 hBx _
      exact ⟨[], trivial, RelList.cons hBx RelList.nil⟩
    | cons y1 tail1 ih =>
      intro x1 x2 hBx ⟨hStep1, hTail1⟩
      obtain ⟨y2, hStep2, hBy⟩ := hB.fwd x1 y1 x2 hBx hStep1
      obtain ⟨tail2, hTail2, hRel⟩ := ih y1 y2 hBy hTail1
      exact ⟨y2 :: tail2, ⟨hStep2, hTail2⟩, RelList.cons hBx hRel⟩
  · intro rest2
    induction rest2 with
    | nil =>
      intro x1 x2 hBx _
      exact ⟨[], trivial, RelList.cons hBx RelList.nil⟩
    | cons y2 tail2 ih =>
      intro x1 x2 hBx ⟨hStep2, hTail2⟩
      obtain ⟨y1, hStep1, hBy⟩ := hB.bwd x2 y2 x1 hBx hStep2
      obtain ⟨tail1, hTail1, hRel⟩ := ih y1 y2 hBy hTail2
      exact ⟨y1 :: tail1, ⟨hStep1, hTail1⟩, RelList.cons hBx hRel⟩

/-- Theorem 5 (`ExactContrastBisim` Preserves ALL Nonempty Trace Differentiations,
    Arbitrary `{P1 P2 : Type}`, `0` axioms): -/
theorem exactContrastBisim_preserves_all_nonempty_trace_differentiations {P1 P2 : Type}
    (R1 : P1 → P1 → Prop) (R2 : P2 → P2 → Prop) (B : P1 → P2 → Prop)
    (hE : ExactContrastBisim R1 R2 B)
    (x1 x1' y1 : P1) (rest : List P1)
    (hTD : TraceDiff R1 x1 x1' (y1 :: rest)) :
    ∃ (x2 x2' y2 : P2) (rest2 : List P2),
      B x1 x2 ∧ B x1' x2' ∧
      RelList B (y1 :: rest) (y2 :: rest2) ∧
      TraceDiff R2 x2 x2' (y2 :: rest2) := by
  have hR1 : R1 x1 y1 := hTD.1.1
  have hTail1 : PathTrace R1 (y1 :: rest) := hTD.1.2
  have hNR1 : ¬ R1 x1' y1 := fun r => hTD.2 ⟨r, hTail1⟩
  obtain ⟨x2, x2', y2, hBx1, hBx1', hBy1, hR2, hNR2⟩ :=
    exactContrastBisim_composes_and_preserves_all_differentiations.2.1 hE x1 x1' y1 ⟨hR1, hNR1⟩
  obtain ⟨rest2, hTail2, hRel⟩ :=
    (stepBisim_preserves_and_reflects_full_intermediate_traces R1 R2 B hE.bisim).1
      rest y1 y2 hBy1 hTail1
  exact ⟨x2, x2', y2, rest2, hBx1, hBx1', hRel, ⟨hR2, hTail2⟩, fun ⟨r, _⟩ => hNR2 r⟩

/-! ### Section 3: Quantitative Conservation & Difference Transfer Across Scales (Theorem 6) -/

/-- Theorem 6 (Value-Preserving Bisimulation Transfers Quantitative Conservation & Contrast,
    Arbitrary `{P1 P2 : Type}`, `0` axioms):
    Whenever a `StepBisim` is right-total and preserves an externally attached valuation `val`,
    it transfers balanced conservation, strict monotonic conservation, global ceilings, and
    quantitative differences faithfully across scales. -/
theorem val_preserving_bisim_transfers_conservation_and_quantitative_contrast {P1 P2 : Type}
    (R1 : P1 → P1 → Prop) (R2 : P2 → P2 → Prop) (B : P1 → P2 → Prop)
    (val1 : P1 → Nat) (val2 : P2 → Nat) (M : Nat)
    (hB : StepBisim R1 R2 B)
    (hVal : ∀ x1 x2, B x1 x2 → val1 x1 = val2 x2)
    (hRightTotal : ∀ x2, ∃ x1, B x1 x2) :
    ((∀ x1 y1, R1 x1 y1 → val1 x1 = val1 y1) → (∀ x2 y2, R2 x2 y2 → val2 x2 = val2 y2)) ∧
    ((∀ x1 y1, R1 x1 y1 → val1 x1 < val1 y1) → (∀ x2 y2, R2 x2 y2 → val2 x2 < val2 y2)) ∧
    ((∀ x1, val1 x1 ≤ M) → (∀ x2, val2 x2 ≤ M)) ∧
    (∀ x1 y1 x2 y2, B x1 x2 → B y1 y2 → val1 x1 ≠ val1 y1 → val2 x2 ≠ val2 y2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hBal x2 y2 hR2
    obtain ⟨x1, hBx⟩ := hRightTotal x2
    obtain ⟨y1, hR1, hBy⟩ := hB.bwd x2 y2 x1 hBx hR2
    rw [← hVal x1 x2 hBx, ← hVal y1 y2 hBy]
    exact hBal x1 y1 hR1
  · intro hStr x2 y2 hR2
    obtain ⟨x1, hBx⟩ := hRightTotal x2
    obtain ⟨y1, hR1, hBy⟩ := hB.bwd x2 y2 x1 hBx hR2
    rw [← hVal x1 x2 hBx, ← hVal y1 y2 hBy]
    exact hStr x1 y1 hR1
  · intro hCeil x2
    obtain ⟨x1, hBx⟩ := hRightTotal x2
    rw [← hVal x1 x2 hBx]
    exact hCeil x1
  · intro x1 y1 x2 y2 hBx hBy hNe hEq2
    apply hNe
    rw [hVal x1 x2 hBx, hVal y1 y2 hBy]
    exact hEq2

end GRF.ProvisionalMemoryAndTraceInvariance
