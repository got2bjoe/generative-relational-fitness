/-
  GRF/WisdomAndIntelligence.lean

  Phase W3 — Wisdom and the Constitution of Intelligence (CE50).

  Strictly preserves the invariant definition of intelligence (`InfoOrg`: substrate-independent
  organization of information) without restricting it to cognition, consciousness, goals, or
  survival. Separates 5 pathological and transformative intelligence manifestations, refutes the
  claim that bare intelligence constitutively entails full wisdom (CE50), and establishes BOTH
  evaluative priority (over all `InfoOrg`) and constitutive priority (over enduring `InfoOrg`).

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. `w3_five_pathological_and_transformative_intelligences`:
       Constructs explicit `InfoOrg` witnesses for:
       (a) coherent-stagnant, (b) consequential-destructive, (c) self-undermining,
       (d) closed-recursive-without-novelty, and (e) transformative-dissolution intelligences;
       proving ALL 5 satisfy `IsGenuineIntel` while separating their generative signatures.
    2. Counterexample CE50 (`w3_ce50_intelligence_does_not_constitutively_require_full_wisdom`):
       Minimal relational compatibility (`∃ x y z, op x y = some z`) is strictly necessary for
       `IsGenuineIntel` (and strictly weaker than it), while `furtherBecoming` fails on
       `destructiveIntel` (`CE50`).
    3. `w3_evaluative_vs_constitutive_priority_separation`:
       Proves full wisdom separates `transformativeIntel` from `destructiveIntel` evaluatively
       while serving as a constitutive requirement of indefinitely enduring differentiated organization.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.Foundations
import GRF.GRFWorldCore
import GRF.AtemporalRenewal
import GRF.WisdomAndInformation

namespace GRF.WisdomAndIntelligence

open GRF.Foundations
open GRF.GRFWorldCore
open GRF.AtemporalRenewal
open GRF.WisdomAndInformation

/-- Invariant thresholdless intelligence predicate: differentiates information (`probe a ≠ probe b`)
    and organizes it via at least one defined composition (`op x y = some z`). -/
def IsGenuineIntel {X O : Type} (org : InfoOrg X O) : Prop :=
  (∃ a b, org.probe a ≠ org.probe b) ∧ (∃ x y z, org.op x y = some z)

/-- Minimal organizing compatibility required by `IsGenuineIntel`. -/
def HasMinimalOrgCompat {X O : Type} (org : InfoOrg X O) : Prop :=
  ∃ x y z, org.op x y = some z

/-- 1. Coherent but generatively stagnant intelligence: maps all inputs identically to `false`. -/
def stagnantIntel : InfoOrg Bool Bool where
  probe := id
  op _ _ := some false

/-- 3-mode destructive node carrier `{a, b, sink}`. -/
inductive DestNode
  | a
  | b
  | sink

def destProbe : DestNode → Bool
  | .a => false
  | .b => true
  | .sink => false

/-- 2. Consequential but destructive intelligence: distinguishes `.a ≠ .b` yet drives into dead `.sink`. -/
def destructiveOp : DestNode → DestNode → Option DestNode
  | .a, _ => some .sink
  | .b, _ => some .sink
  | .sink, _ => none

def destructiveIntel : InfoOrg DestNode Bool where
  probe := destProbe
  op := destructiveOp

/-- Associated transition system for `destructiveIntel`: `.a` & `.b` step to dead `.sink`. -/
inductive DestFit : DestNode → Unit → DestNode → Prop
  | aSink : DestFit .a () .sink
  | bSink : DestFit .b () .sink

def destructiveGRF : GRFSpace DestNode Unit where
  Fit := DestFit

/-- 3. Highly organized but self-undermining intelligence (`op` emits `false` while support needs `true`). -/
def selfUnderminingIntel : InfoOrg Bool Bool where
  probe := id
  op _ _ := some false

def SupportReqTrue (x : Bool) : Prop := x = true

/-- 4. Closed recursive intelligence: `xor` organizes bijectively inside `Bool`, zero open expansion. -/
def closedRecursiveIntel : InfoOrg Bool Bool where
  probe := id
  op x y := some (xor x y)

/-- 5. Transformative intelligence over `TreeNode`: dissolves every concrete `TreeNode` (`TreeStep`)
    while preserving role contrast (`isRight`) across `.left` / `.right` forever. -/
def treeRightProbe : TreeNode → Bool
  | .root => false
  | .left _ => false
  | .right _ => true

def transformativeIntel : InfoOrg TreeNode Bool where
  probe := treeRightProbe
  op u _ := some (.left u)

/-- W3.1 (`0` axioms — All Five Manifestations Preserve Invariant Intelligence `IsGenuineIntel`):
    1. All 5 (`stagnantIntel`, `destructiveIntel`, `selfUnderminingIntel`, `closedRecursiveIntel`,
       `transformativeIntel`) satisfy `IsGenuineIntel`;
    2. Their generative consequences cleanly separate: stagnant fixes output `false`; destructive enters
       zero-future `.sink`; self-undermining fails `SupportReqTrue`; closed-recursive traps outputs in finite
       `Bool`; transformative strictly grows constructor depth (`treeDepth u < treeDepth (.left u)`). -/
theorem w3_five_pathological_and_transformative_intelligences :
    (IsGenuineIntel stagnantIntel ∧ ∀ x y z, stagnantIntel.op x y = some z → z = false) ∧
    (IsGenuineIntel destructiveIntel ∧ ∀ z, destructiveIntel.op .a .b = some z → ¬ HasFuture destructiveGRF z) ∧
    (IsGenuineIntel selfUnderminingIntel ∧ ∀ x y z, selfUnderminingIntel.op x y = some z → ¬ SupportReqTrue z) ∧
    (IsGenuineIntel closedRecursiveIntel ∧ ∀ z : Bool, z = false ∨ z = true) ∧
    (IsGenuineIntel transformativeIntel ∧ ∀ u v z, transformativeIntel.op u v = some z → treeDepth u < treeDepth z) := by
  refine ⟨⟨⟨⟨false, true, Bool.noConfusion⟩, ⟨false, false, false, rfl⟩⟩, fun _ _ _ h => (Option.some.inj h).symm⟩,
    ⟨⟨⟨.a, .b, Bool.noConfusion⟩, ⟨.a, .b, .sink, rfl⟩⟩, ?_⟩,
    ⟨⟨⟨false, true, Bool.noConfusion⟩, ⟨false, false, false, rfl⟩⟩, ?_⟩,
    ⟨⟨⟨false, true, Bool.noConfusion⟩, ⟨false, true, true, rfl⟩⟩, fun z => by cases z <;> first | exact Or.inl rfl | exact Or.inr rfl⟩,
    ⟨⟨⟨.root, .right .root, Bool.noConfusion⟩, ⟨.root, .root, .left .root, rfl⟩⟩, ?_⟩⟩
  · intro z hz ⟨_, _, hFit⟩
    have hs : z = .sink := (Option.some.inj hz).symm
    subst hs
    cases hFit
  · intro x y z hz hTrue
    have hf : z = false := (Option.some.inj hz).symm
    have hEq : false = true := hf.symm.trans hTrue
    exact Bool.noConfusion hEq
  · intro u v z hz
    have hl : z = .left u := (Option.some.inj hz).symm
    subst hl
    exact Nat.lt_succ_self (treeDepth u)

/-- Counterexample: probe-trivial compatible operation (organizes `some false`, zero `probe` contrast). -/
def uniformCompatOrg : InfoOrg Bool Bool where
  probe _ := false
  op _ _ := some false

/-- Counterexample CE50 (`0` axioms — Minimal Compatibility Necessary, Full Wisdom NOT Constitutively Required):
    1. Every `IsGenuineIntel org` presupposes `HasMinimalOrgCompat org`;
    2. `HasMinimalOrgCompat uniformCompatOrg` holds WITHOUT `IsGenuineIntel uniformCompatOrg`;
    3. `IsGenuineIntel destructiveIntel` holds while `¬ ViableKernel destructiveGRF (fun _ => True)`
       (`¬ HasFuture destructiveGRF .sink`), refuting constitutive necessity of full wisdom for bare intelligence. -/
theorem w3_ce50_intelligence_does_not_constitutively_require_full_wisdom :
    (∀ {X O : Type} (org : InfoOrg X O), IsGenuineIntel org → HasMinimalOrgCompat org) ∧
    (HasMinimalOrgCompat uniformCompatOrg ∧ ¬ IsGenuineIntel uniformCompatOrg) ∧
    (IsGenuineIntel destructiveIntel ∧ ¬ ViableKernel destructiveGRF (fun _ => True)) := by
  refine ⟨fun _ h => h.2, ⟨⟨false, false, false, rfl⟩, ?_⟩,
    ⟨⟨⟨.a, .b, Bool.noConfusion⟩, ⟨.a, .b, .sink, rfl⟩⟩, ?_⟩⟩
  · rintro ⟨⟨a, b, hNe⟩, _⟩
    exact hNe rfl
  · intro hViab
    obtain ⟨_, _, hFit, _⟩ := hViab .sink trivial
    cases hFit

/-- Enduring continuation transition system induced by `transformativeIntel`. -/
def transGRF : GRFSpace TreeNode Bool where
  Fit u b v := (b = false ∧ v = .left u) ∨ (b = true ∧ v = .right u)

/-- W3.2 (`0` axioms — Evaluative Priority vs. Constitutive Priority Separation):
    1. **Evaluative Priority over all `InfoOrg`:** Full generative wisdom holds for `transformativeIntel`
       (`ViableKernel transGRF (fun _ => True)` + universal `Differentiates` across `.left`/`.right`)
       while failing for `destructiveIntel` (`¬ HasFuture destructiveGRF .sink`), distinguishing wise
       from destructive organization without shrinking `IsGenuineIntel`;
    2. **Constitutive Priority over Enduring `InfoOrg`:** Any `SustainedInfo G w0` organization
       constitutively realizes coherence, consequentiality, and ongoing continuation at every horizon. -/
theorem w3_evaluative_vs_constitutive_priority_separation :
    ((IsGenuineIntel transformativeIntel ∧ ViableKernel transGRF (fun _ => True) ∧
      ∀ t : TreeNode, Differentiates transGRF t false true) ∧
     (IsGenuineIntel destructiveIntel ∧ ¬ HasFuture destructiveGRF .sink)) ∧
    (∀ {W P : Type} (G : GRFSpace W P) (w0 : W), SustainedInfo G w0 →
      ∀ n : Nat, ∃ w w' p q, ReachN G n w0 w ∧ G.Fit w p w' ∧ Differentiates G w p q) := by
  refine ⟨⟨⟨⟨⟨.root, .right .root, Bool.noConfusion⟩, ⟨.root, .root, .left .root, rfl⟩⟩, ?_, ?_⟩,
    ⟨⟨⟨.a, .b, Bool.noConfusion⟩, ⟨.a, .b, .sink, rfl⟩⟩, ?_⟩⟩, ?_⟩
  · intro t _
    exact ⟨false, .left t, Or.inl ⟨rfl, rfl⟩, trivial⟩
  · intro t
    refine ⟨.left t, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro (⟨hFt, _⟩ | ⟨_, hEq⟩)
    · exact Bool.noConfusion hFt
    · cases hEq
  · rintro ⟨_, _, h⟩
    cases h
  · intro W P G w0 hSust n
    obtain ⟨⟨w, w', p, q, hReach, hFit, hDiff, _⟩, _⟩ :=
      w2_sustained_information_requires_generative_wisdom G w0 hSust n
    exact ⟨w, w', p, q, hReach, hFit, hDiff⟩

end GRF.WisdomAndIntelligence
