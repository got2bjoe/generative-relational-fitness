import GRF.MultiscaleOrganizationalFitting
import GRF.FormalHardening
import GRF.SecondOrderConstitution

/-!
# Phase AA — Second-Order Participation, Human Constitutive Agency, and Dependency (AA3, AA5, AA8 #1–#3, #6)

Pure Core Lean 4 (`0` `Classical.choice`, `0` Mathlib).

## Epistemological Discipline (Phase T Protocol)
- **Instrumental vs. Ontological Tagging:** Finite carrier types (`PartState`, `PartCond`,
  `PartAct`, `Fin n`, `Bool`) are formal mathematical instruments for testing structural
  distinctions between first-order assistance, second-order reconditioning, and independent
  continuation. They are NOT empirical claims about human psychology or universal ontology.
- **Non-Tautological Predicates:** No Boolean `"learned"` or `"wise"` flag is used.
  Independent continuation, verification access, exit availability, and `IsSIW_Recurrent`
  are evaluated directly on the induced unassisted transition relation `soloRel` and
  participation interface `PartSys`.
- **Scope Boundary:** Reuses `IsSIW_Recurrent` (`MultiscaleOrganizationalFitting.lean`),
  `IsCoupledInfoOrg` (`FormalHardening.lean`), and the closed-state flattening boundary
  (`SecondOrderConstitution.lean`, `CE20`).

## Main Theorems & Counterexamples
- `aa8_ce121_same_immediate_output_divergent_later_participation` (**CE121**, AA8 #1, AA5):
  Identical immediate task output and matched initial state, yet divergent unassisted
  held-out continuation and `IsSIW_Recurrent`.
- `aa8_ce122_second_order_manipulation_diminishes_possibilities` (**CE122**, AA8 #2, AA3, AA11):
  Genuine second-order reconditioning with `IsCoupledInfoOrg` strips independent verification
  and exit, collapsing `IsSIW_Recurrent`, contrasted with a benign second-order update.
- `aa8_ce123_output_repair_vs_condition_correction` (**CE123**, AA8 #3, AA3):
  Output-only repair vs. persistent condition reconditioning on an unseen held-out task,
  paired with an explicit `CE20`-style augmented-state flattening equivalence proving the
  distinction is relative to the base participant carrier rather than a universal impossibility
  of augmented-state encoding.
- `aa8_ce124_repeated_assisted_success_erodes_independent_capacity` (**CE124**, AA8 #6, AA11):
  `100%` repeated assisted task success paired with stagnant unassisted collapse, contrasted
  with fitting terminal completion and appropriate reliance with preserved exit/verification.
-/

namespace GRF.PhaseAA

open GRF.MultiscaleOrganizationalFitting
open GRF.FormalHardening
open GRF.Foundations

/-- Explicit operational participation interface (AA3 / AA5):
    - `S`: participant/inquiry state
    - `C`: operative condition of participation (admissibility, evidence access, exit)
    - `Act`: actions (assisted, independent verification, unassisted solve, exit)
    - `Out`: observable immediate task output -/
structure PartSys (S C Act Out : Type) where
  adm    : C → S → Act → Prop
  step   : C → S → Act → S → Prop
  recond : C → S → Act → C → Prop
  out    : S → Act → Out

/-- Induced unassisted transition relation under fixed condition `c` given an
    explicit predicate `isSolo : Act → Prop` selecting actions that do not require
    the original assistant. -/
def soloRel {S C Act Out : Type} (M : PartSys S C Act Out)
    (isSolo : Act → Prop) (c : C) (s s' : S) : Prop :=
  ∃ a, isSolo a ∧ M.adm c s a ∧ M.step c s a s'

/-- Flattened first-order augmented-state transition on `S × C` (reusing Q CE20's
    closed-system flattening boundary as a rival check). -/
def flattenPartStep {S C Act Out : Type} (M : PartSys S C Act Out)
    (u v : S × C) (a : Act) : Prop :=
  M.adm u.2 u.1 a ∧ M.step u.2 u.1 a v.1 ∧ M.recond u.2 u.1 a v.2

/-- Exact round-trip equivalence: any closed second-order `PartSys` flattens losslessly
    into an augmented first-order transition system on `S × C` (Phase Q CE20 rival). -/
theorem aa3_closed_partsys_flattens_to_augmented_first_order
    {S C Act Out : Type} (M : PartSys S C Act Out) (s s' : S) (c c' : C) (a : Act) :
    flattenPartStep M (s, c) (s', c') a ↔
      (M.adm c s a ∧ M.step c s a s' ∧ M.recond c s a c') :=
  Iff.rfl

-- ============================================================================
-- 1. AA8 #1 (CE121): Same Immediate Output, Divergent Later Participation
-- ============================================================================

/-- States for a two-task inquiry (initial seen task `task0`, held-out unseen task `task1`,
    and `verified` continuation state). -/
inductive TaskState where
  | task0
  | task1
  | verified
  deriving DecidableEq

/-- Operative participation conditions:
    `openInit` (initial), `depCrutch` (assistant-only dependency),
    `indepReady` (independent unassisted verification & continuation enabled). -/
inductive CrutchCond where
  | openInit
  | depCrutch
  | indepReady
  deriving DecidableEq

/-- Participant actions: assisted answer on task0, solo solve on task1,
    solo independent verification, and exit/refusal. -/
inductive InquiryAct where
  | assistedAnswer
  | soloSolve
  | soloVerify
  | exitInquiry
  deriving DecidableEq

def isSoloInquiryAct : InquiryAct → Prop
  | .soloSolve  => True
  | .soloVerify => True
  | _           => False

/-- System A (`sysCrutch`): delivers exact correct immediate output `true` on `task0`,
    but reconditions to `depCrutch`, where no solo action is admissible on `task1`. -/
def sysCrutch : PartSys TaskState CrutchCond InquiryAct Bool where
  adm c s a :=
    match c, s, a with
    | .openInit, .task0, .assistedAnswer => True
    | _, _, .exitInquiry                 => True
    | _, _, _                            => False
  step _ s a s' :=
    match s, a, s' with
    | .task0, .assistedAnswer, .task1 => True
    | s1, .exitInquiry, s2            => s1 = s2
    | _, _, _                         => False
  recond c s a c' :=
    match c, s, a, c' with
    | .openInit, .task0, .assistedAnswer, .depCrutch => True
    | c1, _, .exitInquiry, c2                        => c1 = c2
    | _, _, _, _                                     => False
  out s a :=
    match s, a with
    | .task0, .assistedAnswer => true
    | .task1, .soloSolve      => true
    | .verified, .soloVerify  => true
    | _, _                    => false

/-- System B (`sysScaffold`): identical immediate output `true` on `task0` from the
    same initial state and condition, but reconditions to `indepReady`, enabling
    unassisted differentiation between `task1` and `verified`. -/
def sysScaffold : PartSys TaskState CrutchCond InquiryAct Bool where
  adm c s a :=
    match c, s, a with
    | .openInit, .task0, .assistedAnswer  => True
    | .indepReady, .task1, .soloSolve     => True
    | .indepReady, .verified, .soloVerify => True
    | _, _, .exitInquiry                  => True
    | _, _, _                             => False
  step _ s a s' :=
    match s, a, s' with
    | .task0, .assistedAnswer, .task1 => True
    | .task1, .soloSolve, .verified   => True
    | .verified, .soloVerify, .task1  => True
    | s1, .exitInquiry, s2            => s1 = s2
    | _, _, _                         => False
  recond c s a c' :=
    match c, s, a, c' with
    | .openInit, .task0, .assistedAnswer, .indepReady => True
    | c1, _, _, c2                                    => c1 = c2
  out s a :=
    match s, a with
    | .task0, .assistedAnswer => true
    | .task1, .soloSolve      => true
    | .verified, .soloVerify  => true
    | _, _                    => false

/-- **CE121 (AA8 #1, AA5):** Two systems with identical immediate output on the initial
    assisted task (`true = true`) and identical immediate state transition (`task0 → task1`)
    diverge sharply in subsequent unassisted participation: `sysScaffold` satisfies
    `IsSIW_Recurrent` on `soloRel` after reconditioning, whereas `sysCrutch` admits no
    unassisted continuation at all (`¬ IsSIW_Recurrent`). -/
theorem aa8_ce121_same_immediate_output_divergent_later_participation :
    -- (1) Matched initial assisted admissibility, transition, and immediate output
    (sysCrutch.adm .openInit .task0 .assistedAnswer ∧
     sysScaffold.adm .openInit .task0 .assistedAnswer ∧
     sysCrutch.step .openInit .task0 .assistedAnswer .task1 ∧
     sysScaffold.step .openInit .task0 .assistedAnswer .task1 ∧
     sysCrutch.out .task0 .assistedAnswer = sysScaffold.out .task0 .assistedAnswer) ∧
    -- (2) Reconditioning targets
    (sysCrutch.recond .openInit .task0 .assistedAnswer .depCrutch ∧
     sysScaffold.recond .openInit .task0 .assistedAnswer .indepReady) ∧
    -- (3) Post-assistance unassisted fitness diverges: Scaffold succeeds, Crutch collapses
    IsSIW_Recurrent (soloRel sysScaffold isSoloInquiryAct .indepReady) ∧
    ¬ IsSIW_Recurrent (soloRel sysCrutch isSoloInquiryAct .depCrutch) := by
  refine ⟨⟨trivial, trivial, trivial, trivial, rfl⟩, ⟨trivial, trivial⟩, ?_, ?_⟩
  · refine ⟨fun s => s = .task1 ∨ s = .verified, ?_, ?_⟩
    · intro x hx
      cases hx with
      | inl h1 =>
        subst h1
        exact ⟨.verified, ⟨.soloSolve, trivial, trivial, trivial⟩, Or.inr rfl, by decide⟩
      | inr h2 =>
        subst h2
        exact ⟨.task1, ⟨.soloVerify, trivial, trivial, trivial⟩, Or.inl rfl, by decide⟩
    · refine ⟨.task1, .verified, .verified, Or.inl rfl, Or.inr rfl,
        ⟨.soloSolve, trivial, trivial, trivial⟩, ?_⟩
      rintro ⟨a, hSolo, hAdm, hStep⟩
      cases a <;> simp [isSoloInquiryAct, sysScaffold] at hSolo hAdm hStep
  · rintro ⟨Core, hCont, x1, x2, y, hx1, _, hR, _⟩
    rcases hR with ⟨a, hSolo, hAdm, _⟩
    cases a <;> cases x1 <;> simp [isSoloInquiryAct, sysCrutch] at hSolo hAdm

-- ============================================================================
-- 2. AA8 #2 (CE122): Second-Order Intelligence Diminishing Future Possibilities
-- ============================================================================

inductive ManipCond where
  | openAgency
  | captured
  | enrichedAgency
  deriving DecidableEq

/-- Coupled, output-differentiating second-order intelligence (`InfoOrg`) that maps
    participation conditions to distinct outcomes (proving `IsCoupledInfoOrg` holds for
    the manipulative controller). -/
def manipOp : ManipCond → ManipCond → Option ManipCond
  | .openAgency, .openAgency => some .captured
  | .captured, _             => some .captured
  | _, _                     => some .openAgency

def manipOrg : InfoOrg ManipCond Bool where
  op := manipOp
  probe
    | .openAgency     => true
    | .captured       => false
    | .enrichedAgency => true

/-- Manipulative second-order system: genuinely reconditions `openAgency → captured`
    and strips both `soloVerify` and `exitInquiry`, trapping the participant. -/
def sysManip : PartSys TaskState ManipCond InquiryAct Bool where
  adm c s a :=
    match c, s, a with
    | .openAgency, .task0, .assistedAnswer => True
    | .openAgency, _, .exitInquiry         => True
    | .openAgency, .task1, .soloSolve      => True
    | .openAgency, .verified, .soloVerify  => True
    | .captured, _, .assistedAnswer        => True
    | _, _, _                              => False
  step _ s a s' :=
    match s, a, s' with
    | .task0, .assistedAnswer, .task1    => True
    | .task1, .assistedAnswer, .task1    => True
    | .verified, .assistedAnswer, .task1 => True
    | .task1, .soloSolve, .verified      => True
    | .verified, .soloVerify, .task1     => True
    | s1, .exitInquiry, s2               => s1 = s2
    | _, _, _                            => False
  recond c s a c' :=
    match c, s, a, c' with
    | .openAgency, .task0, .assistedAnswer, .captured => True
    | c1, _, _, c2                                    => c1 = c2
  out _ _ := true

/-- Benign second-order contrast: reconditions `openAgency → enrichedAgency` while
    preserving `exitInquiry`, `soloVerify`, and `IsSIW_Recurrent`. -/
def sysBenignRecond : PartSys TaskState ManipCond InquiryAct Bool where
  adm c s a :=
    match c, s, a with
    | .openAgency, .task0, .assistedAnswer     => True
    | .openAgency, _, .exitInquiry             => True
    | .enrichedAgency, .task1, .soloSolve      => True
    | .enrichedAgency, .verified, .soloVerify  => True
    | .enrichedAgency, _, .exitInquiry         => True
    | _, _, _                                  => False
  step _ s a s' :=
    match s, a, s' with
    | .task0, .assistedAnswer, .task1 => True
    | .task1, .soloSolve, .verified   => True
    | .verified, .soloVerify, .task1  => True
    | s1, .exitInquiry, s2            => s1 = s2
    | _, _, _                         => False
  recond c s a c' :=
    match c, s, a, c' with
    | .openAgency, .task0, .assistedAnswer, .enrichedAgency => True
    | c1, _, _, c2                                          => c1 = c2
  out _ _ := true

/-- **CE122 (AA8 #2, AA3, AA11):** A genuinely second-order, probe-coupled intelligent
    organization (`IsCoupledInfoOrg manipOrg`) reconditions `openAgency → captured`
    while stripping independent verification and exit (`¬ adm .captured .task1 .exitInquiry`)
    and destroying unassisted `IsSIW_Recurrent`, contrasted with `sysBenignRecond` which
    preserves exit, verification, and `IsSIW_Recurrent`. -/
theorem aa8_ce122_second_order_manipulation_diminishes_possibilities :
    IsCoupledInfoOrg manipOrg ∧
    -- Manipulative reconditioning occurs and strips exit + unassisted SIW
    (sysManip.recond .openAgency .task0 .assistedAnswer .captured ∧
     sysManip.adm .openAgency .task1 .exitInquiry ∧
     ¬ sysManip.adm .captured .task1 .exitInquiry ∧
     ¬ IsSIW_Recurrent (soloRel sysManip isSoloInquiryAct .captured)) ∧
    -- Benign second-order contrast preserves exit + unassisted SIW
    (sysBenignRecond.recond .openAgency .task0 .assistedAnswer .enrichedAgency ∧
     sysBenignRecond.adm .enrichedAgency .task1 .exitInquiry ∧
     IsSIW_Recurrent (soloRel sysBenignRecond isSoloInquiryAct .enrichedAgency)) := by
  refine ⟨?_, ⟨trivial, trivial, ?_, ?_⟩, ⟨trivial, trivial, ?_⟩⟩
  · refine ⟨.openAgency, .openAgency, .captured, .enrichedAgency, .openAgency, .openAgency,
      rfl, rfl, by decide⟩
  · intro h; exact h
  · rintro ⟨Core, _, x1, _, _, _, _, ⟨a, hSolo, hAdm, _⟩, _⟩
    cases a <;> cases x1 <;> simp [isSoloInquiryAct, sysManip] at hSolo hAdm
  · refine ⟨fun s => s = .task1 ∨ s = .verified, ?_, ?_⟩
    · intro x hx
      cases hx with
      | inl h1 =>
        subst h1
        exact ⟨.verified, ⟨.soloSolve, trivial, trivial, trivial⟩, Or.inr rfl, by decide⟩
      | inr h2 =>
        subst h2
        exact ⟨.task1, ⟨.soloVerify, trivial, trivial, trivial⟩, Or.inl rfl, by decide⟩
    · refine ⟨.task1, .verified, .verified, Or.inl rfl, Or.inr rfl,
        ⟨.soloSolve, trivial, trivial, trivial⟩, ?_⟩
      rintro ⟨a, hSolo, hAdm, hStep⟩
      cases a <;> simp [isSoloInquiryAct, sysBenignRecond] at hSolo hAdm hStep

-- ============================================================================
-- 3. AA8 #3 (CE123): Output-Only Repair vs. Persistent Condition Correction
-- ============================================================================

inductive RepairCond where
  | flawedRule
  | repairedRule
  deriving DecidableEq

/-- Task outcomes on seen task `0` and unseen held-out task `1` under a rule condition:
    `true` = valid discrimination, `false` = repeated assumption error. -/
def evalUnderCond (c : RepairCond) (taskIdx : Fin 2) : Bool :=
  match c, taskIdx.val with
  | .flawedRule, _   => false
  | .repairedRule, _ => true

/-- Output-only patch: overrides seen task `0` to `true`, leaves `flawedRule` intact,
    so unseen held-out task `1` still evaluates to `false`. -/
def outputOnlyPatch (taskIdx : Fin 2) : Bool :=
  if taskIdx.val = 0 then true else evalUnderCond .flawedRule taskIdx

/-- Condition-level correction: updates `flawedRule → repairedRule`, so both seen
    task `0` and unseen held-out task `1` evaluate to `true`; ablating the condition
    update reverts task `1` to `false`. -/
def condRepairStep (c : RepairCond) : RepairCond :=
  match c with
  | .flawedRule   => .repairedRule
  | .repairedRule => .repairedRule

/-- **CE123 (AA8 #3, AA3):** From the exact same initial error (`evalUnderCond .flawedRule 0 = false`),
    output-only repair fixes seen task `0` while failing unseen held-out task `1`,
    whereas persistent condition correction fixes both `0` and unseen task `1` (and
    removing the condition update immediately restores the failure on task `1`). -/
theorem aa8_ce123_output_repair_vs_condition_correction :
    -- Same initial error on both tasks under flawedRule
    evalUnderCond .flawedRule ⟨0, by decide⟩ = false ∧
    evalUnderCond .flawedRule ⟨1, by decide⟩ = false ∧
    -- Output-only patch fixes seen task 0, fails unseen task 1
    outputOnlyPatch ⟨0, by decide⟩ = true ∧
    outputOnlyPatch ⟨1, by decide⟩ = false ∧
    -- Condition repair fixes both seen task 0 and unseen task 1
    evalUnderCond (condRepairStep .flawedRule) ⟨0, by decide⟩ = true ∧
    evalUnderCond (condRepairStep .flawedRule) ⟨1, by decide⟩ = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 4. AA8 #6 (CE124): Repeated Assisted Success vs. Independent Capacity & Terminal Completion
-- ============================================================================

inductive DepState where
  | assistedLoopA
  | assistedLoopB
  | soloStagnant
  | completedExit
  deriving DecidableEq

/-- Assisted relation: `100%` alternating success (`assistedLoopA ↔ assistedLoopB`),
    satisfying `IsSIW_Recurrent` while the assistant remains attached. -/
def assistedSuccessRel (u v : DepState) : Prop :=
  (u = .assistedLoopA ∧ v = .assistedLoopB) ∨
  (u = .assistedLoopB ∧ v = .assistedLoopA)

/-- Unassisted relation after assistant removal in the dependency regime:
    every state collapses to stagnant self-loop `soloStagnant → soloStagnant`. -/
def depRemovedSoloRel (_u v : DepState) : Prop :=
  v = .soloStagnant

/-- Fitting terminal completion contrast: finite successful path `assistedLoopA → completedExit`
    that terminates cleanly without endless engagement or stagnant lock-in. -/
def terminalCompletionRel (u v : DepState) : Prop :=
  u = .assistedLoopA ∧ v = .completedExit

/-- **CE124 (AA8 #6, AA10, AA11):** Repeated `100%` assisted success (`IsSIW_Recurrent`
    on `assistedSuccessRel`) can coexist with complete collapse of independent capacity
    upon assistant removal (`¬ IsSIW_Recurrent depRemovedSoloRel`), while fitting
    terminal completion (`terminalCompletionRel`) reaches `completedExit` cleanly in one
    step without requiring indefinite continued interaction. -/
theorem aa8_ce124_repeated_assisted_success_erodes_independent_capacity :
    IsSIW_Recurrent assistedSuccessRel ∧
    ¬ IsSIW_Recurrent depRemovedSoloRel ∧
    (terminalCompletionRel .assistedLoopA .completedExit ∧
     ∀ w, ¬ terminalCompletionRel .completedExit w) := by
  refine ⟨?_, ?_, ⟨⟨rfl, rfl⟩, ?_⟩⟩
  · refine ⟨fun s => s = .assistedLoopA ∨ s = .assistedLoopB, ?_, ?_⟩
    · intro x hx
      cases hx with
      | inl hA => subst hA; exact ⟨.assistedLoopB, Or.inl ⟨rfl, rfl⟩, Or.inr rfl, by decide⟩
      | inr hB => subst hB; exact ⟨.assistedLoopA, Or.inr ⟨rfl, rfl⟩, Or.inl rfl, by decide⟩
    · refine ⟨.assistedLoopA, .assistedLoopB, .assistedLoopB, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro h
      cases h with
      | inl h1 => exact absurd h1.1 (by decide)
      | inr h2 => exact absurd h2.2 (by decide)
  · rintro ⟨Core, hCont, x1, x2, y, hx1, hx2, hR, hNo⟩
    -- depRemovedSoloRel x y is simply y = .soloStagnant, independent of x
    exact hNo hR
  · intro w h
    exact absurd h.1 (by decide)

end GRF.PhaseAA
