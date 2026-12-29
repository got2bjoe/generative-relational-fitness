/-
  GRF/D2AppliedWisdomAndMoralParticipation.lean

  Generative Relational Fitness — Phase D2:
  Morality as Applied Wisdom, Moral Patiency, Non-Reductive Normative Interface,
  Harm/Benefit Vectors, Accountability & Repair, Tragic Conflicts, and
  Contestable Evaluator-Inside-the-System Governance.

  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`)
  Axiom Discipline: Pure constructive Core Lean 4 only
    (0 `Classical.choice`, 0 `sorry`, 0 `native_decide`, 0 custom axioms).
  Publication Boundary: 100% secular, domain-agnostic, suitable for public GRF.

  Direct Reuse (from `GRF.ProcessDiscoveryFoundations`, `GRF.E2InternalPolarityAndGenerativeInnocence`, and `GRF.F2WisdomIndividuationAndNovelty`):
    - `GRF.ProcessDiscovery`: `BranchFiber`, `DomainAccounting`, `ClosureStatus`,
      `classifyClosureWithDomain`, `pureBranch`, `unresolvedBranch`, `resolvedItems`,
      `unresolvedItems`, `obstructedItems`, `appendNonEmpty`.
    - `GRF.E2InternalPolarityAndGenerativeInnocence`: `mixedThreeScopeField`,
      `HasMixedOrientation`, `ObstructsAt`, `EnablesAt`,
      `e2_t1_single_point_exclusivity_vs_cross_scope_coexistence`,
      `RepairTrace`, `AccountabilityRecord`,
      `e2_t14_descriptive_repair_independent_of_accountability_and_prior_harm`.
    - `GRF.F2WisdomIndividuationAndNovelty`: `WisdomProfile`, `SatisfiesAllWisdomClauses`.

  Note: All definitions use abstract finite/general types and constructive logic only.
  These theorems formalize structural separations, supplied normative interfaces, and
  governance invariants; they do NOT derive "ought" from descriptive graphs alone,
  prove universal moral truth, or establish consciousness in any substrate.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.ProcessDiscoveryFoundations
import GRF.E2InternalPolarityAndGenerativeInnocence
import GRF.F2WisdomIndividuationAndNovelty

namespace GRF.D2AppliedWisdomAndMoralParticipation

open GRF.ProcessDiscovery
open GRF.E2InternalPolarityAndGenerativeInnocence
open GRF.F2WisdomIndividuationAndNovelty

-- ============================================================================
-- Section 1: Non-Reduction of Normative Obligations to Descriptive Graphs (P01)
-- ============================================================================

/-- Descriptive transition graph paired with an explicitly supplied normative
    obligation predicate (kept structurally separate from `admissible`). -/
structure NormativeSituation (S A : Type) where
  admissible : S → A → Prop
  obligated : S → A → Prop
  forbidden : S → A → Prop

def sitObligA : NormativeSituation Unit Bool where
  admissible _ _ := True
  obligated _ a := a = true
  forbidden _ a := a = false

def sitObligB : NormativeSituation Unit Bool where
  admissible _ _ := True
  obligated _ a := a = false
  forbidden _ a := a = true

/-- Theorem D2.1 (Same Descriptive Structure, Distinct Supplied Obligations):
    `sitObligA` and `sitObligB` share the exact same descriptive admissibility
    relation, yet carry incompatible supplied obligations — proving no function
    of descriptive admissibility alone determines obligation. -/
theorem d2_t1_same_descriptive_graph_distinct_supplied_obligations :
    (∀ s a, sitObligA.admissible s a ↔ sitObligB.admissible s a) ∧
    (sitObligA.obligated () true ∧ sitObligB.forbidden () true) ∧
    (¬ ∃ derive : (Unit → Bool → Prop) → (Unit → Bool → Prop),
      (∀ s a, derive sitObligA.admissible s a ↔ sitObligA.obligated s a) ∧
      (∀ s a, derive sitObligB.admissible s a ↔ sitObligB.obligated s a)) := by
  refine ⟨fun _ _ => Iff.rfl, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨derive, hA, hB⟩
  have h1 : derive sitObligA.admissible () true := (hA () true).mpr rfl
  have h2 : sitObligB.obligated () true := (hB () true).mp h1
  exact Bool.noConfusion h2

/-- A supplied normative constraint can forbid an act that is descriptively
    admissible and locally fitting (`nonmoral wisdom ≠ moral permissibility`). -/
def sitFitButForbidden : NormativeSituation Unit Bool where
  admissible _ _ := True
  obligated _ a := a = false
  forbidden _ a := a = true

def MorallyPermissible {S A : Type} (sit : NormativeSituation S A) (s : S) (a : A) : Prop :=
  sit.admissible s a ∧ ¬ sit.forbidden s a

/-- Theorem D2.2 (Normative Constraint Can Forbid Descriptively Fitting Act):
    Act `true` is descriptively admissible yet forbidden by the supplied normative
    constraint, separating descriptive fitness from moral permissibility. -/
theorem d2_t2_normative_constraint_can_forbid_descriptively_fitting_act :
    sitFitButForbidden.admissible () true ∧
    sitFitButForbidden.forbidden () true ∧
    ¬ MorallyPermissible sitFitButForbidden () true ∧
    MorallyPermissible sitFitButForbidden () false := by
  refine ⟨trivial, rfl, ?_, ⟨trivial, Bool.noConfusion⟩⟩
  rintro ⟨_, hnot⟩
  exact hnot rfl

-- ============================================================================
-- Section 2: Moral Patiency, Agency & Substrate Independence (P01)
-- ============================================================================

/-- Entity status record keeping moral patiency, moral agency, and substrate
    strictly separate. -/
structure ParticipantStatus where
  substrateTag : Nat
  hasPatiency : Bool
  hasAgency : Bool
  deriving DecidableEq, Repr

/-- Theorem D2.3 (Four-Way Separation of Patiency and Agency):
    All four combinations of `(hasPatiency, hasAgency)` are pairwise distinct;
    neither patiency nor agency entails the other. -/
theorem d2_t3_patiency_and_agency_four_way_separation :
    let neither : ParticipantStatus := ⟨0, false, false⟩
    let patientOnly : ParticipantStatus := ⟨0, true, false⟩
    let agentOnly : ParticipantStatus := ⟨0, false, true⟩
    let both : ParticipantStatus := ⟨0, true, true⟩
    neither ≠ patientOnly ∧
    neither ≠ agentOnly ∧
    neither ≠ both ∧
    patientOnly ≠ agentOnly ∧
    patientOnly ≠ both ∧
    agentOnly ≠ both := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Duty-of-care trigger depending solely on supplied `(hasPatiency, hasAgency)`
    status, never on `substrateTag`. -/
def TriggersCareDuty (p : ParticipantStatus) : Prop :=
  p.hasPatiency = true

/-- Theorem D2.4 (Substrate Independence Without Consciousness Claim):
    1. Any two entities sharing `(hasPatiency, hasAgency)` trigger identical care
       duties regardless of `substrateTag`.
    2. Identical descriptive output (`obsOut`) across substrates can still carry
       distinct externally supplied patiency statuses (zero claim to prove
       consciousness or derive patiency empirically). -/
theorem d2_t4_substrate_independence_without_consciousness_claim :
    (∀ s₁ s₂ : Nat, ∀ pa ag : Bool,
      TriggersCareDuty ⟨s₁, pa, ag⟩ ↔ TriggersCareDuty ⟨s₂, pa, ag⟩) ∧
    (let obsOut : Nat := 1
     let e1 : ParticipantStatus := ⟨1, true, false⟩
     let e2 : ParticipantStatus := ⟨2, false, false⟩
     obsOut = obsOut ∧ e1.substrateTag ≠ e2.substrateTag ∧
     TriggersCareDuty e1 ∧ ¬ TriggersCareDuty e2) := by
  refine ⟨fun _ _ _ _ => Iff.rfl, ⟨rfl, by decide, rfl, Bool.noConfusion⟩⟩

-- ============================================================================
-- Section 3: Harm/Benefit Vectors & Vulnerable-Participant Foreclosure (P01)
-- ============================================================================

/-- Multi-participant outcome vector (`p0`, `p1` majority; `p2` vulnerable patient). -/
structure HarmBenefitVector where
  gainP0 : Nat
  gainP1 : Nat
  foreclosesVulnerable : Bool
  deriving DecidableEq, Repr

def aggregateGain (v : HarmBenefitVector) : Nat := v.gainP0 + v.gainP1

def actHighSumForeclosing : HarmBenefitVector := ⟨5, 5, true⟩
def actLowerSumProtective : HarmBenefitVector := ⟨3, 3, false⟩

/-- Theorem D2.5 (Scalar Aggregation Masks Vulnerable-Participant Foreclosure):
    `actHighSumForeclosing` beats `actLowerSumProtective` on aggregate gain (`10 > 6`)
    yet forecloses the vulnerable participant (`true`), refuting scalar sum ranking. -/
theorem d2_t5_scalar_sum_masks_vulnerable_participant_foreclosure :
    aggregateGain actHighSumForeclosing > aggregateGain actLowerSumProtective ∧
    actHighSumForeclosing.foreclosesVulnerable = true ∧
    actLowerSumProtective.foreclosesVulnerable = false := by
  refine ⟨by decide, rfl, rfl⟩

/-- Ethical participation predicate requiring zero vulnerable-scope obstruction. -/
def EthicallyFitsAcrossScopes {D Ctx Scope α ρ : Type}
    (F : OrientationField D Ctx Scope α ρ) (d : D) (c : Ctx)
    (isVulnerable : Scope → Prop) : Prop :=
  ∀ s, isVulnerable s → ¬ ObstructsAt F d c s

/-- Theorem D2.6 (Local Win Incompatible With Vulnerable-Scope Obstruction):
    Directly reuses `E2`'s `mixedThreeScopeField` and `e2_t1`: even though scope `0`
    is enabled, obstruction on vulnerable scope `1` violates cross-scope ethical
    participation. -/
theorem d2_t6_local_win_incompatible_with_cross_scope_ethical_participation :
    EnablesAt mixedThreeScopeField () () ⟨0, by decide⟩ ∧
    ObstructsAt mixedThreeScopeField () () ⟨1, by decide⟩ ∧
    ¬ EthicallyFitsAcrossScopes mixedThreeScopeField () () (fun s => s.val = 1) := by
  have h1 := e2_t1_single_point_exclusivity_vs_cross_scope_coexistence
  refine ⟨h1.2.1, h1.2.2.1, ?_⟩
  intro hfit
  exact hfit ⟨1, by decide⟩ rfl h1.2.2.1

-- ============================================================================
-- Section 4: Intention, Knowledge, Action, Consequence & Accountability (P01/P05)
-- ============================================================================

inductive IntentKind where
  | benignCare
  | recklessIndifference
  | targetedHarm
  deriving DecidableEq, Repr

inductive KnowledgeState where
  | unforeseeable
  | foreseeable
  deriving DecidableEq, Repr

inductive OutcomeState where
  | noHarm
  | harmOccurred
  deriving DecidableEq, Repr

/-- Action record keeping external action distinct from intent, knowledge, and outcome. -/
structure ActionContext where
  actionId : Nat
  intent : IntentKind
  knowledge : KnowledgeState
  outcome : OutcomeState
  deriving DecidableEq, Repr

/-- Theorem D2.7 (Same External Action Diverges on Intent, Knowledge, and Outcome):
    Three records share the exact same `actionId = 7` yet differ pairwise across
    `intent`, `knowledge`, and `outcome`. -/
theorem d2_t7_same_action_diverges_on_intent_knowledge_and_outcome :
    let a1 : ActionContext := ⟨7, .benignCare, .unforeseeable, .harmOccurred⟩
    let a2 : ActionContext := ⟨7, .recklessIndifference, .foreseeable, .harmOccurred⟩
    let a3 : ActionContext := ⟨7, .targetedHarm, .foreseeable, .noHarm⟩
    a1.actionId = a2.actionId ∧ a2.actionId = a3.actionId ∧
    a1 ≠ a2 ∧ a2 ≠ a3 ∧ a1 ≠ a3 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide⟩

/-- Theorem D2.8 (Accountability & Restitution Distinct From Descriptive Repair):
    Directly reuses `E2`'s `e2_t14_descriptive_repair_independent_of_accountability_and_prior_harm`
    confirming identical descriptive repair traces carry distinct restitution records. -/
theorem d2_t8_accountability_and_restitution_distinct_from_descriptive_repair :
    let sharedTrace : RepairTrace := ⟨true, true⟩
    let recUnrepaired : AccountabilityRecord := ⟨sharedTrace, true, false⟩
    let recRestored : AccountabilityRecord := ⟨sharedTrace, true, true⟩
    recUnrepaired.trace = recRestored.trace ∧
    recUnrepaired.priorHarmIncurred = true ∧
    recUnrepaired.restitutionCompleted ≠ recRestored.restitutionCompleted ∧
    recUnrepaired ≠ recRestored :=
  e2_t14_descriptive_repair_independent_of_accountability_and_prior_harm

-- ============================================================================
-- Section 5: Tragic Conflicts & Epistemic Uncertainty Preservation (P01)
-- ============================================================================

/-- Finite tragic choice where every available option harms at least one patient. -/
def tragicHarm (opt : Fin 2) (patient : Fin 2) : Bool :=
  match opt.val, patient.val with
  | 0, 0 => true
  | 1, 1 => true
  | _, _ => false

/-- Theorem D2.9 (Tragic Conflict Preserved Without Fabricating Harm-Free Option):
    For every available option `opt ∈ Fin 2`, there exists a moral patient harmed
    by `opt`, proving no harm-free winner exists in this conflict. -/
theorem d2_t9_tragic_conflict_no_harm_free_option_without_collapse :
    ∀ opt : Fin 2, ∃ patient : Fin 2, tragicHarm opt patient = true := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact ⟨⟨0, by decide⟩, rfl⟩
  | 1 => exact ⟨⟨1, by decide⟩, rfl⟩
  | n + 2 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

/-- Theorem D2.10 (Epistemic Uncertainty Forbids Premature Moral Closure):
    Directly reuses `GRF.ProcessDiscovery.classifyClosureWithDomain` to prove that
    a moral outcome fiber carrying both a resolved benefit and an unresolved
    potential harm stays `.openPartial`, never `.closedUnique`. -/
theorem d2_t10_epistemic_uncertainty_forbids_premature_moral_closure :
    let mixedMoral : BranchFiber Nat String :=
      appendNonEmpty (pureBranch 1) (unresolvedBranch "uncertain_patient_harm")
    resolvedItems mixedMoral = [1] ∧
    unresolvedItems mixedMoral = ["uncertain_patient_harm"] ∧
    classifyClosureWithDomain mixedMoral (.exhaustiveAccounted "D2_moral") = .openPartial ∧
    classifyClosureWithDomain mixedMoral (.exhaustiveAccounted "D2_moral") ≠ .closedUnique := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h; cases h

-- ============================================================================
-- Section 6: Contestable Evaluator Governance & Applied-Wisdom Interface (P14)
-- ============================================================================

/-- Governance ruling record for an evaluator operating inside the system. -/
structure GovernanceCase (Eval : Type) where
  proposer : Eval
  reviewer : Eval
  hasProvenance : Bool
  hasAppealPath : Bool
  hasExitPath : Bool
  challenged : Bool

/-- Revision admission rule enforcing anti-self-certification (`proposer ≠ reviewer`),
    provenance, appeal, exit, and suspension under active challenge. -/
def AdmitsRevision {Eval : Type} (g : GovernanceCase Eval) : Prop :=
  g.proposer ≠ g.reviewer ∧
  g.hasProvenance = true ∧
  g.hasAppealPath = true ∧
  g.hasExitPath = true ∧
  g.challenged = false

/-- Theorem D2.11 (Anti-Self-Certification):
    No evaluator `e` may ever certify and admit its own revision. -/
theorem d2_t11_anti_self_certification_forbids_evaluator_self_approval
    {Eval : Type} (e : Eval) (prov app ex ch : Bool) :
    ¬ AdmitsRevision (⟨e, e, prov, app, ex, ch⟩ : GovernanceCase Eval) := by
  rintro ⟨hne, _⟩
  exact hne rfl

/-- Theorem D2.12 (Mutual Independence of Four Governance Safeguards):
    Independent reviewer, provenance, appeal path, and exit path are mutually
    independent — failing any single safeguard blocks `AdmitsRevision`. -/
theorem d2_t12_appeal_exit_and_provenance_mutually_independent :
    let ok : GovernanceCase (Fin 2) := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, true, true, true, false⟩
    let noIndep : GovernanceCase (Fin 2) := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, true, true, true, false⟩
    let noProv : GovernanceCase (Fin 2) := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, false, true, true, false⟩
    let noAppeal : GovernanceCase (Fin 2) := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, true, false, true, false⟩
    let noExit : GovernanceCase (Fin 2) := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, true, true, false, false⟩
    AdmitsRevision ok ∧
    ¬ AdmitsRevision noIndep ∧
    ¬ AdmitsRevision noProv ∧
    ¬ AdmitsRevision noAppeal ∧
    ¬ AdmitsRevision noExit := by
  refine ⟨⟨by decide, rfl, rfl, rfl, rfl⟩,
    by rintro ⟨h, _⟩; exact h rfl,
    by rintro ⟨_, h, _⟩; exact Bool.noConfusion h,
    by rintro ⟨_, _, h, _⟩; exact Bool.noConfusion h,
    by rintro ⟨_, _, _, h, _⟩; exact Bool.noConfusion h⟩

/-- Theorem D2.13 (Contestable Challenge Suspends Commit Without Bypass):
    Any actively challenged ruling suspends admission (`¬ AdmitsRevision`), even
    when all four structural safeguards hold. -/
theorem d2_t13_contestable_challenge_without_bypass {Eval : Type} (g : GovernanceCase Eval) :
    g.challenged = true → ¬ AdmitsRevision g := by
  intro hch ⟨_, _, _, _, hnot⟩
  rw [hch] at hnot
  exact Bool.noConfusion hnot

/-- Applied-wisdom interface integrating `F2` five-clause wisdom with `D2` moral
    patiency respect and contestable governance (mutually non-reducible!). -/
structure AppliedWisdomBundle (Eval : Type) where
  wisdom : WisdomProfile
  respectsPatiency : Bool
  governance : GovernanceCase Eval

def SatisfiesAppliedWisdom {Eval : Type} (b : AppliedWisdomBundle Eval) : Prop :=
  SatisfiesAllWisdomClauses b.wisdom ∧
  b.respectsPatiency = true ∧
  AdmitsRevision b.governance

/-- Theorem D2.14 (Applied-Wisdom Integration & Mutual Non-Reducibility):
    1. `F2` wisdom, `D2` patiency respect, and contestable governance are jointly
       satisfiable.
    2. Full `F2` wisdom alone does NOT entail `SatisfiesAppliedWisdom` when
       patiency respect fails (or governance fails).
    3. Patiency respect + valid governance alone do NOT entail `SatisfiesAppliedWisdom`
       when `F2` wisdom fails. -/
theorem d2_t14_applied_wisdom_interface_integrates_f2_wisdom_and_d2_patiency :
    let wFull : WisdomProfile := ⟨true, true, true, true, true⟩
    let wLack : WisdomProfile := ⟨true, false, true, true, true⟩
    let govOk : GovernanceCase (Fin 2) := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, true, true, true, false⟩
    let govBad : GovernanceCase (Fin 2) := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, true, true, true, false⟩
    SatisfiesAppliedWisdom ⟨wFull, true, govOk⟩ ∧
    ¬ SatisfiesAppliedWisdom ⟨wFull, false, govOk⟩ ∧
    ¬ SatisfiesAppliedWisdom ⟨wFull, true, govBad⟩ ∧
    ¬ SatisfiesAppliedWisdom ⟨wLack, true, govOk⟩ := by
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨by decide, rfl, rfl, rfl, rfl⟩⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨_, h, _⟩; exact Bool.noConfusion h
  · rintro ⟨_, _, h, _⟩; exact h rfl
  · rintro ⟨⟨_, h, _⟩, _⟩; exact Bool.noConfusion h

end GRF.D2AppliedWisdomAndMoralParticipation
