/-
  Foundational Contracts for Evidence-Sensitive Process Discovery (Revised)
  Toolchain: leanprover/lean4:v4.36.0
  Status: Constructive proof suite (zero sorry, zero native_decide, zero Classical.choice)
  Source Lineage: Popoff & Andreatta (2023), Meyer & Dickinson (2016), and Khaliq & Carroll (2013)
    (adapted to domain-agnostic, secular structural invariants; see LC-31/LC-34 provenance).
  Scope: Domain-agnostic, secular structural invariants and countermodels for:
    1. Non-collapsing `BranchFiber` evidence and `DomainAccounting` closure
       (replaces exclusive 3-way status for all multi-branch reasoning; empty
       resolved lists and silent dropping of `unresolved`/`obstructed`/`invalid`
       branches are unrepresentable).
    2. Blind structural contrast attribution & proxy separation (predictors
       receive observables only, never gold labels).
    3. Continuation-indexed process individuation guarded by witnessed support
       (identical all-`unresolved` profiles never merge as supported processes).
    4. Mixed-branch quotient preservation AND reflection (plus explicit
       countermodel showing forward-only quotienting fabricates chains and
       erases obstructions, and an explicit warning separating existential
       path projection from all-branch closure).
    5. Asymmetric, non-guaranteed reciprocal disclosure countermodels
       (illustrative possibility witnesses only, not an algorithmic law).

  Note: All definitions use abstract finite types and constructive logic only.
  These contracts establish formal structural guarantees and countermodels; they
  do not assert empirical discoveries in any specific natural or linguistic domain.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.ProcessDiscovery

-- ============================================================================
-- Section 1: Non-Collapsing Branch Evidence & Accounted-Domain Closure
-- ============================================================================

/-- Single-branch observational status tag ONLY.
    WARNING: This exclusive tag is strictly lossy when summarizing multiple
    branches and must NEVER be used as a closure certificate. -/
inductive EvidenceStatus where
  | resolved
  | obstructed
  | unknown
  deriving DecidableEq, Repr

/-- Non-empty fiber: makes vacuous empty branch collections unrepresentable. -/
structure NonEmptyFiber (α : Type) where
  head : α
  tail : List α
  deriving DecidableEq, Repr

def NonEmptyFiber.toList {α : Type} (ne : NonEmptyFiber α) : List α :=
  ne.head :: ne.tail

/-- Append two non-empty fibers while preserving every item in order. -/
def appendNonEmpty {α : Type} (a b : NonEmptyFiber α) : NonEmptyFiber α :=
  ⟨a.head, a.tail ++ (b.head :: b.tail)⟩

/-- Individual branch entry retaining explicit provenance (`ρ`) for every
    non-resolved branch so coexisting `resolved`, `unresolved`, `obstructed`,
    and `invalid` alternatives are never silently discarded. -/
inductive BranchItem (α ρ : Type) where
  | resolved (val : α)
  | unresolved (prov : ρ)
  | obstructed (prov : ρ)
  | invalid (prov : ρ)
  deriving DecidableEq, Repr

/-- Provenance-preserving, non-empty branch fiber. -/
abbrev BranchFiber (α ρ : Type) := NonEmptyFiber (BranchItem α ρ)

def pureBranch {α ρ : Type} (a : α) : BranchFiber α ρ := ⟨.resolved a, []⟩
def unresolvedBranch {α ρ : Type} (p : ρ) : BranchFiber α ρ := ⟨.unresolved p, []⟩
def obstructedBranch {α ρ : Type} (p : ρ) : BranchFiber α ρ := ⟨.obstructed p, []⟩
def invalidBranch {α ρ : Type} (p : ρ) : BranchFiber α ρ := ⟨.invalid p, []⟩

/-- Branch-provenance extractors. -/
def resolvedList {α ρ : Type} : List (BranchItem α ρ) → List α
  | [] => []
  | .resolved a :: rest => a :: resolvedList rest
  | _ :: rest => resolvedList rest

def unresolvedList {α ρ : Type} : List (BranchItem α ρ) → List ρ
  | [] => []
  | .unresolved p :: rest => p :: unresolvedList rest
  | _ :: rest => unresolvedList rest

def obstructedList {α ρ : Type} : List (BranchItem α ρ) → List ρ
  | [] => []
  | .obstructed p :: rest => p :: obstructedList rest
  | _ :: rest => obstructedList rest

def invalidList {α ρ : Type} : List (BranchItem α ρ) → List ρ
  | [] => []
  | .invalid p :: rest => p :: invalidList rest
  | _ :: rest => invalidList rest

def resolvedItems {α ρ : Type} (f : BranchFiber α ρ) : List α := resolvedList f.toList
def unresolvedItems {α ρ : Type} (f : BranchFiber α ρ) : List ρ := unresolvedList f.toList
def obstructedItems {α ρ : Type} (f : BranchFiber α ρ) : List ρ := obstructedList f.toList
def invalidItems {α ρ : Type} (f : BranchFiber α ρ) : List ρ := invalidList f.toList

/-- Explicit closure classification separating certified unique closure from
    mixed resolved+unresolved (`openPartial`) and multi-branch ambiguity. -/
inductive ClosureStatus where
  | invalid
  | closedUnique
  | closedMultiBranch
  | openPartial
  | openUnknownOnly
  | allObstructed
  deriving DecidableEq, Repr

/-- Raw closure classification over the supplied branch fiber. -/
def classifyClosure {α ρ : Type} (f : BranchFiber α ρ) : ClosureStatus :=
  match invalidItems f, unresolvedItems f, resolvedItems f with
  | _ :: _, _, _ => .invalid
  | [], _ :: _, _ :: _ => .openPartial
  | [], _ :: _, [] => .openUnknownOnly
  | [], [], [_] => .closedUnique
  | [], [], _ :: _ :: _ => .closedMultiBranch
  | [], [], [] => .allObstructed

/-- Candidate-domain accounting status: closure is always relative to an
    explicitly declared, exhaustively accounted candidate domain. -/
inductive DomainAccounting where
  | exhaustiveAccounted (domainId : String)
  | truncatedOrIncomplete (reason : String)
  | undeclared
  deriving DecidableEq, Repr

def domainAccountedOk : DomainAccounting → Bool
  | .exhaustiveAccounted d => !d.isEmpty
  | .truncatedOrIncomplete _ => false
  | .undeclared => false

/-- Domain-accounted closure classification: forbids `closedUnique`,
    `closedMultiBranch`, and `allObstructed` unless the candidate domain is
    explicitly accounted as exhaustive. `invalid` always dominates. -/
def classifyClosureWithDomain {α ρ : Type}
    (f : BranchFiber α ρ) (dom : DomainAccounting) : ClosureStatus :=
  let base := classifyClosure f
  if base == .invalid then .invalid
  else if domainAccountedOk dom then base
  else
    match base with
    | .closedUnique => .openPartial
    | .closedMultiBranch => .openPartial
    | .allObstructed => .openUnknownOnly
    | other => other

/-- Provenance-preserving monadic bind on `BranchFiber`: preserves every
    `unresolved`, `obstructed`, and `invalid` sibling while expanding resolved items. -/
def bindItem {α β ρ : Type} (k : α → BranchFiber β ρ) : BranchItem α ρ → BranchFiber β ρ
  | .resolved a => k a
  | .unresolved p => unresolvedBranch p
  | .obstructed p => obstructedBranch p
  | .invalid p => invalidBranch p

def bindTail {α β ρ : Type} (k : α → BranchFiber β ρ) (acc : BranchFiber β ρ) :
    List (BranchItem α ρ) → BranchFiber β ρ
  | [] => acc
  | item :: rest => bindTail k (appendNonEmpty acc (bindItem k item)) rest

def bindBranch {α β ρ : Type} (f : BranchFiber α ρ) (k : α → BranchFiber β ρ) : BranchFiber β ρ :=
  bindTail k (bindItem k f.head) f.tail

/-- Evaluate every candidate factor inside a non-empty fiber, appending ALL
    resulting branch items without dropping `unresolved`, `obstructed`, or `invalid`. -/
def evalFactorFiber {F α ρ : Type} (eval : F → BranchFiber α ρ)
    (fs : NonEmptyFiber F) : BranchFiber α ρ :=
  fs.tail.foldl (fun acc x => appendNonEmpty acc (eval x)) (eval fs.head)

/-- Helper: appending preserves membership of every `BranchItem` class. -/
theorem resolvedList_append {α ρ : Type} (xs ys : List (BranchItem α ρ)) :
    resolvedList (xs ++ ys) = resolvedList xs ++ resolvedList ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp [resolvedList, ih]

theorem unresolvedList_append {α ρ : Type} (xs ys : List (BranchItem α ρ)) :
    unresolvedList (xs ++ ys) = unresolvedList xs ++ unresolvedList ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp [unresolvedList, ih]

theorem obstructedList_append {α ρ : Type} (xs ys : List (BranchItem α ρ)) :
    obstructedList (xs ++ ys) = obstructedList xs ++ obstructedList ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp [obstructedList, ih]

theorem invalidList_append {α ρ : Type} (xs ys : List (BranchItem α ρ)) :
    invalidList (xs ++ ys) = invalidList xs ++ invalidList ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp [invalidList, ih]

theorem resolvedItems_append {α ρ : Type} (a b : BranchFiber α ρ) :
    resolvedItems (appendNonEmpty a b) = resolvedItems a ++ resolvedItems b := by
  unfold resolvedItems appendNonEmpty NonEmptyFiber.toList
  exact resolvedList_append (a.head :: a.tail) (b.head :: b.tail)

theorem unresolvedItems_append {α ρ : Type} (a b : BranchFiber α ρ) :
    unresolvedItems (appendNonEmpty a b) = unresolvedItems a ++ unresolvedItems b := by
  unfold unresolvedItems appendNonEmpty NonEmptyFiber.toList
  exact unresolvedList_append (a.head :: a.tail) (b.head :: b.tail)

theorem obstructedItems_append {α ρ : Type} (a b : BranchFiber α ρ) :
    obstructedItems (appendNonEmpty a b) = obstructedItems a ++ obstructedItems b := by
  unfold obstructedItems appendNonEmpty NonEmptyFiber.toList
  exact obstructedList_append (a.head :: a.tail) (b.head :: b.tail)

theorem invalidItems_append {α ρ : Type} (a b : BranchFiber α ρ) :
    invalidItems (appendNonEmpty a b) = invalidItems a ++ invalidItems b := by
  unfold invalidItems appendNonEmpty NonEmptyFiber.toList
  exact invalidList_append (a.head :: a.tail) (b.head :: b.tail)

/-- Theorem 1.1: Every `BranchFiber` contains at least one branch item; vacuous
    empty resolved lists are unrepresentable. -/
theorem branchFiber_never_empty {α ρ : Type} (f : BranchFiber α ρ) :
    f.toList.length ≥ 1 := by
  simp [NonEmptyFiber.toList]

/-- Theorem 1.2: Mixed `resolved` + `unresolved` preserves BOTH the resolved
    value AND the unresolved provenance, and stays `.openPartial` even under an
    exhaustively accounted domain. -/
theorem mixed_resolved_and_unknown_stays_openPartial :
    let eval : Bool → BranchFiber Nat String :=
      fun b => if b then pureBranch 7 else unresolvedBranch "gap_a"
    let out := evalFactorFiber eval ⟨true, [false]⟩
    resolvedItems out = [7] ∧
    unresolvedItems out = ["gap_a"] ∧
    classifyClosureWithDomain out (.exhaustiveAccounted "D") = .openPartial := by
  refine ⟨rfl, rfl, rfl⟩

/-- Theorem 1.3: Mixed `resolved` + `obstructed` retains BOTH the resolved
    target AND the obstructed provenance. -/
theorem mixed_resolved_and_obstructed_preserves_provenance :
    let eval : Bool → BranchFiber Nat String :=
      fun b => if b then pureBranch 3 else obstructedBranch "blocked_b"
    let out := evalFactorFiber eval ⟨true, [false]⟩
    resolvedItems out = [3] ∧
    obstructedItems out = ["blocked_b"] ∧
    unresolvedItems out = [] ∧
    classifyClosureWithDomain out (.exhaustiveAccounted "D") = .closedUnique ∧
    classifyClosureWithDomain out (.truncatedOrIncomplete "cap") = .openPartial := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 1.4: All-obstructed fibers classify as `.allObstructed` ONLY under an
    exhaustively accounted non-empty domain; truncated or undeclared domains
    downgrade to `.openUnknownOnly` (never falsely claiming all possibilities blocked). -/
theorem all_obstructed_accounted_vs_incomplete :
    let eval : Bool → BranchFiber Nat String :=
      fun b => if b then obstructedBranch "obs_1" else obstructedBranch "obs_2"
    let single := evalFactorFiber eval ⟨true, []⟩
    let pair := evalFactorFiber eval ⟨true, [false]⟩
    obstructedItems single = ["obs_1"] ∧
    classifyClosureWithDomain single (.exhaustiveAccounted "D") = .allObstructed ∧
    classifyClosureWithDomain single (.truncatedOrIncomplete "partial") = .openUnknownOnly ∧
    classifyClosureWithDomain single .undeclared = .openUnknownOnly ∧
    classifyClosureWithDomain pair (.exhaustiveAccounted "D") = .allObstructed ∧
    classifyClosureWithDomain pair (.exhaustiveAccounted "") = .openUnknownOnly := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 1.5: An `invalid` branch dominates every other status, even alongside
    resolved branches and an exhaustively accounted domain. -/
theorem invalid_branch_dominates_closure :
    let mixed : BranchFiber Nat String := ⟨.resolved 1, [.invalid "bad_cert"]⟩
    invalidItems mixed = ["bad_cert"] ∧
    classifyClosureWithDomain mixed (.exhaustiveAccounted "D") = .invalid := by
  refine ⟨rfl, rfl⟩

-- ============================================================================
-- Section 2: Blind Structural Contrast Attribution & Proxy Separation
-- ============================================================================

/-- Explicit decision cause distinguishing genuine structural contrast from
    tie-break fallbacks, majority/default priors, and abstentions. -/
inductive DecisionCause where
  | directStructuralContrast
  | tieBreakFallback
  | majorityOrDefaultPrior
  | abstainedUnknown
  deriving DecidableEq, Repr

/-- Evaluation case keeping observables strictly separate from gold adjudication. -/
structure BlindCase (Obs : Type) where
  obs : Obs
  goldTruth : EvidenceStatus
  deriving DecidableEq, Repr

/-- A blind predictor receives ONLY `Obs`, never `goldTruth`. -/
abbrev BlindPredictor (Obs : Type) := Obs → (EvidenceStatus × DecisionCause)

/-- A predictor exhibits genuine structural contrast iff it produces distinct
    status outputs on at least two distinct observable inputs. -/
def HasGenuineStructuralContrast {Obs : Type} (pred : BlindPredictor Obs) : Prop :=
  ∃ x y, (pred x).1 ≠ (pred y).1

/-- Run a blind predictor over cases without exposing `goldTruth` to `pred`. -/
def evalBlind {Obs : Type} (pred : BlindPredictor Obs) (cases : List (BlindCase Obs)) :
    List (BlindCase Obs × (EvidenceStatus × DecisionCause)) :=
  cases.map (fun c => (c, pred c.obs))

def rawCorrectCount {Obs : Type} :
    List (BlindCase Obs × (EvidenceStatus × DecisionCause)) → Nat
  | [] => 0
  | (c, (p, _)) :: rest => (if p == c.goldTruth then 1 else 0) + rawCorrectCount rest

def obstructionHits {Obs : Type} :
    List (BlindCase Obs × (EvidenceStatus × DecisionCause)) → Nat
  | [] => 0
  | (c, (p, _)) :: rest =>
    (if c.goldTruth == .obstructed && p == .obstructed then 1 else 0) + obstructionHits rest

def obstructionTotal {Obs : Type} :
    List (BlindCase Obs × (EvidenceStatus × DecisionCause)) → Nat
  | [] => 0
  | (c, _) :: rest => (if c.goldTruth == .obstructed then 1 else 0) + obstructionTotal rest

def falseExclusions {Obs : Type} :
    List (BlindCase Obs × (EvidenceStatus × DecisionCause)) → Nat
  | [] => 0
  | (c, (p, _)) :: rest =>
    (if c.goldTruth == .resolved && p == .obstructed then 1 else 0) + falseExclusions rest

def falseObstructionFromUnknown {Obs : Type} :
    List (BlindCase Obs × (EvidenceStatus × DecisionCause)) → Nat
  | [] => 0
  | (c, (p, _)) :: rest =>
    (if c.goldTruth == .unknown && p == .obstructed then 1 else 0) + falseObstructionFromUnknown rest

/-- Valid direct structural contrast count requires BOTH exact match AND explicit
    `directStructuralContrast` cause (never counting majority priors or tie-breaks). -/
def validDirectContrastCount {Obs : Type} :
    List (BlindCase Obs × (EvidenceStatus × DecisionCause)) → Nat
  | [] => 0
  | (c, (p, cause)) :: rest =>
    (if p == c.goldTruth && cause == .directStructuralContrast then 1 else 0) +
      validDirectContrastCount rest

def tieBreakFallbackCount {Obs : Type} :
    List (BlindCase Obs × (EvidenceStatus × DecisionCause)) → Nat
  | [] => 0
  | (c, (p, cause)) :: rest =>
    (if p == c.goldTruth && cause == .tieBreakFallback then 1 else 0) +
      tieBreakFallbackCount rest

/-- Theorem 2.1a: No constant-output predictor (even one dishonestly labeled
    `directStructuralContrast`) can satisfy `HasGenuineStructuralContrast`. -/
theorem constant_output_lacks_structural_contrast {Obs : Type}
    (pred : BlindPredictor Obs) (s : EvidenceStatus)
    (hconst : ∀ x, (pred x).1 = s) :
    ¬ HasGenuineStructuralContrast pred := by
  rintro ⟨x, y, hne⟩
  exact hne ((hconst x).trans (hconst y).symm)

private def blindImbalancedCases : List (BlindCase Bool) :=
  [ ⟨false, .resolved⟩, ⟨false, .resolved⟩, ⟨false, .resolved⟩
  , ⟨false, .resolved⟩, ⟨false, .resolved⟩, ⟨false, .resolved⟩
  , ⟨false, .resolved⟩, ⟨false, .resolved⟩, ⟨false, .resolved⟩
  , ⟨true, .obstructed⟩ ]

private def blindMajorityPred : BlindPredictor Bool :=
  fun _ => (.resolved, .majorityOrDefaultPrior)

private def blindObsDiscriminator : BlindPredictor Bool :=
  fun obs => if obs then (.obstructed, .directStructuralContrast)
             else (.resolved, .directStructuralContrast)

/-- Theorem 2.1b: On a blind 10-case benchmark (`9` resolved, `1` obstructed),
    a constant-output majority predictor gets `9/10` raw accuracy and `0` false
    exclusions yet `0/1` obstruction recall, `0` direct contrast wins, and lacks
    structural contrast — whereas an observable-only discriminator achieves
    `HasGenuineStructuralContrast`, `10/10` raw accuracy, `1/1` obstruction recall,
    and `10` direct structural contrast wins without ever seeing `goldTruth`. -/
theorem constant_output_high_accuracy_zero_obstruction_recall :
    let majRun := evalBlind blindMajorityPred blindImbalancedCases
    let discRun := evalBlind blindObsDiscriminator blindImbalancedCases
    ¬ HasGenuineStructuralContrast blindMajorityPred ∧
    rawCorrectCount majRun = 9 ∧
    falseExclusions majRun = 0 ∧
    obstructionTotal majRun = 1 ∧
    obstructionHits majRun = 0 ∧
    validDirectContrastCount majRun = 0 ∧
    HasGenuineStructuralContrast blindObsDiscriminator ∧
    rawCorrectCount discRun = 10 ∧
    obstructionHits discRun = 1 ∧
    validDirectContrastCount discRun = 10 ∧
    falseExclusions discRun = 0 := by
  refine ⟨constant_output_lacks_structural_contrast blindMajorityPred .resolved (fun _ => rfl),
    by decide, by decide, by decide, by decide, by decide,
    ⟨false, true, by decide⟩,
    by decide, by decide, by decide, by decide⟩

private def blindTieBreakCases : List (BlindCase Bool) :=
  [ ⟨false, .resolved⟩, ⟨false, .resolved⟩, ⟨true, .obstructed⟩, ⟨false, .resolved⟩ ]

private def blindTieBreakPred : BlindPredictor Bool :=
  fun obs => if obs then (.obstructed, .tieBreakFallback)
             else (.resolved, .tieBreakFallback)

/-- Theorem 2.2: A blind predictor relying strictly on tie-break fallbacks can
    score `4/4` raw wins while recording `0/4` valid direct structural contrast wins. -/
theorem tiebreak_accuracy_masks_zero_direct_contrast :
    let tbRun := evalBlind blindTieBreakPred blindTieBreakCases
    rawCorrectCount tbRun = 4 ∧
    tieBreakFallbackCount tbRun = 4 ∧
    validDirectContrastCount tbRun = 0 := by
  decide

structure StatusEncoding where
  bits : Nat
  decode : EvidenceStatus → EvidenceStatus

private def lossyShortEnc : StatusEncoding where
  bits := 1
  decode
    | .resolved => .resolved
    | .obstructed => .resolved
    | .unknown => .unknown

private def faithfulLongEnc : StatusEncoding where
  bits := 2
  decode := id

/-- Theorem 2.3: Lower description length does not imply relational fidelity; a
    shorter encoding can collapse an obstructed state onto `resolved`. -/
theorem shorter_description_length_can_erase_obstruction :
    lossyShortEnc.bits < faithfulLongEnc.bits ∧
    lossyShortEnc.decode .obstructed = .resolved ∧
    lossyShortEnc.decode .obstructed ≠ .obstructed ∧
    (∀ s, faithfulLongEnc.decode s = s) := by
  refine ⟨by decide, rfl, ?_, fun _ => rfl⟩
  intro h; cases h

private def blindUnknownCases : List (BlindCase Bool) :=
  [ ⟨true, .unknown⟩, ⟨false, .resolved⟩ ]

private def collapseUnknownPred : BlindPredictor Bool :=
  fun obs => if obs then (.obstructed, .directStructuralContrast)
             else (.resolved, .directStructuralContrast)

private def preserveUnknownPred : BlindPredictor Bool :=
  fun obs => if obs then (.unknown, .abstainedUnknown)
             else (.resolved, .directStructuralContrast)

/-- Theorem 2.4: Absence of evidence (`unknown`) is distinct from demonstrated
    obstruction (`obstructed`); collapsing `unknown → obstructed` creates spurious
    obstructions. -/
theorem collapsing_unknown_to_obstructed_creates_false_obstruction :
    EvidenceStatus.unknown ≠ EvidenceStatus.obstructed ∧
    falseObstructionFromUnknown (evalBlind collapseUnknownPred blindUnknownCases) > 0 ∧
    falseObstructionFromUnknown (evalBlind preserveUnknownPred blindUnknownCases) = 0 := by
  refine ⟨?_, by decide, by decide⟩
  intro h; cases h

-- ============================================================================
-- Section 3: Continuation-Indexed Process Individuation With Support Guard
-- ============================================================================

/-- Orthogonal multi-cause factor triple pairing peripheral attachment, interior
    discontinuous core, and shaping pattern tier. -/
structure MultiCauseFactor (P C T : Type) where
  periph : P
  core : C
  pattern : T
  deriving DecidableEq, Repr

/-- Continuation profile mapping contexts to non-collapsing `BranchFiber`s. -/
abbrev BranchProfile (Ctx α ρ : Type) := Ctx → BranchFiber α ρ

/-- Extensional equality of supplied continuation profiles on a stipulated context
    domain. WARNING: Alone, `ProfileEq` can equate two completely unattested
    all-`unresolved` profiles and is therefore NOT sufficient to merge processes. -/
def ProfileEq {Ctx α ρ : Type} (p₁ p₂ : BranchProfile Ctx α ρ) : Prop :=
  ∀ c, p₁ c = p₂ c

/-- Witnessed support requires at least one context carrying a resolved target or
    demonstrated obstruction (excluding all-`unresolved` profiles). -/
def HasWitnessedSupport {Ctx α ρ : Type} (p : BranchProfile Ctx α ρ) : Prop :=
  ∃ c, resolvedItems (p c) ≠ [] ∨ obstructedItems (p c) ≠ []

/-- Guarded process equivalence: equal supplied profiles WITH witnessed support. -/
def SupportedProcessEquiv {Ctx α ρ : Type} (p₁ p₂ : BranchProfile Ctx α ρ) : Prop :=
  ProfileEq p₁ p₂ ∧ HasWitnessedSupport p₁

theorem profileEq_refl {Ctx α ρ : Type} (p : BranchProfile Ctx α ρ) : ProfileEq p p :=
  fun _ => rfl

theorem profileEq_symm {Ctx α ρ : Type} {p₁ p₂ : BranchProfile Ctx α ρ}
    (h : ProfileEq p₁ p₂) : ProfileEq p₂ p₁ :=
  fun c => (h c).symm

theorem profileEq_trans {Ctx α ρ : Type} {p₁ p₂ p₃ : BranchProfile Ctx α ρ}
    (h₁₂ : ProfileEq p₁ p₂) (h₂₃ : ProfileEq p₂ p₃) : ProfileEq p₁ p₃ :=
  fun c => (h₁₂ c).trans (h₂₃ c)

theorem supportedProcessEquiv_symm {Ctx α ρ : Type} {p₁ p₂ : BranchProfile Ctx α ρ}
    (h : SupportedProcessEquiv p₁ p₂) : SupportedProcessEquiv p₂ p₁ := by
  rcases h with ⟨heq, c, hsup⟩
  exact ⟨profileEq_symm heq, c, by simpa [heq c] using hsup⟩

theorem supportedProcessEquiv_trans {Ctx α ρ : Type} {p₁ p₂ p₃ : BranchProfile Ctx α ρ}
    (h₁₂ : SupportedProcessEquiv p₁ p₂) (h₂₃ : SupportedProcessEquiv p₂ p₃) :
    SupportedProcessEquiv p₁ p₃ :=
  ⟨profileEq_trans h₁₂.1 h₂₃.1, h₁₂.2⟩

/-- Theorem 3.1: Two identical all-`unresolved` profiles satisfy `ProfileEq` yet
    strictly FAIL `SupportedProcessEquiv`, preventing vacuous merging of unattested
    processes. -/
theorem all_unknown_profiles_satisfy_profileEq_but_fail_supported_equiv :
    let u₁ : BranchProfile Bool Nat String := fun _ => unresolvedBranch "no_obs"
    let u₂ : BranchProfile Bool Nat String := fun _ => unresolvedBranch "no_obs"
    ProfileEq u₁ u₂ ∧ ¬ SupportedProcessEquiv u₁ u₂ := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨_, _, hsup⟩
  rcases hsup with hres | hobs
  · exact hres rfl
  · exact hobs rfl

def mapBranchItem {A B ρ : Type} (f : A → B) : BranchItem A ρ → BranchItem B ρ
  | .resolved a => .resolved (f a)
  | .unresolved p => .unresolved p
  | .obstructed p => .obstructed p
  | .invalid p => .invalid p

def mapBranchFiber {A B ρ : Type} (f : A → B) (bf : BranchFiber A ρ) : BranchFiber B ρ :=
  ⟨mapBranchItem f bf.head, bf.tail.map (mapBranchItem f)⟩

def mapBranchProfile {Ctx A B ρ : Type} (f : A → B) (p : BranchProfile Ctx A ρ) :
    BranchProfile Ctx B ρ :=
  fun c => mapBranchFiber f (p c)

private theorem list_map_branchItem_inv {A B ρ : Type} (f : A → B) (g : B → A)
    (hgf : ∀ a, g (f a) = a) :
    ∀ xs : List (BranchItem A ρ), (xs.map (mapBranchItem f)).map (mapBranchItem g) = xs
  | [] => rfl
  | .resolved a :: xs => by
    simp only [List.map_cons, mapBranchItem, hgf a, list_map_branchItem_inv f g hgf xs]
  | .unresolved p :: xs => by
    simp only [List.map_cons, mapBranchItem, list_map_branchItem_inv f g hgf xs]
  | .obstructed p :: xs => by
    simp only [List.map_cons, mapBranchItem, list_map_branchItem_inv f g hgf xs]
  | .invalid p :: xs => by
    simp only [List.map_cons, mapBranchItem, list_map_branchItem_inv f g hgf xs]

private theorem mapBranchFiber_inv {A B ρ : Type} (f : A → B) (g : B → A)
    (hgf : ∀ a, g (f a) = a) (bf : BranchFiber A ρ) :
    mapBranchFiber g (mapBranchFiber f bf) = bf := by
  cases bf with
  | mk h t =>
    unfold mapBranchFiber
    have hh : mapBranchItem g (mapBranchItem f h) = h := by
      cases h <;> simp [mapBranchItem, hgf]
    simp only [hh, list_map_branchItem_inv f g hgf t]

/-- Theorem 3.2: Transport along any map with a left inverse preserves `ProfileEq`
    iff-wise (formal transport lemma, NOT a leakage certification). -/
theorem bijective_relabeling_preserves_profileEq {Ctx A B ρ : Type}
    (f : A → B) (g : B → A) (hgf : ∀ a, g (f a) = a)
    (p₁ p₂ : BranchProfile Ctx A ρ) :
    ProfileEq p₁ p₂ ↔ ProfileEq (mapBranchProfile f p₁) (mapBranchProfile f p₂) := by
  constructor
  · intro h c; simp only [mapBranchProfile, h c]
  · intro h c
    have hc := congrArg (mapBranchFiber g) (h c)
    simp only [mapBranchProfile, mapBranchFiber_inv f g hgf] at hc
    exact hc

/-- Constructed possibility witness: identical surface symbol can carry distinct
    factors and diverging branch profiles (NOT an empirical discovery claim). -/
def homographBranchA : BranchProfile Bool (Fin 2) String
  | false => pureBranch ⟨0, by omega⟩
  | true => obstructedBranch "ctx_true_blocked"

def homographBranchB : BranchProfile Bool (Fin 2) String
  | false => obstructedBranch "ctx_false_blocked"
  | true => pureBranch ⟨1, by omega⟩

theorem homograph_splits_under_branch_profile :
    let surf₁ : Fin 2 := ⟨0, by omega⟩
    let surf₂ : Fin 2 := ⟨0, by omega⟩
    let f₁ : MultiCauseFactor Bool (Fin 2) Bool := ⟨false, ⟨0, by omega⟩, false⟩
    let f₂ : MultiCauseFactor Bool (Fin 2) Bool := ⟨false, ⟨1, by omega⟩, true⟩
    surf₁ = surf₂ ∧ f₁ ≠ f₂ ∧ ¬ ProfileEq homographBranchA homographBranchB := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h; cases h
  · intro h
    have hf := h false
    cases hf

/-- Constructed possibility witness: distinct surfaces and cores can share a
    supported continuation profile (stipulated witness, NOT empirical discovery). -/
theorem cross_core_process_unity_witness :
    let surf₁ : Fin 2 := ⟨0, by omega⟩
    let surf₂ : Fin 2 := ⟨1, by omega⟩
    let f₁ : MultiCauseFactor Bool (Fin 2) Bool := ⟨false, ⟨0, by omega⟩, true⟩
    let f₂ : MultiCauseFactor Bool (Fin 2) Bool := ⟨true, ⟨1, by omega⟩, true⟩
    let shared : BranchProfile Bool (Fin 2) String := fun c =>
      if c then pureBranch ⟨1, by omega⟩ else obstructedBranch "shared_obs"
    surf₁ ≠ surf₂ ∧ f₁.core ≠ f₂.core ∧ SupportedProcessEquiv shared shared := by
  refine ⟨?_, ?_, fun _ => rfl, ⟨true, Or.inl (by intro h; cases h)⟩⟩
  · intro h; cases h
  · intro h; cases h

/-- Theorem 3.3: Premature `argmax` collapse drops the valid continuation AND
    loses the obstructed branch provenance, whereas `evalFactorFiber` retains both. -/
theorem premature_argmax_collapse_loses_valid_and_provenance :
    let prior : Fin 2 → Nat := fun i => if i.val == 0 then 3 else 1
    let eval : Fin 2 → BranchFiber (Fin 1) String := fun i =>
      if i.val == 0 then obstructedBranch "high_prior_blocked"
      else pureBranch ⟨0, by omega⟩
    let f₁ : Fin 2 := ⟨0, by omega⟩
    let f₂ : Fin 2 := ⟨1, by omega⟩
    let full := evalFactorFiber eval ⟨f₁, [f₂]⟩
    prior f₁ > prior f₂ ∧
    resolvedItems (eval f₁) = [] ∧
    resolvedItems full = [⟨0, by omega⟩] ∧
    obstructedItems full = ["high_prior_blocked"] := by
  refine ⟨by decide, rfl, rfl, rfl⟩

-- ============================================================================
-- Section 4: Mixed-Branch Quotient Preservation AND Reflection
-- ============================================================================

/-- Multi-valued, mixed-evidence transition system preserving coexisting
    `resolved`, `unresolved`, `obstructed`, and `invalid` branches. -/
structure BranchSystem (S Op ρ : Type) where
  step : S → Op → BranchFiber S ρ

/-- Multi-step reachability predicates over a `BranchSystem` preserving all four
    branch categories across composed operation sequences. -/
def CanResolveBranchSeq {S Op ρ : Type} (sys : BranchSystem S Op ρ) : S → List Op → S → Prop
  | s, [], t => t = s
  | s, op :: rest, t => ∃ u, u ∈ resolvedItems (sys.step s op) ∧ CanResolveBranchSeq sys u rest t

def CanUnresolvedBranchSeq {S Op ρ : Type} (sys : BranchSystem S Op ρ) : S → List Op → ρ → Prop
  | _, [], _ => False
  | s, op :: rest, p =>
    p ∈ unresolvedItems (sys.step s op) ∨
      ∃ u, u ∈ resolvedItems (sys.step s op) ∧ CanUnresolvedBranchSeq sys u rest p

def CanObstructBranchSeq {S Op ρ : Type} (sys : BranchSystem S Op ρ) : S → List Op → ρ → Prop
  | _, [], _ => False
  | s, op :: rest, p =>
    p ∈ obstructedItems (sys.step s op) ∨
      ∃ u, u ∈ resolvedItems (sys.step s op) ∧ CanObstructBranchSeq sys u rest p

def CanInvalidBranchSeq {S Op ρ : Type} (sys : BranchSystem S Op ρ) : S → List Op → ρ → Prop
  | _, [], _ => False
  | s, op :: rest, p =>
    p ∈ invalidItems (sys.step s op) ∨
      ∃ u, u ∈ resolvedItems (sys.step s op) ∧ CanInvalidBranchSeq sys u rest p

/-- Weak forward-only preservation on resolved items only (insufficient!). -/
def ForwardBranchPreserves {S Q Op ρ : Type} (q : S → Q)
    (sys : BranchSystem S Op ρ) (tgt : BranchSystem Q Op ρ) : Prop :=
  ∀ s op u, u ∈ resolvedItems (sys.step s op) → q u ∈ resolvedItems (tgt.step (q s) op)

/-- Mixed-branch local bisimulation quotient: preserves AND reflects every
    `resolved`, `unresolved`, `obstructed`, and `invalid` branch with provenance. -/
structure BranchBisimQuotient {S Q Op ρ : Type} (q : S → Q)
    (sys : BranchSystem S Op ρ) (tgt : BranchSystem Q Op ρ) : Prop where
  resolved_preserve : ∀ s op u, u ∈ resolvedItems (sys.step s op) →
    q u ∈ resolvedItems (tgt.step (q s) op)
  resolved_reflect : ∀ s op v, v ∈ resolvedItems (tgt.step (q s) op) →
    ∃ u, u ∈ resolvedItems (sys.step s op) ∧ q u = v
  unresolved_iff : ∀ s op p,
    p ∈ unresolvedItems (sys.step s op) ↔ p ∈ unresolvedItems (tgt.step (q s) op)
  obstructed_iff : ∀ s op p,
    p ∈ obstructedItems (sys.step s op) ↔ p ∈ obstructedItems (tgt.step (q s) op)
  invalid_iff : ∀ s op p,
    p ∈ invalidItems (sys.step s op) ↔ p ∈ invalidItems (tgt.step (q s) op)

/-- Theorem 4.1: `BranchBisimQuotient` preserves all multi-step resolved paths. -/
theorem branch_quotient_preserves_resolved_seq {S Q Op ρ : Type} (q : S → Q)
    (sys : BranchSystem S Op ρ) (tgt : BranchSystem Q Op ρ)
    (hQ : BranchBisimQuotient q sys tgt) :
    ∀ ops s t, CanResolveBranchSeq sys s ops t → CanResolveBranchSeq tgt (q s) ops (q t)
  | [], _, _, h => congrArg q h
  | op :: rest, s, t, ⟨u, hu, hrest⟩ =>
    ⟨q u, hQ.resolved_preserve s op u hu,
      branch_quotient_preserves_resolved_seq q sys tgt hQ rest u t hrest⟩

/-- Theorem 4.2 (No spurious compositions): Every resolved path in the quotient
    reflects back to an actual witnessed path in the source system. -/
theorem branch_quotient_reflects_resolved_seq {S Q Op ρ : Type} (q : S → Q)
    (sys : BranchSystem S Op ρ) (tgt : BranchSystem Q Op ρ)
    (hQ : BranchBisimQuotient q sys tgt) :
    ∀ ops s v, CanResolveBranchSeq tgt (q s) ops v → ∃ t, CanResolveBranchSeq sys s ops t ∧ q t = v
  | [], s, v, h => ⟨s, rfl, h.symm⟩
  | op :: rest, s, v, ⟨w, hw, hrest⟩ => by
    obtain ⟨u, hu, hqu⟩ := hQ.resolved_reflect s op w hw
    rw [← hqu] at hrest
    obtain ⟨t, hres, hqt⟩ := branch_quotient_reflects_resolved_seq q sys tgt hQ rest u v hrest
    exact ⟨t, ⟨u, hu, hres⟩, hqt⟩

/-- Theorem 4.3: Preserves AND reflects multi-step `unresolved` provenance. -/
theorem branch_quotient_preserves_and_reflects_unresolved_seq {S Q Op ρ : Type} (q : S → Q)
    (sys : BranchSystem S Op ρ) (tgt : BranchSystem Q Op ρ)
    (hQ : BranchBisimQuotient q sys tgt) :
    ∀ ops s p, CanUnresolvedBranchSeq sys s ops p ↔ CanUnresolvedBranchSeq tgt (q s) ops p
  | [], _, _ => Iff.rfl
  | op :: rest, s, p => by
    constructor
    · intro h
      rcases h with hp | ⟨u, hu, hrest⟩
      · exact Or.inl ((hQ.unresolved_iff s op p).mp hp)
      · exact Or.inr ⟨q u, hQ.resolved_preserve s op u hu,
          (branch_quotient_preserves_and_reflects_unresolved_seq q sys tgt hQ rest u p).mp hrest⟩
    · intro h
      rcases h with hp | ⟨w, hw, hrest⟩
      · exact Or.inl ((hQ.unresolved_iff s op p).mpr hp)
      · obtain ⟨u, hu, hqu⟩ := hQ.resolved_reflect s op w hw
        rw [← hqu] at hrest
        exact Or.inr ⟨u, hu,
          (branch_quotient_preserves_and_reflects_unresolved_seq q sys tgt hQ rest u p).mpr hrest⟩

/-- Theorem 4.4: Preserves AND reflects multi-step `obstructed` provenance. -/
theorem branch_quotient_preserves_and_reflects_obstructed_seq {S Q Op ρ : Type} (q : S → Q)
    (sys : BranchSystem S Op ρ) (tgt : BranchSystem Q Op ρ)
    (hQ : BranchBisimQuotient q sys tgt) :
    ∀ ops s p, CanObstructBranchSeq sys s ops p ↔ CanObstructBranchSeq tgt (q s) ops p
  | [], _, _ => Iff.rfl
  | op :: rest, s, p => by
    constructor
    · intro h
      rcases h with hp | ⟨u, hu, hrest⟩
      · exact Or.inl ((hQ.obstructed_iff s op p).mp hp)
      · exact Or.inr ⟨q u, hQ.resolved_preserve s op u hu,
          (branch_quotient_preserves_and_reflects_obstructed_seq q sys tgt hQ rest u p).mp hrest⟩
    · intro h
      rcases h with hp | ⟨w, hw, hrest⟩
      · exact Or.inl ((hQ.obstructed_iff s op p).mpr hp)
      · obtain ⟨u, hu, hqu⟩ := hQ.resolved_reflect s op w hw
        rw [← hqu] at hrest
        exact Or.inr ⟨u, hu,
          (branch_quotient_preserves_and_reflects_obstructed_seq q sys tgt hQ rest u p).mpr hrest⟩

/-- Theorem 4.5: Preserves AND reflects multi-step `invalid` provenance. -/
theorem branch_quotient_preserves_and_reflects_invalid_seq {S Q Op ρ : Type} (q : S → Q)
    (sys : BranchSystem S Op ρ) (tgt : BranchSystem Q Op ρ)
    (hQ : BranchBisimQuotient q sys tgt) :
    ∀ ops s p, CanInvalidBranchSeq sys s ops p ↔ CanInvalidBranchSeq tgt (q s) ops p
  | [], _, _ => Iff.rfl
  | op :: rest, s, p => by
    constructor
    · intro h
      rcases h with hp | ⟨u, hu, hrest⟩
      · exact Or.inl ((hQ.invalid_iff s op p).mp hp)
      · exact Or.inr ⟨q u, hQ.resolved_preserve s op u hu,
          (branch_quotient_preserves_and_reflects_invalid_seq q sys tgt hQ rest u p).mp hrest⟩
    · intro h
      rcases h with hp | ⟨w, hw, hrest⟩
      · exact Or.inl ((hQ.invalid_iff s op p).mpr hp)
      · obtain ⟨u, hu, hqu⟩ := hQ.resolved_reflect s op w hw
        rw [← hqu] at hrest
        exact Or.inr ⟨u, hu,
          (branch_quotient_preserves_and_reflects_invalid_seq q sys tgt hQ rest u p).mpr hrest⟩

/-- Theorem 4.6: A `BranchBisimQuotient` can never erase an `unresolved` sibling
    to promote a partial step (`openPartial`) into a falsely `closedUnique` step. -/
theorem branch_quotient_forbids_promoting_openPartial_to_closedUnique {S Q Op ρ : Type}
    (q : S → Q) (sys : BranchSystem S Op ρ) (tgt : BranchSystem Q Op ρ)
    (hQ : BranchBisimQuotient q sys tgt) (s : S) (op : Op)
    (u : S) (hu : u ∈ resolvedItems (sys.step s op))
    (p : ρ) (hp : p ∈ unresolvedItems (sys.step s op))
    (dom : DomainAccounting) :
    classifyClosureWithDomain (tgt.step (q s) op) dom ≠ .closedUnique := by
  have hres : q u ∈ resolvedItems (tgt.step (q s) op) := hQ.resolved_preserve s op u hu
  have hunr : p ∈ unresolvedItems (tgt.step (q s) op) := (hQ.unresolved_iff s op p).mp hp
  unfold classifyClosureWithDomain classifyClosure
  cases hinv : invalidItems (tgt.step (q s) op) with
  | cons _ _ =>
    simp
  | nil =>
    cases hup : unresolvedItems (tgt.step (q s) op) with
    | nil =>
      rw [hup] at hunr
      cases hunr
    | cons _ _ =>
      cases hrl : resolvedItems (tgt.step (q s) op) with
      | nil =>
        rw [hrl] at hres
        cases hres
      | cons _ _ =>
        cases domainAccountedOk dom <;> simp

/-- Coarse quotient `Fin 3 → Fin 2` collapsing states `0` and `1`. -/
def coarseBranchQ (s : Fin 3) : Fin 2 :=
  if s.val == 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩

def srcMixedBranchSys : BranchSystem (Fin 3) Bool String where
  step s op :=
    match s.val, op with
    | 0, false => ⟨.resolved ⟨0, by omega⟩, [.unresolved "open_q0"]⟩
    | 0, true => obstructedBranch "blocked_0"
    | 1, false => pureBranch ⟨1, by omega⟩
    | 1, true => pureBranch ⟨2, by omega⟩
    | 2, _ => pureBranch ⟨2, by omega⟩
    | _, _ => unresolvedBranch "unseen"

def tgtCoarseBranchSys : BranchSystem (Fin 2) Bool String where
  step q op :=
    match q.val, op with
    | 0, false => pureBranch ⟨0, by omega⟩
    | 0, true => pureBranch ⟨1, by omega⟩
    | 1, _ => pureBranch ⟨1, by omega⟩
    | _, _ => unresolvedBranch "unseen"

/-- Theorem 4.7: A forward-only coarse quotient over `BranchSystem` can satisfy
    `ForwardBranchPreserves` while fabricating a fake resolved chain, erasing the
    obstructed branch, AND erasing the unresolved sibling provenance. -/
theorem forward_only_branch_quotient_fabricates_chain_and_erases_obstruction :
    ForwardBranchPreserves coarseBranchQ srcMixedBranchSys tgtCoarseBranchSys ∧
    CanObstructBranchSeq srcMixedBranchSys ⟨0, by omega⟩ [false, true] "blocked_0" ∧
    CanUnresolvedBranchSeq srcMixedBranchSys ⟨0, by omega⟩ [false] "open_q0" ∧
    (¬ ∃ t, CanResolveBranchSeq srcMixedBranchSys ⟨0, by omega⟩ [false, true] t) ∧
    CanResolveBranchSeq tgtCoarseBranchSys (coarseBranchQ ⟨0, by omega⟩) [false, true] ⟨1, by omega⟩ ∧
    (¬ CanObstructBranchSeq tgtCoarseBranchSys (coarseBranchQ ⟨0, by omega⟩) [false, true] "blocked_0") ∧
    (¬ CanUnresolvedBranchSeq tgtCoarseBranchSys (coarseBranchQ ⟨0, by omega⟩) [false] "open_q0") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s op u hu
    match s with
    | ⟨0, _⟩ =>
      cases op
      · simp [srcMixedBranchSys, resolvedItems, NonEmptyFiber.toList, resolvedList] at hu
        subst hu
        exact List.Mem.head _
      · simp [srcMixedBranchSys, obstructedBranch, resolvedItems, NonEmptyFiber.toList, resolvedList] at hu
    | ⟨1, _⟩ =>
      cases op
      · simp [srcMixedBranchSys, pureBranch, resolvedItems, NonEmptyFiber.toList, resolvedList] at hu
        subst hu
        exact List.Mem.head _
      · simp [srcMixedBranchSys, pureBranch, resolvedItems, NonEmptyFiber.toList, resolvedList] at hu
        subst hu
        exact List.Mem.head _
    | ⟨2, _⟩ =>
      cases op <;>
        (simp [srcMixedBranchSys, pureBranch, resolvedItems, NonEmptyFiber.toList, resolvedList] at hu;
         subst hu;
         exact List.Mem.head _)
  · exact Or.inr ⟨⟨0, by omega⟩, List.Mem.head _, Or.inl (List.Mem.head _)⟩
  · exact Or.inl (List.Mem.head _)
  · rintro ⟨t, ⟨u, hu, u₂, hu₂, _⟩⟩
    simp [srcMixedBranchSys, resolvedItems, NonEmptyFiber.toList, resolvedList] at hu
    subst hu
    simp [srcMixedBranchSys, obstructedBranch, resolvedItems, NonEmptyFiber.toList, resolvedList] at hu₂
  · exact ⟨⟨0, by omega⟩, List.Mem.head _, ⟨⟨1, by omega⟩, List.Mem.head _, rfl⟩⟩
  · intro h
    rcases h with hp | ⟨u, hu, hrest⟩
    · simp [tgtCoarseBranchSys, coarseBranchQ, pureBranch, obstructedItems, NonEmptyFiber.toList, obstructedList] at hp
    · simp [tgtCoarseBranchSys, coarseBranchQ, pureBranch, resolvedItems, NonEmptyFiber.toList, resolvedList] at hu
      subst hu
      rcases hrest with hp₂ | ⟨u₂, _, hfalse⟩
      · simp [tgtCoarseBranchSys, pureBranch, obstructedItems, NonEmptyFiber.toList, obstructedList] at hp₂
      · exact hfalse
  · intro h
    rcases h with hp | ⟨_, _, hfalse⟩
    · simp [tgtCoarseBranchSys, coarseBranchQ, pureBranch, unresolvedItems, NonEmptyFiber.toList, unresolvedList] at hp
    · exact hfalse

-- ----------------------------------------------------------------------------
-- Finite same-domain relational matrix composition (NOT full categorical profunctor!)
-- ----------------------------------------------------------------------------

/-- Finite same-domain branch-preserving relational matrix.
    NOTE: Explicitly a finite relational matrix, NOT a full categorical profunctor
    with functorial variance actions. -/
abbrev FiniteBranchRelMatrix (n : Nat) (ρ : Type) :=
  Fin n → Fin n → BranchFiber Unit ρ

/-- Lossy existential projection asking only whether some resolved witness exists.
    WARNING: Never use this projection as a closure certificate. -/
def hasResolvedPath {ρ : Type} (bf : BranchFiber Unit ρ) : Bool :=
  !(resolvedItems bf).isEmpty

/-- Theorem 4.8: Existential path existence (`hasResolvedPath = true`) can hide
    a coexisting `unresolved` branch whose full `BranchFiber` status is `.openPartial`. -/
theorem existential_projection_hides_coexisting_unknown :
    let mixed : BranchFiber Unit String := ⟨.resolved (), [.unresolved "unsearched_gap"]⟩
    hasResolvedPath mixed = true ∧
    classifyClosureWithDomain mixed (.exhaustiveAccounted "D") = .openPartial := by
  refine ⟨rfl, rfl⟩

/-- Finite same-domain 3-state relational matrix (explicitly existential status tag
    for demonstrating order sensitivity on a shared initial state `0`). -/
abbrev FiniteRelMatrix (n : Nat) := Fin n → Fin n → EvidenceStatus

private def joinExist : EvidenceStatus → EvidenceStatus → EvidenceStatus
  | .resolved, _ => .resolved
  | _, .resolved => .resolved
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .obstructed, .obstructed => .obstructed

private def seqExist : EvidenceStatus → EvidenceStatus → EvidenceStatus
  | .resolved, .resolved => .resolved
  | .obstructed, _ => .obstructed
  | _, .obstructed => .obstructed
  | .unknown, _ => .unknown
  | _, .unknown => .unknown

private def foldJoinExist : List EvidenceStatus → EvidenceStatus
  | [] => .unknown
  | x :: xs => joinExist x (foldJoinExist xs)

def compFiniteRelMatrix {n : Nat} (Q P : FiniteRelMatrix n) : FiniteRelMatrix n :=
  fun a c => foldJoinExist ((List.finRange n).map (fun b => seqExist (P a b) (Q b c)))

private def matA : FiniteRelMatrix 3
  | ⟨0, _⟩, ⟨1, _⟩ => .resolved
  | _, _ => .obstructed

private def matB : FiniteRelMatrix 3
  | ⟨0, _⟩, ⟨2, _⟩ => .resolved
  | ⟨1, _⟩, ⟨2, _⟩ => .resolved
  | _, _ => .obstructed

/-- Theorem 4.9 (Existence fixture ONLY): Two finite same-domain relational
    matrices both defined at state `0` compose non-commutatively.
    NOTE: Existential projection over a 3-node matrix, NOT full profunctor variance
    or empirical discovery. -/
theorem finite_rel_matrix_shared_state_noncommutation :
    matA ⟨0, by omega⟩ ⟨1, by omega⟩ = .resolved ∧
    matB ⟨0, by omega⟩ ⟨2, by omega⟩ = .resolved ∧
    compFiniteRelMatrix matB matA ⟨0, by omega⟩ ⟨2, by omega⟩ = .resolved ∧
    compFiniteRelMatrix matA matB ⟨0, by omega⟩ ⟨2, by omega⟩ = .unknown ∧
    compFiniteRelMatrix matB matA ⟨0, by omega⟩ ⟨2, by omega⟩ ≠
      compFiniteRelMatrix matA matB ⟨0, by omega⟩ ⟨2, by omega⟩ := by
  refine ⟨rfl, rfl, by decide, by decide, ?_⟩
  intro h
  have h1 : compFiniteRelMatrix matB matA ⟨0, by omega⟩ ⟨2, by omega⟩ = .resolved := by decide
  have h2 : compFiniteRelMatrix matA matB ⟨0, by omega⟩ ⟨2, by omega⟩ = .unknown := by decide
  rw [h1, h2] at h
  cases h

-- ============================================================================
-- Section 5: Asymmetric, Non-Guaranteed Reciprocal Disclosure Countermodels
-- (Illustrative possibility witnesses ONLY — NOT an algorithmic discovery law)
-- ============================================================================

private def unfactoredMixed : Bool → BranchFiber (Fin 1) String
  | _ => unresolvedBranch "unfactored_ambiguity"

private def factoredFitBranch : MultiCauseFactor Bool (Fin 1) Bool → BranchFiber (Fin 1) String
  | ⟨false, _, _⟩ => pureBranch ⟨0, by omega⟩
  | ⟨true, _, _⟩ => obstructedBranch "peripheral_conflict"

/-- Theorem 5.1 (Possibility witness): Separating an orthogonal factor can expose
    a resolved/obstructed contrast hidden inside an unfactored `unresolved` fiber. -/
theorem direction1_org_discloses_hidden_fit :
    unfactoredMixed false = unfactoredMixed true ∧
    factoredFitBranch ⟨false, ⟨0, by omega⟩, false⟩ = pureBranch ⟨0, by omega⟩ ∧
    factoredFitBranch ⟨true, ⟨0, by omega⟩, false⟩ = obstructedBranch "peripheral_conflict" := by
  exact ⟨rfl, rfl, rfl⟩

private def ambigFactors : NonEmptyFiber (Fin 2) := ⟨⟨0, by omega⟩, [⟨1, by omega⟩]⟩

private def ctxBranchFit : Fin 2 → Bool → BranchFiber (Fin 1) String
  | ⟨0, _⟩, false => obstructedBranch "f0_blocked_c0"
  | ⟨1, _⟩, false => pureBranch ⟨0, by omega⟩
  | ⟨0, _⟩, true => pureBranch ⟨0, by omega⟩
  | ⟨1, _⟩, true => obstructedBranch "f1_blocked_c1"

/-- Theorem 5.2 (Possibility witness): Contextual fitting preserves provenance
    of the blocked factor while resolving the fitting factor in each context. -/
theorem direction2_fit_disambiguates_org_fiber :
    let outC0 := evalFactorFiber (fun f => ctxBranchFit f false) ambigFactors
    let outC1 := evalFactorFiber (fun f => ctxBranchFit f true) ambigFactors
    resolvedItems outC0 = [⟨0, by omega⟩] ∧
    obstructedItems outC0 = ["f0_blocked_c0"] ∧
    resolvedItems outC1 = [⟨0, by omega⟩] ∧
    obstructedItems outC1 = ["f1_blocked_c1"] := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 5.3: Organization and fitting are asymmetric (non-bijective); one
    surface maps to multiple factors, and distinct factors can agree in one context
    while diverging in another. -/
theorem reciprocal_disclosure_asymmetric_not_bijection :
    (¬ ∃ inv : Fin 2 → Unit, ∀ f₁ f₂ : Fin 2, inv f₁ = inv f₂ → f₁ = f₂) ∧
    (∃ (f₁ f₂ : Fin 2), f₁ ≠ f₂ ∧ f₁ ∈ ambigFactors.toList ∧ f₂ ∈ ambigFactors.toList) ∧
    (∃ (f₁ f₂ : Fin 2) (c₁ c₂ : Bool), f₁ ≠ f₂ ∧
      (fun (f : Fin 2) (c : Bool) => if c then pureBranch ⟨0, by omega⟩ else ctxBranchFit f false) f₁ c₁ =
      (fun (f : Fin 2) (c : Bool) => if c then pureBranch ⟨0, by omega⟩ else ctxBranchFit f false) f₂ c₁ ∧
      (fun (f : Fin 2) (c : Bool) => if c then pureBranch ⟨0, by omega⟩ else ctxBranchFit f false) f₁ c₂ ≠
      (fun (f : Fin 2) (c : Bool) => if c then pureBranch ⟨0, by omega⟩ else ctxBranchFit f false) f₂ c₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨inv, h⟩
    have h01 : (⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := h ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    cases h01
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
    intro h; cases h
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, true, false, ?_, rfl, ?_⟩
    · intro h; cases h
    · intro h; cases h

/-- Theorem 5.4 (Countermodel): Arbitrary organization does not guarantee fitness;
    a coarse clustering collapses `resolved` and `obstructed` into one class. -/
theorem arbitrary_organization_does_not_guarantee_fit :
    ∃ (orgBad : Bool → Unit) (truth : Bool → EvidenceStatus),
      truth false = .resolved ∧
      truth true = .obstructed ∧
      orgBad false = orgBad true := by
  exact ⟨fun _ => (), fun b => if b then .obstructed else .resolved, rfl, rfl, rfl⟩

end GRF.ProcessDiscovery
