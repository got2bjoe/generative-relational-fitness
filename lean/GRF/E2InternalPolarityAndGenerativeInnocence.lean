/-
  GRF/E2InternalPolarityAndGenerativeInnocence.lean

  Generative Relational Fitness — Phase E2:
  Nonexclusive, Context-Dependent Internal Polarity of Derivative Substance,
  Counterfactual Role Attribution, and Generative Innocence vs. Capture/Distortion.

  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`)
  Axiom Discipline: Pure constructive Core Lean 4 only
    (0 `Classical.choice`, 0 `sorry`, 0 `native_decide`, 0 custom axioms).
  Publication Boundary: 100% secular, domain-agnostic, suitable for public GRF.

  Direct Reuse (from `GRF.ProcessDiscoveryFoundations`, zero re-derivation):
    - `BranchFiber`, `BranchItem`, `NonEmptyFiber`, `ClosureStatus`, `DomainAccounting`
    - `pureBranch`, `unresolvedBranch`, `obstructedBranch`, `invalidBranch`
    - `resolvedItems`, `unresolvedItems`, `obstructedItems`, `invalidItems`
    - `classifyClosureWithDomain`
    - `BranchSystem`, `ForwardBranchPreserves`, `BranchBisimQuotient`
    - `branch_quotient_forbids_promoting_openPartial_to_closedUnique`

  Existing public results intentionally NOT re-derived here:
    - Dual-polarity non-isomorphism & trace projection loss (`CE79`, `CE80`)
    - Six derivative modes & plurality test (`CE97`–`CE100`)
    - Six-way possession vs. participation separation & fixed-participant six outcomes
      (`CE111`–`CE120`)
    - Compositional substance constitution without persistence/activity (`CE121`–`CE123`)
    - Three-role contextual ambivalence (`derivative_three_role_ambivalence`)

  Note: All definitions use abstract finite/general types and constructive logic only.
  These theorems establish structural separations, conditions, and countermodels; they
  do not prove a universal moral ontology or assert empirical discoveries in any
  specific physical, biological, or social domain.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.ProcessDiscoveryFoundations

namespace GRF.E2InternalPolarityAndGenerativeInnocence

open GRF.ProcessDiscovery

-- ============================================================================
-- Section 1: Nonexclusive, Context-Dependent Internal Orientation
-- ============================================================================

/-- An orientation field assigns to each derivative determination `d`, ambient
    context `c`, and affected scope `s` a non-collapsing `BranchFiber` evaluated
    relative to an explicit `DomainAccounting` status. -/
structure OrientationField (D Ctx Scope α ρ : Type) where
  eval : D → Ctx → Scope → BranchFiber α ρ
  dom : D → Ctx → Scope → DomainAccounting

def EnablesAt {D Ctx Scope α ρ : Type} (F : OrientationField D Ctx Scope α ρ)
    (d : D) (c : Ctx) (s : Scope) : Prop :=
  resolvedItems (F.eval d c s) ≠ []

def SustainsAt {D Ctx Scope α ρ : Type} (F : OrientationField D Ctx Scope α ρ)
    (d : D) (c : Ctx) (s : Scope) : Prop :=
  match classifyClosureWithDomain (F.eval d c s) (F.dom d c s) with
  | .closedUnique => True
  | .closedMultiBranch => True
  | _ => False

def ObstructsAt {D Ctx Scope α ρ : Type} (F : OrientationField D Ctx Scope α ρ)
    (d : D) (c : Ctx) (s : Scope) : Prop :=
  classifyClosureWithDomain (F.eval d c s) (F.dom d c s) = .allObstructed

def LeavesOpenAt {D Ctx Scope α ρ : Type} (F : OrientationField D Ctx Scope α ρ)
    (d : D) (c : Ctx) (s : Scope) : Prop :=
  unresolvedItems (F.eval d c s) ≠ []

def InertAt {D Ctx Scope α ρ : Type} (F : OrientationField D Ctx Scope α ρ)
    (d : D) (c : Ctx) (s : Scope) : Prop :=
  ¬ ObstructsAt F d c s ∧
  ¬ EnablesAt F d c s ∧
  ¬ LeavesOpenAt F d c s

/-- Cross-scope nonexclusive coexistence inside a single `(d, c)` encounter:
    one derivative simultaneously enables scope `s₁` and obstructs scope `s₂`. -/
def HasMixedOrientation {D Ctx Scope α ρ : Type} (F : OrientationField D Ctx Scope α ρ)
    (d : D) (c : Ctx) : Prop :=
  (∃ s₁, EnablesAt F d c s₁) ∧ (∃ s₂, ObstructsAt F d c s₂)

/-- Intra-scope tension: within a single `(d, c, s)`, resolved and obstructed
    branches coexist inside the same non-collapsing fiber. -/
def HasIntraScopeTension {D Ctx Scope α ρ : Type} (F : OrientationField D Ctx Scope α ρ)
    (d : D) (c : Ctx) (s : Scope) : Prop :=
  resolvedItems (F.eval d c s) ≠ [] ∧ obstructedItems (F.eval d c s) ≠ []

/-- Concrete 3-scope witness field where one fixed derivative `d : Unit` inside
    one context `c : Unit` simultaneously enables scope `0`, obstructs scope `1`,
    and leaves scope `2` unresolved. -/
def mixedThreeScopeField : OrientationField Unit Unit (Fin 3) Nat String where
  eval _ _ s :=
    match s.val with
    | 0 => pureBranch 1
    | 1 => obstructedBranch "blocked_scope_1"
    | _ => unresolvedBranch "open_scope_2"
  dom _ _ _ := .exhaustiveAccounted "E2_dom3"

/-- Theorem E2.1: At a single `(d, c, s)` evaluation point, `EnablesAt` and
    `ObstructsAt` are mutually exclusive (because `allObstructed` requires an
    empty resolved list). Across scopes inside ONE `(d, c)` encounter, however,
    enabling, obstructing, and open-unresolved genuinely coexist simultaneously. -/
theorem e2_t1_single_point_exclusivity_vs_cross_scope_coexistence :
    (∀ {D Ctx Scope α ρ : Type} (F : OrientationField D Ctx Scope α ρ) d c s,
      ¬ (EnablesAt F d c s ∧ ObstructsAt F d c s)) ∧
    (EnablesAt mixedThreeScopeField () () ⟨0, by decide⟩ ∧
     ObstructsAt mixedThreeScopeField () () ⟨1, by decide⟩ ∧
     LeavesOpenAt mixedThreeScopeField () () ⟨2, by decide⟩ ∧
     HasMixedOrientation mixedThreeScopeField () ()) := by
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · intro D Ctx Scope α ρ F d c s ⟨hen, hobs⟩
    unfold ObstructsAt classifyClosureWithDomain classifyClosure at hobs
    cases hinv : invalidItems (F.eval d c s) with
    | cons _ _ =>
      rw [hinv] at hobs
      cases hobs
    | nil =>
      cases hunr : unresolvedItems (F.eval d c s) with
      | cons _ _ =>
        cases hres : resolvedItems (F.eval d c s) with
        | nil =>
          exact hen hres
        | cons _ _ =>
          rw [hinv, hunr, hres] at hobs
          cases hdom : domainAccountedOk (F.dom d c s) <;> simp [hdom] at hobs
      | nil =>
        cases hres : resolvedItems (F.eval d c s) with
        | nil =>
          exact hen hres
        | cons r rs =>
          cases rs with
          | nil =>
            rw [hinv, hunr, hres] at hobs
            cases hdom : domainAccountedOk (F.dom d c s) <;> simp [hdom] at hobs
          | cons _ _ =>
            rw [hinv, hunr, hres] at hobs
            cases hdom : domainAccountedOk (F.dom d c s) <;> simp [hdom] at hobs
  · intro h; cases h
  · intro h; cases h
  · refine ⟨⟨⟨0, by decide⟩, fun h => by cases h⟩, ⟨⟨1, by decide⟩, ?_⟩⟩
    rfl

/-- Representation faithfulness for an intrinsic binary tag `cls : D → Bool`:
    `true` must track enabling and `false` must track obstructing across all scopes. -/
def FaithfulIntrinsicBinary {D Ctx Scope α ρ : Type}
    (F : OrientationField D Ctx Scope α ρ) (cls : D → Bool) : Prop :=
  ∀ d c s,
    (cls d = true → ¬ ObstructsAt F d c s) ∧
    (cls d = false → ¬ EnablesAt F d c s)

/-- Representation faithfulness for a context-indexed binary tag
    `clsCtx : D → Ctx → Bool`. -/
def FaithfulContextBinary {D Ctx Scope α ρ : Type}
    (F : OrientationField D Ctx Scope α ρ) (clsCtx : D → Ctx → Bool) : Prop :=
  ∀ d c s,
    (clsCtx d c = true → ¬ ObstructsAt F d c s) ∧
    (clsCtx d c = false → ¬ EnablesAt F d c s)

/-- Theorem E2.2: Over arbitrary types, NO exclusive binary classifier — whether
    intrinsic (`D → Bool`) OR context-indexed (`D → Ctx → Bool`) — can faithfully
    represent any derivative carrying `HasMixedOrientation`. -/
theorem e2_t2_no_exclusive_binary_or_context_binary_classifier
    {D Ctx Scope α ρ : Type} (F : OrientationField D Ctx Scope α ρ)
    (d : D) (c : Ctx) (hmix : HasMixedOrientation F d c) :
    (¬ ∃ cls : D → Bool, FaithfulIntrinsicBinary F cls) ∧
    (¬ ∃ clsCtx : D → Ctx → Bool, FaithfulContextBinary F clsCtx) := by
  rcases hmix with ⟨⟨s₁, hen₁⟩, ⟨s₂, hob₂⟩⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨cls, hfaith⟩
    cases hval : cls d with
    | true => exact (hfaith d c s₂).1 hval hob₂
    | false => exact (hfaith d c s₁).2 hval hen₁
  · rintro ⟨clsCtx, hfaith⟩
    cases hval : clsCtx d c with
    | true => exact (hfaith d c s₂).1 hval hob₂
    | false => exact (hfaith d c s₁).2 hval hen₁

/-- Polarity-swapping involution predicate over a Boolean sign summary. -/
def IsSignFlippingMap {α : Type} (inv : α → α) (toSign : α → Bool) : Prop :=
  (∀ x, inv (inv x) = x) ∧ (∀ x, toSign (inv x) = !toSign x)

/-- Scope-level orientation tag for concrete finite cardinality tests. -/
inductive ScopeOrientTag where
  | enabling
  | obstructing
  | openUnresolved
  deriving DecidableEq, Repr

/-- Asymmetric 3-scope orientation assignment (`2` enabling scopes, `1` obstructing scope). -/
def asymThreeScopeTag : Fin 3 → ScopeOrientTag
  | ⟨0, _⟩ => .enabling
  | ⟨1, _⟩ => .enabling
  | ⟨2, _⟩ => .obstructing

/-- Theorem E2.3:
    1. Any involution on contexts that swaps enabling and obstructing sets preserves
       `HasMixedOrientation` (it cannot collapse mixed coexistence into a pure pole).
    2. On an asymmetric finite orientation space (`2` enabling scopes, `1` obstructing),
       NO bijection swaps enabling and obstructing scopes cleanly. -/
theorem e2_t3_no_universal_involution_or_sign_bijection :
    (∀ {D Ctx Scope α ρ : Type} (F : OrientationField D Ctx Scope α ρ)
      (swapCtx : Ctx → Ctx) (swapScope : Scope → Scope) (d : D) (c : Ctx),
      (∀ s, EnablesAt F d c s ↔ ObstructsAt F d (swapCtx c) (swapScope s)) →
      (∀ s, ObstructsAt F d c s ↔ EnablesAt F d (swapCtx c) (swapScope s)) →
      HasMixedOrientation F d c →
      HasMixedOrientation F d (swapCtx c)) ∧
    (¬ ∃ f : Fin 3 → Fin 3,
      (∀ x y, f x = f y → x = y) ∧
      (∀ s, asymThreeScopeTag s = .enabling ↔ asymThreeScopeTag (f s) = .obstructing)) := by
  refine ⟨?_, ?_⟩
  · intro D Ctx Scope α ρ F swapCtx swapScope d c hEO hOE ⟨⟨s₁, hen⟩, ⟨s₂, hob⟩⟩
    exact ⟨⟨swapScope s₂, (hOE s₂).mp hob⟩, ⟨swapScope s₁, (hEO s₁).mp hen⟩⟩
  · rintro ⟨f, hinj, hswap⟩
    have h0 : asymThreeScopeTag (f ⟨0, by decide⟩) = .obstructing :=
      (hswap ⟨0, by decide⟩).mp rfl
    have h1 : asymThreeScopeTag (f ⟨1, by decide⟩) = .obstructing :=
      (hswap ⟨1, by decide⟩).mp rfl
    have hf0 : f ⟨0, by decide⟩ = ⟨2, by decide⟩ := by
      rcases h : f ⟨0, by decide⟩ with ⟨v, hv⟩
      rw [h] at h0
      match v with
      | 0 => cases h0
      | 1 => cases h0
      | 2 => rfl
      | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    have hf1 : f ⟨1, by decide⟩ = ⟨2, by decide⟩ := by
      rcases h : f ⟨1, by decide⟩ with ⟨v, hv⟩
      rw [h] at h1
      match v with
      | 0 => cases h1
      | 1 => cases h1
      | 2 => rfl
      | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    have heq : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := hinj _ _ (hf0.trans hf1.symm)
    exact absurd heq (by decide)

/-- Context labels for one fixed derivative `d : Unit` without intrinsic polarity. -/
inductive FourCtx where
  | ctxEnable
  | ctxObstruct
  | ctxMixed
  | ctxOpen
  deriving DecidableEq, Repr

/-- One fixed derivative `d : Unit` shifts across enabling, obstructing, mixed,
    and open-unresolved orientations purely by ambient context. -/
def contextShiftField : OrientationField Unit FourCtx (Fin 2) Nat String where
  eval _ c s :=
    match c, s.val with
    | .ctxEnable, _ => pureBranch 1
    | .ctxObstruct, _ => obstructedBranch "ctx_blocked"
    | .ctxMixed, 0 => pureBranch 1
    | .ctxMixed, _ => obstructedBranch "ctx_partial_block"
    | .ctxOpen, _ => unresolvedBranch "ctx_open"
  dom _ _ _ := .exhaustiveAccounted "E2_shift"

/-- Horizon-indexed orientation summary (`h = 1` vs `h = 2`) for testing
    underdetermination of a universal 1-step polarity invariant. -/
def horizonSysA : Nat → BranchFiber Nat String
  | 0 => pureBranch 1
  | 1 => pureBranch 2
  | _ => pureBranch 3

def horizonSysB : Nat → BranchFiber Nat String
  | 0 => pureBranch 1
  | 1 => pureBranch 2
  | _ => obstructedBranch "horizon_2_collapse"

/-- Theorem E2.4 (Context Shift & 1-Step Underdetermination):
    1. A single unlabelled derivative `()` exhibits pure enabling in `ctxEnable`,
       pure obstructing in `ctxObstruct`, mixed coexistence in `ctxMixed`, and
       unresolved openness in `ctxOpen`.
    2. Two systems identical through horizon `h ≤ 1` diverge strictly at `h = 2`,
       confirming that 1-step orientation counts underdetermine future polarity. -/
theorem e2_t4_context_shift_and_underdetermination :
    (EnablesAt contextShiftField () .ctxEnable ⟨0, by decide⟩ ∧
     ¬ ObstructsAt contextShiftField () .ctxEnable ⟨0, by decide⟩) ∧
    (ObstructsAt contextShiftField () .ctxObstruct ⟨0, by decide⟩ ∧
     ¬ EnablesAt contextShiftField () .ctxObstruct ⟨0, by decide⟩) ∧
    HasMixedOrientation contextShiftField () .ctxMixed ∧
    LeavesOpenAt contextShiftField () .ctxOpen ⟨0, by decide⟩ ∧
    (horizonSysA 0 = horizonSysB 0 ∧
     horizonSysA 1 = horizonSysB 1 ∧
     horizonSysA 2 ≠ horizonSysB 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨rfl, ?_⟩, ⟨⟨⟨0, by decide⟩, ?_⟩, ⟨⟨1, by decide⟩, rfl⟩⟩, ?_,
    ⟨rfl, rfl, ?_⟩⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; exact h rfl
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

-- ============================================================================
-- Section 2: Foundational Reciprocity vs. Derivative Orientation
-- ============================================================================

/-- Foundational reciprocity across complementary poles: serial, symmetric,
    and irreflexive (generalizing `CE79`'s two-pole relation). -/
def IsFoundationalReciprocity {P : Type} (R : P → P → Prop) : Prop :=
  (∀ p, ∃ q, R p q) ∧
  (∀ p q, R p q → R q p) ∧
  (∀ p, ¬ R p p)

/-- Theorem E2.5 (General Non-Reducibility of Dual Polarities):
    Over arbitrary types `P, Q`, NO relation-preserving bijection exists between
    a foundational reciprocity `(P, R)` and any derivative orientation `(Q, D)`
    that contains EITHER (a) an isolated/inert element with no outgoing relation,
    OR (b) an asymmetric directed relation (`D x y ∧ ¬ D y x`). -/
theorem e2_t5_foundational_reciprocity_non_reducible_to_derivative_orientation
    {P Q : Type} (R : P → P → Prop) (D : Q → Q → Prop)
    (hRec : IsFoundationalReciprocity R) :
    ((∃ q₀ : Q, ∀ q : Q, ¬ D q₀ q) →
      ¬ ∃ (f : P → Q) (g : Q → P),
        (∀ p, g (f p) = p) ∧ (∀ q, f (g q) = q) ∧
        (∀ p₁ p₂, R p₁ p₂ ↔ D (f p₁) (f p₂))) ∧
    ((∃ x y : Q, D x y ∧ ¬ D y x) →
      ¬ ∃ (f : P → Q) (g : Q → P),
        (∀ p, g (f p) = p) ∧ (∀ q, f (g q) = q) ∧
        (∀ p₁ p₂, R p₁ p₂ ↔ D (f p₁) (f p₂))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q₀, hdead⟩ ⟨f, g, _, hfg, hiff⟩
    obtain ⟨p, hp⟩ := hRec.1 (g q₀)
    have hD : D (f (g q₀)) (f p) := (hiff (g q₀) p).mp hp
    rw [hfg q₀] at hD
    exact hdead (f p) hD
  · rintro ⟨x, y, hxy, hnyx⟩ ⟨f, g, _, hfg, hiff⟩
    have hRxy : R (g x) (g y) := (hiff (g x) (g y)).mpr (by rw [hfg x, hfg y]; exact hxy)
    have hRyx : R (g y) (g x) := hRec.2.1 (g x) (g y) hRxy
    have hDyx : D (f (g y)) (f (g x)) := (hiff (g y) (g x)).mp hRyx
    rw [hfg y, hfg x] at hDyx
    exact hnyx hDyx

-- ============================================================================
-- Section 3: Counterfactual Role Attribution, Reconditioning, & Horizon Inversion
-- ============================================================================

/-- Horizon-indexed, reconditionable evaluation system. -/
structure RecondSystem (D Ctx Scope Recond α ρ : Type) where
  stepH : Nat → D → Ctx → Scope → BranchFiber α ρ
  dom : Nat → D → Ctx → Scope → DomainAccounting
  recond : Ctx → Recond → Ctx

def EnablesAtH {D Ctx Scope Recond α ρ : Type}
    (S : RecondSystem D Ctx Scope Recond α ρ) (h : Nat) (d : D) (c : Ctx) (s : Scope) : Prop :=
  resolvedItems (S.stepH h d c s) ≠ []

def ObstructsAtH {D Ctx Scope Recond α ρ : Type}
    (S : RecondSystem D Ctx Scope Recond α ρ) (h : Nat) (d : D) (c : Ctx) (s : Scope) : Prop :=
  classifyClosureWithDomain (S.stepH h d c s) (S.dom h d c s) = .allObstructed

/-- Counterfactual necessity of `d` relative to an explicit alternative set `Alt`:
    `d` enables `s` at horizon `h` in context `c`, while NO alternative `d' ∈ Alt` does. -/
def IsNecessaryRelToAlt {D Ctx Scope Recond α ρ : Type}
    (S : RecondSystem D Ctx Scope Recond α ρ)
    (Alt : D → Prop) (h : Nat) (d : D) (c : Ctx) (s : Scope) : Prop :=
  EnablesAtH S h d c s ∧ ∀ d', Alt d' → ¬ EnablesAtH S h d' c s

/-- Reconditionability: there exists a context transformation `r` aligning `d` so that
    it enables every scope `s` at horizon `h` without mutating `d`. -/
def IsReconditionableToFitting {D Ctx Scope Recond α ρ : Type}
    (S : RecondSystem D Ctx Scope Recond α ρ) (h : Nat) (d : D) (c : Ctx) : Prop :=
  ∃ r : Recond, ∀ s : Scope, EnablesAtH S h d (S.recond c r) s

/-- Horizon inversion: derivative `d_high` enables `s` at short horizon `h₁` where
    `d_mod` does not (or yields higher local gain), yet at longer horizon `h₂`
    `d_high` collapses to `.allObstructed` while `d_mod` sustains enabling. -/
def HasHorizonInversion {D Ctx Scope Recond α ρ : Type}
    (S : RecondSystem D Ctx Scope Recond α ρ)
    (d_high d_mod : D) (c : Ctx) (s : Scope) (h₁ h₂ : Nat) : Prop :=
  h₁ < h₂ ∧
  EnablesAtH S h₁ d_high c s ∧
  ObstructsAtH S h₂ d_high c s ∧
  EnablesAtH S h₂ d_mod c s

/-- Finite witness for counterfactual necessity reversal under expanded alternatives. -/
def altRecondWitness : RecondSystem (Fin 3) Bool (Fin 2) Bool Nat String where
  stepH h d c s :=
    match h, d.val, c, s.val with
    | 0, 0, false, _ => obstructedBranch "misfit_ctx"
    | 0, 0, true, _ => pureBranch 10
    | 0, 1, _, _ => obstructedBranch "weak_alt"
    | 0, 2, _, _ => pureBranch 20
    | 1, 0, _, _ => pureBranch 10   -- high-extraction short-term gain
    | 1, 1, _, _ => pureBranch 5    -- moderate sustainable rate
    | 2, 0, _, _ => obstructedBranch "exhausted_substrate"
    | 2, 1, _, _ => pureBranch 5    -- still viable at horizon 2
    | _, _, _, _ => unresolvedBranch "unmodeled"
  dom _ _ _ _ := .exhaustiveAccounted "E2_recond"
  recond c r := if r then true else c

/-- Theorem E2.6 (Antitonicity of Counterfactual Necessity in Alternatives):
    1. General law: expanding the alternative set (`Alt₁ ⊆ Alt₂`) can only weaken
       necessity (`IsNecessaryRelToAlt Alt₂ → IsNecessaryRelToAlt Alt₁`).
    2. Concrete witness: `d = 0` in aligned context `true` is necessary relative to
       `{1}` yet NOT necessary once `{1, 2}` is available — without changing `d`. -/
theorem e2_t6_necessity_antitone_in_alternatives_and_non_absolute :
    (∀ {D Ctx Scope Recond α ρ : Type} (S : RecondSystem D Ctx Scope Recond α ρ)
      (Alt₁ Alt₂ : D → Prop) (h : Nat) (d : D) (c : Ctx) (s : Scope),
      (∀ x, Alt₁ x → Alt₂ x) →
      IsNecessaryRelToAlt S Alt₂ h d c s →
      IsNecessaryRelToAlt S Alt₁ h d c s) ∧
    (IsNecessaryRelToAlt altRecondWitness (fun x => x.val = 1) 0 ⟨0, by decide⟩ true ⟨0, by decide⟩ ∧
     ¬ IsNecessaryRelToAlt altRecondWitness (fun x => x.val = 1 ∨ x.val = 2) 0 ⟨0, by decide⟩ true ⟨0, by decide⟩) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro D Ctx Scope Recond α ρ S Alt₁ Alt₂ h d c s hSub ⟨hen, hnone⟩
    exact ⟨hen, fun d' h1 => hnone d' (hSub d' h1)⟩
  · intro h; cases h
  · intro d' hd' hen
    rcases d' with ⟨v, hv⟩
    change v = 1 at hd'
    subst hd'
    exact hen rfl
  · rintro ⟨_, hnone⟩
    exact hnone ⟨2, by decide⟩ (Or.inr rfl) (fun h => by cases h)

/-- Theorem E2.7: Reconditioning recovers fitting across all scopes without mutating `d`. -/
theorem e2_t7_reconditioning_recovers_fitting_without_mutating_derivative :
    ObstructsAtH altRecondWitness 0 ⟨0, by decide⟩ false ⟨0, by decide⟩ ∧
    IsReconditionableToFitting altRecondWitness 0 ⟨0, by decide⟩ false := by
  refine ⟨rfl, true, ?_⟩
  intro s
  rcases s with ⟨vs, hvs⟩
  match vs with
  | 0 => intro h; cases h
  | 1 => intro h; cases h
  | n + 2 => exact absurd hvs (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

/-- Theorem E2.8: Horizon inversion — one high-extraction derivative enables at
    `h = 1` yet exhausts its enabling substrate at `h = 2` (`.allObstructed`), while
    the moderate derivative continues enabling at `h = 2`. -/
theorem e2_t8_horizon_inversion_local_amplification_erodes_reproduction :
    HasHorizonInversion altRecondWitness ⟨0, by decide⟩ ⟨1, by decide⟩ false ⟨0, by decide⟩ 1 2 := by
  refine ⟨by decide, ?_, rfl, ?_⟩
  · intro h; cases h
  · intro h; cases h

-- ============================================================================
-- Section 4: Generative Innocence, Participation, Capture, & Distortion
-- ============================================================================

/-- Coupled participation system modeling how a derivative determination operates
    under different couplings (`C`) with its constitutive poles (relational fitting
    and processual openness). Reconditioning links couplings without mutating `D`. -/
structure CoupledSystem (D C : Type) where
  hasAccess : D → C → Prop
  allowsIndependentAccess : C → Prop
  respectsFittingBoundary : C → Prop
  respectsProcessOpenness : C → Prop
  preservesBranches : C → Prop
  sustainsReproduction : C → Prop
  canRecondition : C → C → Prop

/-- Generative participation: satisfies ALL five alignment invariants. -/
def IsGenerativeParticipation {D C : Type} (S : CoupledSystem D C) (c : C) : Prop :=
  S.allowsIndependentAccess c ∧
  S.respectsFittingBoundary c ∧
  S.respectsProcessOpenness c ∧
  S.preservesBranches c ∧
  S.sustainsReproduction c

/-- Possessive capture: blocks independent access / monopolizes the relational channel. -/
def IsPossessiveCapture {D C : Type} (S : CoupledSystem D C) (c : C) : Prop :=
  ¬ S.allowsIndependentAccess c

/-- Contextual distortion: isolates from relational fitting, isolates from processual
    openness, collapses open branches, or erodes the conditions of its own reproduction. -/
def IsContextualDistortion {D C : Type} (S : CoupledSystem D C) (c : C) : Prop :=
  ¬ S.respectsFittingBoundary c ∨
  ¬ S.respectsProcessOpenness c ∨
  ¬ S.preservesBranches c ∨
  ¬ S.sustainsReproduction c

/-- Generative innocence: a derivative is NOT intrinsically locked into capture or
    distortion — it admits an aligned generative coupling reachable via reconditioning
    from any accessible coupling. -/
def IsGenerativelyInnocent {D C : Type} (S : CoupledSystem D C) (d : D) : Prop :=
  (∃ c_gen, S.hasAccess d c_gen ∧ IsGenerativeParticipation S c_gen) ∧
  (∀ c, S.hasAccess d c → ∃ c_gen, S.hasAccess d c_gen ∧
    IsGenerativeParticipation S c_gen ∧ S.canRecondition c c_gen)

/-- Theorem E2.9 (General Disjointness): Over arbitrary systems, generative
    participation is strictly disjoint from both possessive capture and contextual
    distortion. -/
theorem e2_t9_generative_participation_disjoint_from_possession_and_distortion
    {D C : Type} (S : CoupledSystem D C) (c : C) :
    (IsGenerativeParticipation S c → ¬ IsPossessiveCapture S c) ∧
    (IsGenerativeParticipation S c → ¬ IsContextualDistortion S c) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hAcc, _⟩ hCap; exact hCap hAcc
  · rintro ⟨_, hFit, hProc, hBr, hRep⟩ hDist
    rcases hDist with h | h | h | h
    · exact h hFit
    · exact h hProc
    · exact h hBr
    · exact h hRep

/-- Five coupling profiles testing mutual independence of the participation conditions:
    `aligned` (all 5), `captureOnly` (fails access only), `fitIso` (fails fitting only),
    `procIso` (fails openness only), `branchCollapse` (fails branch preservation only),
    `selfEroding` (fails reproduction only). -/
inductive CoupProfile where
  | aligned
  | captureOnly
  | fitIso
  | procIso
  | branchCollapse
  | selfEroding
  deriving DecidableEq, Repr

def independenceSys : CoupledSystem Unit CoupProfile where
  hasAccess _ _ := True
  allowsIndependentAccess c := c ≠ .captureOnly
  respectsFittingBoundary c := c ≠ .fitIso
  respectsProcessOpenness c := c ≠ .procIso
  preservesBranches c := c ≠ .branchCollapse
  sustainsReproduction c := c ≠ .selfEroding
  canRecondition _ tgt := tgt = .aligned

/-- Theorem E2.10 (Mutual Independence of Participation Conditions):
    Every single condition fails cleanly while the other four hold simultaneously,
    proving none of the five conditions is redundant. -/
theorem e2_t10_five_participation_conditions_mutually_independent :
    IsGenerativeParticipation independenceSys .aligned ∧
    (IsPossessiveCapture independenceSys .captureOnly ∧
     ¬ IsContextualDistortion independenceSys .captureOnly) ∧
    (¬ independenceSys.respectsFittingBoundary .fitIso ∧
     independenceSys.allowsIndependentAccess .fitIso ∧
     independenceSys.respectsProcessOpenness .fitIso ∧
     independenceSys.preservesBranches .fitIso ∧
     independenceSys.sustainsReproduction .fitIso) ∧
    (¬ independenceSys.respectsProcessOpenness .procIso ∧
     independenceSys.allowsIndependentAccess .procIso ∧
     independenceSys.respectsFittingBoundary .procIso ∧
     independenceSys.preservesBranches .procIso ∧
     independenceSys.sustainsReproduction .procIso) ∧
    (¬ independenceSys.preservesBranches .branchCollapse ∧
     independenceSys.allowsIndependentAccess .branchCollapse ∧
     independenceSys.respectsFittingBoundary .branchCollapse ∧
     independenceSys.respectsProcessOpenness .branchCollapse ∧
     independenceSys.sustainsReproduction .branchCollapse) ∧
    (¬ independenceSys.sustainsReproduction .selfEroding ∧
     independenceSys.allowsIndependentAccess .selfEroding ∧
     independenceSys.respectsFittingBoundary .selfEroding ∧
     independenceSys.respectsProcessOpenness .selfEroding ∧
     independenceSys.preservesBranches .selfEroding) := by
  refine ⟨⟨CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion⟩,
    ⟨fun h => h rfl, ?_⟩,
    ⟨fun h => h rfl, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion⟩,
    ⟨fun h => h rfl, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion⟩,
    ⟨fun h => h rfl, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion⟩,
    ⟨fun h => h rfl, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion⟩⟩
  rintro (h | h | h | h) <;> exact h CoupProfile.noConfusion

/-- Theorem E2.11 (Single Innocent Derivative Admitting All Three Couplings):
    One fixed derivative `() : Unit` satisfies `IsGenerativelyInnocent` while
    simultaneously admitting aligned generative participation, possessive capture,
    and contextual distortion — with constructive reconditioning back to alignment. -/
theorem e2_t11_single_innocent_derivative_admits_all_three_couplings :
    IsGenerativelyInnocent independenceSys () ∧
    IsGenerativeParticipation independenceSys .aligned ∧
    IsPossessiveCapture independenceSys .captureOnly ∧
    IsContextualDistortion independenceSys .fitIso ∧
    IsContextualDistortion independenceSys .procIso ∧
    independenceSys.canRecondition .captureOnly .aligned ∧
    independenceSys.canRecondition .fitIso .aligned := by
  have hAl : IsGenerativeParticipation independenceSys .aligned :=
    ⟨CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion, CoupProfile.noConfusion⟩
  refine ⟨⟨⟨.aligned, trivial, hAl⟩,
      fun _ _ => ⟨.aligned, trivial, hAl, rfl⟩⟩,
    hAl,
    fun h => h rfl,
    Or.inl (fun h => h rfl),
    Or.inr (Or.inl (fun h => h rfl)),
    rfl, rfl⟩

/-- Concrete ternary relations contrasting aligned coupling vs. two pole isolations:
    - `gAligned`: selective `0 ↔ 1` toggle (discriminating AND non-stagnant);
    - `gFlood` (fitting-boundary isolation): total permissive relation (loses discrimination);
    - `gStasis` (process-openness isolation): self-loop only on `0` (loses non-stagnant change). -/
def gAligned (c e c' : Bool) : Prop := (c = false ∧ e = false ∧ c' = true) ∨ (c = true ∧ e = true ∧ c' = false)
def gFlood (_ _ _ : Bool) : Prop := True
def gStasis (c e c' : Bool) : Prop := c = false ∧ e = false ∧ c' = false

def IsSelective (G : Bool → Bool → Bool → Prop) : Prop :=
  ∃ c₁ c₂ e, (∃ c', G c₁ e c') ∧ ¬ (∃ c', G c₂ e c')

def HasNonStagnantChange (G : Bool → Bool → Bool → Prop) : Prop :=
  ∃ c e c', G c e c' ∧ c ≠ c'

/-- Theorem E2.12 (Dual Pole-Isolation Distortion Mechanism):
    - `gAligned` preserves BOTH selective discrimination AND non-stagnant change;
    - `gFlood` (isolation from fitting boundary) preserves change yet destroys selectivity;
    - `gStasis` (isolation from process openness) preserves selectivity yet destroys change. -/
theorem e2_t12_pole_isolation_yields_flood_or_stasis_distortion :
    (IsSelective gAligned ∧ HasNonStagnantChange gAligned) ∧
    (¬ IsSelective gFlood ∧ HasNonStagnantChange gFlood) ∧
    (IsSelective gStasis ∧ ¬ HasNonStagnantChange gStasis) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨false, true, false, ⟨true, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    rintro ⟨_, ⟨h, _⟩ | ⟨_, h, _⟩⟩ <;> exact Bool.noConfusion h
  · exact ⟨false, false, true, Or.inl ⟨rfl, rfl, rfl⟩, Bool.noConfusion⟩
  · rintro ⟨_, _, _, _, hno⟩
    exact hno ⟨false, trivial⟩
  · exact ⟨false, false, true, trivial, Bool.noConfusion⟩
  · refine ⟨false, true, false, ⟨false, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨_, h, _⟩
    exact Bool.noConfusion h
  · rintro ⟨c, e, c', ⟨hc, _, hc'⟩, hne⟩
    exact hne (hc.trans hc'.symm)

/-- Minimal open-partial branch system witnessing reuse of `GRF.ProcessDiscovery`. -/
def openSrcSys : BranchSystem Bool Unit String where
  step b _ :=
    if b then ⟨.resolved false, [.unresolved "preserved_open_sibling"]⟩
    else pureBranch true

def openTgtSys : BranchSystem Unit Unit String where
  step _ _ := pureBranch ()

/-- Theorem E2.13 (Direct Reuse of `GRF.ProcessDiscovery.BranchBisimQuotient`):
    1. Any faithful `BranchBisimQuotient` strictly forbids promoting an open-partial
       participatory step into a falsely `closedUnique` step (directly calling
       `branch_quotient_forbids_promoting_openPartial_to_closedUnique`).
    2. A weak forward-only quotient (`openSrcSys → openTgtSys`) satisfies
       `ForwardBranchPreserves` yet silently erases the `unresolved` sibling and
       falsely reports `closedUnique`. -/
theorem e2_t13_branch_quotient_preserves_open_innocence_vs_lossy_erasure :
    (∀ {S Q Op ρ : Type} (q : S → Q) (sys : BranchSystem S Op ρ) (tgt : BranchSystem Q Op ρ),
      BranchBisimQuotient q sys tgt →
      ∀ s op u, u ∈ resolvedItems (sys.step s op) →
      ∀ p, p ∈ unresolvedItems (sys.step s op) →
      ∀ dom, classifyClosureWithDomain (tgt.step (q s) op) dom ≠ .closedUnique) ∧
    (ForwardBranchPreserves (fun _ : Bool => ()) openSrcSys openTgtSys ∧
     unresolvedItems (openSrcSys.step true ()) = ["preserved_open_sibling"] ∧
     unresolvedItems (openTgtSys.step () ()) = [] ∧
     classifyClosureWithDomain (openTgtSys.step () ()) (.exhaustiveAccounted "E2_q") = .closedUnique) := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · intro S Q Op ρ q sys tgt hQ s op u hu p hp dom
    exact branch_quotient_forbids_promoting_openPartial_to_closedUnique q sys tgt hQ s op u hu p hp dom
  · intro s op u _
    exact List.Mem.head _

-- ============================================================================
-- Section 5: Boundary With Deferred Phase D2 & Irreversible Lock-In
-- ============================================================================

/-- Descriptive repair trace (identical across both accountability records). -/
structure RepairTrace where
  distortionOccurred : Bool
  reconditionedToAligned : Bool
  deriving DecidableEq, Repr

/-- Supplied normative accountability record (explicitly external to E2's
    descriptive geometry — belongs to deferred Phase D2). -/
structure AccountabilityRecord where
  trace : RepairTrace
  priorHarmIncurred : Bool
  restitutionCompleted : Bool
  deriving DecidableEq, Repr

/-- Theorem E2.14 (Descriptive Repair ≠ Accountability / D2 Boundary):
    Two cases can share the EXACT same descriptive distortion-and-repair trace while
    carrying distinct supplied accountability statuses, proving E2's descriptive
    reconditioning never erases prior harm or settles normative responsibility. -/
theorem e2_t14_descriptive_repair_independent_of_accountability_and_prior_harm :
    let sharedTrace : RepairTrace := ⟨true, true⟩
    let recUnrepaired : AccountabilityRecord := ⟨sharedTrace, true, false⟩
    let recRestored : AccountabilityRecord := ⟨sharedTrace, true, true⟩
    recUnrepaired.trace = recRestored.trace ∧
    recUnrepaired.priorHarmIncurred = true ∧
    recUnrepaired.restitutionCompleted ≠ recRestored.restitutionCompleted ∧
    recUnrepaired ≠ recRestored := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  intro h; cases h

/-- Absorbing possessive lock-in system: `aligned` exists in `C`, yet from `lockedCap`
    no reconditioning path reaches `aligned`. -/
inductive LockState where
  | lockedCap
  | alignedOpen
  deriving DecidableEq, Repr

def lockedSys : CoupledSystem Unit LockState where
  hasAccess _ _ := True
  allowsIndependentAccess c := c = .alignedOpen
  respectsFittingBoundary _ := True
  respectsProcessOpenness _ := True
  preservesBranches _ := True
  sustainsReproduction _ := True
  canRecondition src tgt := src = tgt

/-- Theorem E2.15 (Constitutional Potential vs. Strict Reachable Innocence):
    A derivative may possess an aligned generative coupling in its coupling space
    (`∃ c_gen, IsGenerativeParticipation c_gen`) yet fail strict reachability-based
    `IsGenerativelyInnocent` when trapped in an absorbing possessive lock-in. -/
theorem e2_t15_irreversible_lockin_separates_constitutional_potential_from_reachability :
    (∃ c_gen, lockedSys.hasAccess () c_gen ∧ IsGenerativeParticipation lockedSys c_gen) ∧
    IsPossessiveCapture lockedSys .lockedCap ∧
    ¬ IsGenerativelyInnocent lockedSys () := by
  refine ⟨⟨.alignedOpen, trivial, rfl, trivial, trivial, trivial, trivial⟩,
    LockState.noConfusion, ?_⟩
  rintro ⟨_, hreach⟩
  obtain ⟨c_gen, _, hgen, hstep⟩ := hreach .lockedCap trivial
  have hEq : LockState.lockedCap = c_gen := hstep
  rw [← hEq] at hgen
  exact LockState.noConfusion hgen.1

end GRF.E2InternalPolarityAndGenerativeInnocence
