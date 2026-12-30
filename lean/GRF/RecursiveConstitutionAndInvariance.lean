/-
  GRF/RecursiveConstitutionAndInvariance.lean

  Unified Participatory Core (Pass 3) — Endogenous Interface Constitution,
  Stratified Higher-Order Recursion, Cross-Scale Bisimulation Discovery, and
  Neutral Ontological Regime Testing.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - GRF Foundational Research Charter (`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`)
    - Georg Cantor (1891), *Jber. Deutsch. Math.-Verein.* 1, 75–78 (diagonal limitation)
    - David Park (1981), *LNCS* 104, 167–183 & Robin Milner (1989), *Communication and Concurrency*
      (bisimulation and finite-depth stratified approximations)
    - John C. Baez & Blake S. Pollard (2017), *Rev. Math. Phys.* 29:1750028
      (open reaction networks and black-box composition)
    - Wim Hordijk, Mike Steel & Peter Dittrich (2018), *New J. Phys.* 20:015011
      (autocatalytic sets and bootstrap barriers)
    - GRF Phases W (`RelativeFundamentality`), Z (`InvariantOntologySynthesis`),
      C2 (`SubstanceConstitution`), `UnifiedParticipatoryCore`, and `UnifiedCoreTheory`

  Scientific Scope & Epistemic Neutrality:
    This module treats prior ontological propositions as testable working hypotheses rather
    than predetermined conclusions. It establishes:
      1. Endogenous interface constitution from `comp` alone, an exact necessary-and-sufficient
         characterization of when an extensional interface algebra exists, and a Cantor diagonal
         boundary ruling out flat single-level self-complete constraint closure.
      2. Stratified higher-order towers (`Event C`, `IterCarrier`/`IterCore`) where constituted
         events become participants in further composition, functorial lifting across every level,
         provenance-sensitive higher-order separation of identical-outcome events, and meta-level
         barrier escape via `StratifiedCore`.
      3. Compositional cross-scale bisimulation (`CoreBisim`, `StepBisim`) and finite-depth
         discovery filters (`StepBisimN`) that separate accidental local similarity from genuine
         non-bijective cross-scale correspondence.
      4. Neutrality of `ParticipatoryCore` and `IsSIW_Strong` across asymmetric hierarchy,
         symmetric non-hierarchical reciprocity, and contextual relative fundamentality.

    Honest boundary: `C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN; concrete finite models
    illustrate separation and neutrality without asserting universal metaphysical necessity.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.UnifiedParticipatoryCore
import GRF.UnifiedCoreTheory

namespace GRF.RecursiveConstitutionAndInvariance

open GRF.FormalHardening
open GRF.UnifiedParticipatoryCore
open GRF.UnifiedCoreTheory

/-! ### Section 1: Endogenous Interface Constitution & Non-Extensional Factorization (Theorems 1–3) -/

/-- Left participatory affordance profile derived solely from `comp`. -/
def LeftIface {P : Type} (C : ParticipatoryCore P) (x e : P) : Prop :=
  ∃ y : P, C.comp x e y

/-- Right participatory affordance profile derived solely from `comp`. -/
def RightIface {P : Type} (C : ParticipatoryCore P) (x e : P) : Prop :=
  ∃ y : P, C.comp e x y

/-- Coarser endogenous interface equivalence (forgets specific output identities). -/
def IfaceEquiv {P : Type} (C : ParticipatoryCore P) (x y : P) : Prop :=
  ∀ e : P, (LeftIface C x e ↔ LeftIface C y e) ∧ (RightIface C x e ↔ RightIface C y e)

/-- Core on `Fin 3` separating `IfaceEquiv` from `CtxEq`: elements `0` and `1` have
    identical left/right affordances (`e = 2`), yet yield distinct outcomes (`0` vs `1`). -/
def ifaceSplitCore : ParticipatoryCore (Fin 3) where
  comp a b c :=
    (a.val = 0 ∧ b.val = 2 ∧ c.val = 0) ∨
    (a.val = 1 ∧ b.val = 2 ∧ c.val = 1)

/-- Theorem 1 (Endogenous Interface Refinement & Separation, Arbitrary `{P : Type}`):
    `CtxEq` refines `IfaceEquiv`, `IfaceEquiv` is an equivalence relation on any
    `ParticipatoryCore P`, and `ifaceSplitCore` proves the refinement is strictly proper. -/
theorem endogenous_interface_refinement_and_separation {P : Type} (C : ParticipatoryCore P) :
    (∀ x y : P, CtxEq C x y → IfaceEquiv C x y) ∧
    (∀ x : P, IfaceEquiv C x x) ∧
    (∀ x y : P, IfaceEquiv C x y → IfaceEquiv C y x) ∧
    (∀ x y z : P, IfaceEquiv C x y → IfaceEquiv C y z → IfaceEquiv C x z) ∧
    (IfaceEquiv ifaceSplitCore ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
     ¬ CtxEq ifaceSplitCore ⟨0, by decide⟩ ⟨1, by decide⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy e
    refine ⟨⟨fun ⟨z, hz⟩ => ⟨z, (hxy e z).1.mp hz⟩, fun ⟨z, hz⟩ => ⟨z, (hxy e z).1.mpr hz⟩⟩,
            ⟨fun ⟨z, hz⟩ => ⟨z, (hxy e z).2.mp hz⟩, fun ⟨z, hz⟩ => ⟨z, (hxy e z).2.mpr hz⟩⟩⟩
  · intro x _; exact ⟨Iff.rfl, Iff.rfl⟩
  · intro x y hxy e; exact ⟨(hxy e).1.symm, (hxy e).2.symm⟩
  · intro x y z hxy hyz e; exact ⟨(hxy e).1.trans (hyz e).1, (hxy e).2.trans (hyz e).2⟩
  · intro e
    constructor
    · constructor
      · rintro ⟨_, ⟨_, he2, _⟩ | ⟨h01, _⟩⟩
        · exact ⟨⟨1, by decide⟩, Or.inr ⟨rfl, he2, rfl⟩⟩
        · exact absurd h01 (by decide)
      · rintro ⟨_, ⟨h10, _⟩ | ⟨_, he2, _⟩⟩
        · exact absurd h10 (by decide)
        · exact ⟨⟨0, by decide⟩, Or.inl ⟨rfl, he2, rfl⟩⟩
    · constructor
      · rintro ⟨_, ⟨_, h02, _⟩ | ⟨_, h02, _⟩⟩
        · exact absurd h02 (by decide)
        · exact absurd h02 (by decide)
      · rintro ⟨_, ⟨_, h12, _⟩ | ⟨_, h12, _⟩⟩
        · exact absurd h12 (by decide)
        · exact absurd h12 (by decide)
  · intro hEq
    have h120 : ifaceSplitCore.comp ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ :=
      (hEq ⟨2, by decide⟩ ⟨0, by decide⟩).1.mp (Or.inl ⟨rfl, rfl, rfl⟩)
    rcases h120 with ⟨h10, _⟩ | ⟨_, _, h01⟩
    · exact absurd h10 (by decide)
    · exact absurd h01 (by decide)

/-- Full two-sided participatory interface extracted from `C` at participant `x`. -/
def ifaceOf {P : Type} (C : ParticipatoryCore P) (x : P) :
    (P → P → Prop) × (P → P → Prop) :=
  (fun e z => C.comp x e z, fun e z => C.comp e x z)

/-- Existence of a deterministic extensional interface algebra computing the left
    continuation profile of any composite `c` from the interfaces of `a` and `b` alone. -/
def HasExtensionalInterfaceLaw {P : Type} (C : ParticipatoryCore P) : Prop :=
  ∃ F : ((P → P → Prop) × (P → P → Prop)) →
        ((P → P → Prop) × (P → P → Prop)) →
        (P → P → Prop),
    ∀ a b c : P, C.comp a b c →
      ∀ e z : P, C.comp c e z ↔ F (ifaceOf C a) (ifaceOf C b) e z

/-- Choice-free relational interface composition candidate witnessing the backward direction
    of Theorem 2. -/
def IfaceComp {P : Type} (C : ParticipatoryCore P)
    (I1 I2 : (P → P → Prop) × (P → P → Prop)) (e z : P) : Prop :=
  ∃ a b c : P,
    (∀ u v : P, (C.comp a u v ↔ I1.1 u v) ∧ (C.comp u a v ↔ I1.2 u v)) ∧
    (∀ u v : P, (C.comp b u v ↔ I2.1 u v) ∧ (C.comp u b v ↔ I2.2 u v)) ∧
    C.comp a b c ∧ C.comp c e z

/-- Theorem 2 (Exact Characterization of Extensional Interface Algebras, Arbitrary `{P : Type}`):
    A deterministic extensional interface algebra exists iff `comp` yields unique outcomes
    up to left-continuation equivalence — providing a choice-free exact boundary separating
    extensional interface calculi from nondeterministic open-fiber cores. -/
theorem extensional_interface_algebra_iff_unique_outcome_mod_ctxEq {P : Type}
    (C : ParticipatoryCore P) :
    HasExtensionalInterfaceLaw C ↔
      ∀ a b c1 c2 : P, C.comp a b c1 → C.comp a b c2 →
        ∀ e z : P, C.comp c1 e z ↔ C.comp c2 e z := by
  constructor
  · rintro ⟨F, hF⟩ a b c1 c2 h1 h2 e z
    exact (hF a b c1 h1 e z).trans (hF a b c2 h2 e z).symm
  · intro hUniq
    refine ⟨IfaceComp C, ?_⟩
    intro a b c habc e z
    constructor
    · intro hcez
      exact ⟨a, b, c, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, habc, hcez⟩
    · rintro ⟨a', b', c', ha', hb', ha'b'c', hc'ez⟩
      have habc' : C.comp a b c' :=
        (ctxEq_input_congruence_universal C a' a b' b c' ha' hb').mp ha'b'c'
      exact (hUniq a b c' c habc' habc e z).mp hc'ez

/-- Theorem 3 (Cantor Diagonal Boundary Against Flat Self-Complete Constraint Closure,
    Arbitrary `{P : Type}`):
    No single-level `ParticipatoryCore P` can internally represent every subset `S : P → Prop`
    as an affordance profile `Aff C · (rep S)` nor as a diagonal self-action `RuleOf C (rep S)`. -/
theorem cantor_diagonal_forbids_flat_self_complete_constraint_closure {P : Type}
    (C : ParticipatoryCore P) :
    (¬ ∃ rep : (P → Prop) → P, ∀ (S : P → Prop) (x : P), Aff C x (rep S) ↔ S x) ∧
    (¬ ∃ rep : (P → Prop) → P, ∀ (S : P → Prop) (x : P), RuleOf C (rep S) x x ↔ S x) := by
  constructor
  · rintro ⟨rep, hrep⟩
    let D : P → Prop := fun x => ¬ Aff C x x
    have hdiag : Aff C (rep D) (rep D) ↔ ¬ Aff C (rep D) (rep D) := hrep D (rep D)
    exact (fun h => hdiag.mp h h) (hdiag.mpr fun h => hdiag.mp h h)
  · rintro ⟨rep, hrep⟩
    let D : P → Prop := fun x => ¬ RuleOf C x x x
    have hdiag : RuleOf C (rep D) (rep D) (rep D) ↔ ¬ RuleOf C (rep D) (rep D) (rep D) :=
      hrep D (rep D)
    exact (fun h => hdiag.mp h h) (hdiag.mpr fun h => hdiag.mp h h)

/-! ### Section 2: Stratified & Higher-Order Recursive Constitution (Theorems 4–6) -/

/-- Constituted participatory event retaining source, partner, outcome, and validity witness. -/
structure Event {P : Type} (C : ParticipatoryCore P) where
  src   : P
  part  : P
  out   : P
  valid : C.comp src part out

/-- Higher-order `ParticipatoryCore` whose participants are constituted events of `C`,
    composing sequentially when the first event's outcome matches the second event's source. -/
def eventCore {P : Type} (C : ParticipatoryCore P) : ParticipatoryCore (Event C) where
  comp e1 e2 e3 :=
    e1.out = e2.src ∧ e3.src = e1.src ∧ e3.part = e2.part ∧ e3.out = e2.out

/-- Identity morphism on a `ParticipatoryCore`. -/
def idCoreHom {P : Type} (C : ParticipatoryCore P) : CoreHom C C where
  fn := id
  pres _ _ _ h := h

/-- Composition of two `CoreHom` morphisms. -/
def compCoreHom {P1 P2 P3 : Type}
    {C1 : ParticipatoryCore P1} {C2 : ParticipatoryCore P2} {C3 : ParticipatoryCore P3}
    (h1 : CoreHom C1 C2) (h2 : CoreHom C2 C3) : CoreHom C1 C3 where
  fn := h2.fn ∘ h1.fn
  pres a b c h := h2.pres _ _ _ (h1.pres a b c h)

/-- Functorial lift of a `CoreHom` to constituted events `Event C`. -/
def eventHom {P1 P2 : Type} {C1 : ParticipatoryCore P1} {C2 : ParticipatoryCore P2}
    (h : CoreHom C1 C2) : CoreHom (eventCore C1) (eventCore C2) where
  fn e := ⟨h.fn e.src, h.fn e.part, h.fn e.out, h.pres e.src e.part e.out e.valid⟩
  pres _ _ _ hcomp :=
    ⟨congrArg h.fn hcomp.1,
     congrArg h.fn hcomp.2.1,
     congrArg h.fn hcomp.2.2.1,
     congrArg h.fn hcomp.2.2.2⟩

/-- Packaged carrier and core pair at recursion level `n`. -/
structure CoreObj where
  Carrier : Type
  core    : ParticipatoryCore Carrier

/-- Recursive event-tower construction packaging each level's carrier and core. -/
def iterObj {P : Type} (C : ParticipatoryCore P) : Nat → CoreObj
  | 0 => ⟨P, C⟩
  | n + 1 => ⟨Event (iterObj C n).core, eventCore (iterObj C n).core⟩

/-- Carrier at recursion level `n` (strictly in `Type`, zero universe bumps). -/
def IterCarrier {P : Type} (C : ParticipatoryCore P) (n : Nat) : Type :=
  (iterObj C n).Carrier

/-- Recursive `ParticipatoryCore` at level `n` over constituted events of level `n - 1`. -/
def IterCore {P : Type} (C : ParticipatoryCore P) (n : Nat) :
    ParticipatoryCore (IterCarrier C n) :=
  (iterObj C n).core

/-- Functorial lift of a `CoreHom` to every level `n` of the recursive event tower. -/
def iterCoreHom {P1 P2 : Type} {C1 : ParticipatoryCore P1} {C2 : ParticipatoryCore P2}
    (h : CoreHom C1 C2) : (n : Nat) → CoreHom (IterCore C1 n) (IterCore C2 n)
  | 0 => h
  | n + 1 => eventHom (iterCoreHom h n)

/-- Theorem 4 (Recursive Event-Tower Functorial Lifting, Arbitrary `{P1 P2 P3 : Type}`):
    Both `eventHom` and its arbitrary-depth iterate `iterCoreHom n` preserve identities and
    compositions pointwise at every level `n : Nat`, lifting structure-preserving maps
    recursively across constituted higher-order participants. -/
theorem recursive_tower_functorial_lifting {P1 P2 P3 : Type}
    (C1 : ParticipatoryCore P1) (C2 : ParticipatoryCore P2) (C3 : ParticipatoryCore P3)
    (h1 : CoreHom C1 C2) (h2 : CoreHom C2 C3) :
    (∀ e : Event C1, (eventHom (idCoreHom C1)).fn e = e) ∧
    (∀ e : Event C1,
      (eventHom (compCoreHom h1 h2)).fn e = (eventHom h2).fn ((eventHom h1).fn e)) ∧
    (∀ (n : Nat) (x : IterCarrier C1 n), (iterCoreHom (idCoreHom C1) n).fn x = x) ∧
    (∀ (n : Nat) (x : IterCarrier C1 n),
      (iterCoreHom (compCoreHom h1 h2) n).fn x =
        (iterCoreHom h2 n).fn ((iterCoreHom h1 n).fn x)) := by
  have hIdEv : ∀ {Q : Type} {CQ : ParticipatoryCore Q} (e : Event CQ),
      (eventHom (idCoreHom CQ)).fn e = e := by
    intro Q CQ e; cases e; rfl
  have hCompEv : ∀ {Q1 Q2 Q3 : Type}
      {CQ1 : ParticipatoryCore Q1} {CQ2 : ParticipatoryCore Q2} {CQ3 : ParticipatoryCore Q3}
      (f : CoreHom CQ1 CQ2) (g : CoreHom CQ2 CQ3) (e : Event CQ1),
      (eventHom (compCoreHom f g)).fn e = (eventHom g).fn ((eventHom f).fn e) := by
    intro _ _ _ _ _ _ _ _ e; cases e; rfl
  have hExtEv : ∀ {Q : Type} {CQ : ParticipatoryCore Q} {e1 e2 : Event CQ},
      e1.src = e2.src → e1.part = e2.part → e1.out = e2.out → e1 = e2 := by
    intro Q CQ e1 e2 hs hp ho
    cases e1; cases e2; cases hs; cases hp; cases ho; rfl
  refine ⟨hIdEv, hCompEv h1 h2, ?_, ?_⟩
  · intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro e
      cases e with
      | mk s p o v =>
        exact hExtEv (ih s) (ih p) (ih o)
  · intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro e
      cases e with
      | mk s p o v =>
        exact hExtEv (ih s) (ih p) (ih o)

/-- Theorem 5 (Provenance-Sensitive Higher-Order Participation Breaks Outcome Extensionality):
    Universally, whenever two distinct constituted events share the same outcome `out`, there
    exists a higher-order core over `Event C` distinguishing them that cannot factor through any
    relation depending solely on outcomes `x.out, y.out, z.out`. Instantiated directly on
    `twinCore` (`0 + 1 ⇝ 2` vs `1 + 0 ⇝ 2`). -/
theorem provenance_sensitive_higher_order_participation_breaks_outcome_extensionality :
    (∀ {P : Type} (C : ParticipatoryCore P) (e1 e2 : Event C),
      e1.out = e2.out → e1 ≠ e2 →
      ∃ H : ParticipatoryCore (Event C),
        Aff H e1 e1 ∧
        ¬ Aff H e2 e1 ∧
        ¬ ∃ F : P → P → P → Prop, ∀ x y z : Event C, H.comp x y z ↔ F x.out y.out z.out) ∧
    (∃ (e1 e2 : Event twinCore) (H : ParticipatoryCore (Event twinCore)),
      e1.out = e2.out ∧ e1 ≠ e2 ∧
      Aff H e1 e1 ∧ ¬ Aff H e2 e1 ∧
      ¬ ∃ F : Fin 3 → Fin 3 → Fin 3 → Prop,
        ∀ x y z : Event twinCore, H.comp x y z ↔ F x.out y.out z.out) := by
  have hUniv : ∀ {P : Type} (C : ParticipatoryCore P) (e1 e2 : Event C),
      e1.out = e2.out → e1 ≠ e2 →
      ∃ H : ParticipatoryCore (Event C),
        Aff H e1 e1 ∧
        ¬ Aff H e2 e1 ∧
        ¬ ∃ F : P → P → P → Prop, ∀ x y z : Event C, H.comp x y z ↔ F x.out y.out z.out := by
    intro P C e1 e2 hOut hNe
    let H : ParticipatoryCore (Event C) := ⟨fun x y z => x = e1 ∧ y = e1 ∧ z = e1⟩
    refine ⟨H, ⟨e1, rfl, rfl, rfl⟩, ?_, ?_⟩
    · rintro ⟨_, h21, _⟩; exact hNe h21.symm
    · rintro ⟨F, hF⟩
      have hF1 : F e1.out e1.out e1.out := (hF e1 e1 e1).mp ⟨rfl, rfl, rfl⟩
      rw [hOut] at hF1
      have hH21 : H.comp e2 e1 e1 := by
        refine (hF e2 e1 e1).mpr ?_
        rw [← hOut]
        exact (hF e1 e1 e1).mp ⟨rfl, rfl, rfl⟩
      exact hNe hH21.1.symm
  refine ⟨hUniv, ?_⟩
  let e1 : Event twinCore :=
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  let e2 : Event twinCore :=
    ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hNe : e1 ≠ e2 := by
    intro h
    have hs : e1.src.val = e2.src.val := congrArg (fun e => e.src.val) h
    exact absurd hs (by decide)
  obtain ⟨H, hAff1, hNAff2, hNoFact⟩ := hUniv twinCore e1 e2 rfl hNe
  exact ⟨e1, e2, H, rfl, hNe, hAff1, hNAff2, hNoFact⟩

/-- Two-level stratified core: a meta-level core on rule indices `M` governs which level-0
    compositional core `level0 m : ParticipatoryCore P` operates. -/
structure StratifiedCore (P M : Type) where
  metaCore : ParticipatoryCore M
  level0   : M → ParticipatoryCore P

/-- Concrete stratified witness: base level-0 rules `0` and `1` cannot reach `2` from `{0, 1}`,
    while meta-level composition `0 + 1 ⇝ 2` constitutes meta-rule `2`, whose level-0 core
    generates `2` from `{0, 1}`. -/
def stratWitness : StratifiedCore (Fin 3) (Fin 3) where
  metaCore := ⟨fun a b c => a.val = 0 ∧ b.val = 1 ∧ c.val = 2⟩
  level0 m :=
    if m.val = 2 then ⟨fun a b c => a.val = 0 ∧ b.val = 1 ∧ c.val = 2⟩
    else ⟨fun _ _ _ => False⟩

/-- Theorem 6 (Stratified Meta-Rule Refinement Overcomes Fixed Level-0 Bootstrap Barriers):
    Universally, when `m0` faces a `IsCompClosed` barrier excluding `x` while meta-level
    composition generates `m1` whose level-0 core generates `x`, stratification breaks the
    fixed level-0 barrier cleanly — witnessed concretely by `stratWitness`. -/
theorem stratified_meta_rule_refinement_overcomes_fixed_level0 :
    (∀ {P M : Type} (S : StratifiedCore P M) (BaseM : M → Prop) (Base A : P → Prop)
       (m0 m1 : M) (x : P),
      IsCompClosed (S.level0 m0) Base A → ¬ A x →
      Gen S.metaCore BaseM m1 → Gen (S.level0 m1) Base x →
      ¬ Gen (S.level0 m0) Base x ∧ Gen (S.level0 m1) Base x) ∧
    (¬ Gen (stratWitness.level0 ⟨0, by decide⟩) (fun u => u.val < 2) ⟨2, by decide⟩ ∧
     Gen stratWitness.metaCore (fun m => m.val < 2) ⟨2, by decide⟩ ∧
     Gen (stratWitness.level0 ⟨2, by decide⟩) (fun u => u.val < 2) ⟨2, by decide⟩) := by
  have hUniv : ∀ {P M : Type} (S : StratifiedCore P M) (BaseM : M → Prop) (Base A : P → Prop)
      (m0 m1 : M) (x : P),
      IsCompClosed (S.level0 m0) Base A → ¬ A x →
      Gen S.metaCore BaseM m1 → Gen (S.level0 m1) Base x →
      ¬ Gen (S.level0 m0) Base x ∧ Gen (S.level0 m1) Base x := by
    intro P M S BaseM Base A m0 m1 x hClosed hNotA _ hGen1
    exact ⟨(comp_bootstrap_barrier_iff (S.level0 m0) Base x).mpr ⟨A, hClosed, hNotA⟩, hGen1⟩
  refine ⟨hUniv, ?_, ?_, ?_⟩
  · have hClosed : IsCompClosed (stratWitness.level0 ⟨0, by decide⟩)
        (fun u : Fin 3 => u.val < 2) (fun u : Fin 3 => u.val < 2) :=
      ⟨fun _ h => h, fun _ _ _ _ _ h => by dsimp only [stratWitness] at h; exact False.elim h⟩
    have hNot2 : ¬ (2 < 2) := Nat.lt_irrefl 2
    exact (comp_bootstrap_barrier_iff (stratWitness.level0 ⟨0, by decide⟩)
      (fun u => u.val < 2) ⟨2, by decide⟩).mpr
      ⟨fun u => u.val < 2, hClosed, hNot2⟩
  · exact Gen.step (Gen.base (x := ⟨0, by decide⟩) (Nat.zero_lt_succ 1))
      (Gen.base (x := ⟨1, by decide⟩) (Nat.lt_succ_self 1)) ⟨rfl, rfl, rfl⟩
  · exact Gen.step (Gen.base (x := ⟨0, by decide⟩) (Nat.zero_lt_succ 1))
      (Gen.base (x := ⟨1, by decide⟩) (Nat.lt_succ_self 1)) ⟨rfl, rfl, rfl⟩

/-! ### Section 3: Discovery of Recursive Structural Isomorphisms Across Scales (Theorems 7–8) -/

/-- Relational composition of two binary correspondence relations. -/
def relComp {A B C : Type} (R1 : A → B → Prop) (R2 : B → C → Prop) : A → C → Prop :=
  fun a c => ∃ b : B, R1 a b ∧ R2 b c

/-- Non-bijective relational bisimulation between two `ParticipatoryCore` structures. -/
structure CoreBisim {P1 P2 : Type}
    (C1 : ParticipatoryCore P1) (C2 : ParticipatoryCore P2) (R : P1 → P2 → Prop) where
  fwd : ∀ a1 b1 c1 a2 b2, R a1 a2 → R b1 b2 → C1.comp a1 b1 c1 → ∃ c2, C2.comp a2 b2 c2 ∧ R c1 c2
  bwd : ∀ a2 b2 c2 a1 b1, R a1 a2 → R b1 b2 → C2.comp a2 b2 c2 → ∃ c1, C1.comp a1 b1 c1 ∧ R c1 c2

/-- Standard relational bisimulation between two transition systems (Park 1981 / Milner 1989). -/
structure StepBisim {P1 P2 : Type}
    (R1 : P1 → P1 → Prop) (R2 : P2 → P2 → Prop) (B : P1 → P2 → Prop) where
  fwd : ∀ x1 y1 x2, B x1 x2 → R1 x1 y1 → ∃ y2, R2 x2 y2 ∧ B y1 y2
  bwd : ∀ x2 y2 x1, B x1 x2 → R2 x2 y2 → ∃ y1, R1 x1 y1 ∧ B y1 y2

/-- Stratified `n`-step bisimulation approximation used as a necessary discovery filter. -/
def StepBisimN {P1 P2 : Type} (R1 : P1 → P1 → Prop) (R2 : P2 → P2 → Prop) :
    Nat → P1 → P2 → Prop
  | 0, _, _ => True
  | n + 1, x1, x2 =>
      (∀ y1, R1 x1 y1 → ∃ y2, R2 x2 y2 ∧ StepBisimN R1 R2 n y1 y2) ∧
      (∀ y2, R2 x2 y2 → ∃ y1, R1 x1 y1 ∧ StepBisimN R1 R2 n y1 y2)

/-- Theorem 7 (Cross-Scale Bisimulation Composition & Stratified Discovery Filter,
    Arbitrary `{P1 P2 P3 : Type}`):
    (1) `CoreBisim` composes across non-isomorphic scales;
    (2) `CoreBisim` preserves `GenStep n` and `Gen` without any bijection;
    (3) `StepBisim` composes;
    (4) `StepBisimN` is antitone in depth `n`;
    (5) every full `StepBisim` passes `StepBisimN` at every depth `n` (so failing at any
        finite depth rigorously rules out bisimulation). -/
theorem cross_scale_bisim_composition_and_discovery_filter {P1 P2 P3 : Type}
    (C1 : ParticipatoryCore P1) (C2 : ParticipatoryCore P2) (C3 : ParticipatoryCore P3)
    (T1 : P1 → P1 → Prop) (T2 : P2 → P2 → Prop) (T3 : P3 → P3 → Prop) :
    (∀ (R12 : P1 → P2 → Prop) (R23 : P2 → P3 → Prop),
      CoreBisim C1 C2 R12 → CoreBisim C2 C3 R23 → CoreBisim C1 C3 (relComp R12 R23)) ∧
    (∀ (R : P1 → P2 → Prop) (Base1 : P1 → Prop) (Base2 : P2 → Prop),
      CoreBisim C1 C2 R →
      (∀ x1, Base1 x1 → ∃ x2, Base2 x2 ∧ R x1 x2) →
      (∀ n x1, GenStep C1 Base1 n x1 → ∃ x2, GenStep C2 Base2 n x2 ∧ R x1 x2) ∧
      (∀ x1, Gen C1 Base1 x1 → ∃ x2, Gen C2 Base2 x2 ∧ R x1 x2)) ∧
    (∀ (B12 : P1 → P2 → Prop) (B23 : P2 → P3 → Prop),
      StepBisim T1 T2 B12 → StepBisim T2 T3 B23 → StepBisim T1 T3 (relComp B12 B23)) ∧
    (∀ n x1 x2, StepBisimN T1 T2 (n + 1) x1 x2 → StepBisimN T1 T2 n x1 x2) ∧
    (∀ (B : P1 → P2 → Prop),
      StepBisim T1 T2 B → ∀ x1 x2, B x1 x2 → ∀ n, StepBisimN T1 T2 n x1 x2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R12 R23 h12 h23
    refine ⟨?_, ?_⟩
    · rintro a1 b1 c1 a3 b3 ⟨a2, ha12, ha23⟩ ⟨b2, hb12, hb23⟩ h1
      obtain ⟨c2, hc2, hc12⟩ := h12.fwd a1 b1 c1 a2 b2 ha12 hb12 h1
      obtain ⟨c3, hc3, hc23⟩ := h23.fwd a2 b2 c2 a3 b3 ha23 hb23 hc2
      exact ⟨c3, hc3, c2, hc12, hc23⟩
    · rintro a3 b3 c3 a1 b1 ⟨a2, ha12, ha23⟩ ⟨b2, hb12, hb23⟩ h3
      obtain ⟨c2, hc2, hc23⟩ := h23.bwd a3 b3 c3 a2 b2 ha23 hb23 h3
      obtain ⟨c1, hc1, hc12⟩ := h12.bwd a2 b2 c2 a1 b1 ha12 hb12 hc2
      exact ⟨c1, hc1, c2, hc12, hc23⟩
  · intro R Base1 Base2 hB hBase
    refine ⟨?_, ?_⟩
    · intro n
      induction n with
      | zero => exact hBase
      | succ k ih =>
        intro x1 hx1
        rcases hx1 with hPrev | ⟨a1, b1, ha1, hb1, hab1⟩
        · obtain ⟨x2, hx2, hRx⟩ := ih x1 hPrev
          exact ⟨x2, Or.inl hx2, hRx⟩
        · obtain ⟨a2, ha2, hRa⟩ := ih a1 ha1
          obtain ⟨b2, hb2, hRb⟩ := ih b1 hb1
          obtain ⟨x2, hx2, hRx⟩ := hB.fwd a1 b1 x1 a2 b2 hRa hRb hab1
          exact ⟨x2, Or.inr ⟨a2, b2, ha2, hb2, hx2⟩, hRx⟩
    · intro x1 hx1
      induction hx1 with
      | base hb =>
        obtain ⟨x2, hx2, hRx⟩ := hBase _ hb
        exact ⟨x2, Gen.base hx2, hRx⟩
      | step _ _ hab iha ihb =>
        obtain ⟨a2, ha2, hRa⟩ := iha
        obtain ⟨b2, hb2, hRb⟩ := ihb
        obtain ⟨c2, hc2, hRc⟩ := hB.fwd _ _ _ a2 b2 hRa hRb hab
        exact ⟨c2, Gen.step ha2 hb2 hc2, hRc⟩
  · intro B12 B23 h12 h23
    refine ⟨?_, ?_⟩
    · rintro x1 y1 x3 ⟨x2, hx12, hx23⟩ h1
      obtain ⟨y2, hy2, hy12⟩ := h12.fwd x1 y1 x2 hx12 h1
      obtain ⟨y3, hy3, hy23⟩ := h23.fwd x2 y2 x3 hx23 hy2
      exact ⟨y3, hy3, y2, hy12, hy23⟩
    · rintro x3 y3 x1 ⟨x2, hx12, hx23⟩ h3
      obtain ⟨y2, hy2, hy23⟩ := h23.bwd x3 y3 x2 hx23 h3
      obtain ⟨y1, hy1, hy12⟩ := h12.bwd x2 y2 x1 hx12 hy2
      exact ⟨y1, hy1, y2, hy12, hy23⟩
  · intro n
    induction n with
    | zero => intro _ _ _; trivial
    | succ k ih =>
      intro x1 x2 ⟨hfwd, hbwd⟩
      refine ⟨?_, ?_⟩
      · intro y1 h1
        obtain ⟨y2, h2, hy⟩ := hfwd y1 h1
        exact ⟨y2, h2, ih y1 y2 hy⟩
      · intro y2 h2
        obtain ⟨y1, h1, hy⟩ := hbwd y2 h2
        exact ⟨y1, h1, ih y1 y2 hy⟩
  · intro B hB x1 x2 hxy n
    induction n generalizing x1 x2 with
    | zero => trivial
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · intro y1 h1
        obtain ⟨y2, h2, hy⟩ := hB.fwd x1 y1 x2 hxy h1
        exact ⟨y2, h2, ih y1 y2 hy⟩
      · intro y2 h2
        obtain ⟨y1, h1, hy⟩ := hB.bwd x2 y2 x1 hxy h2
        exact ⟨y1, h1, ih y1 y2 hy⟩

/-- 2-cycle toggle core on `Fin 2` (`0 ↔ 1` with partner `0`). -/
def cyc2Core : ParticipatoryCore (Fin 2) where
  comp a e b := e.val = 0 ∧ a ≠ b

/-- 1-step stopping core on `Fin 2` (`0 → 1`, then dead-end at `1`). -/
def stop2Core : ParticipatoryCore (Fin 2) where
  comp a e b := e.val = 0 ∧ a.val = 0 ∧ b.val = 1

/-- 4-cycle core on `Fin 4` (`0 → 1 → 2 → 3 → 0` with partner `0`). -/
def cyc4Core : ParticipatoryCore (Fin 4) where
  comp a e b :=
    e.val = 0 ∧
    ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨
     (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0))

/-- Choice-free finite pigeonhole: `Fin 4` cannot inject into `Fin 2`. -/
private theorem no_inj_fin4_to_fin2 : ¬ ∃ f : Fin 4 → Fin 2, ∀ x y, f x = f y → x = y := by
  rintro ⟨f, hInj⟩
  have c0 := (f ⟨0, by decide⟩).isLt
  have c1 := (f ⟨1, by decide⟩).isLt
  have c2 := (f ⟨2, by decide⟩).isLt
  have h01 : (f ⟨0, by decide⟩).val ≠ (f ⟨1, by decide⟩).val :=
    fun h => absurd (hInj ⟨0, by decide⟩ ⟨1, by decide⟩ (Fin.ext h)) (by decide)
  have h02 : (f ⟨0, by decide⟩).val ≠ (f ⟨2, by decide⟩).val :=
    fun h => absurd (hInj ⟨0, by decide⟩ ⟨2, by decide⟩ (Fin.ext h)) (by decide)
  have h12 : (f ⟨1, by decide⟩).val ≠ (f ⟨2, by decide⟩).val :=
    fun h => absurd (hInj ⟨1, by decide⟩ ⟨2, by decide⟩ (Fin.ext h)) (by decide)
  cases h0 : (f ⟨0, by decide⟩).val with
  | zero =>
    cases h1 : (f ⟨1, by decide⟩).val with
    | zero => exact h01 (h0.trans h1.symm)
    | succ k1 =>
      cases k1 with
      | zero =>
        cases h2 : (f ⟨2, by decide⟩).val with
        | zero => exact h02 (h0.trans h2.symm)
        | succ k2 =>
          cases k2 with
          | zero => exact h12 (h1.trans h2.symm)
          | succ k2' =>
            rw [h2] at c2
            exact False.elim (Nat.not_lt_zero k2' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ c2)))
      | succ k1' =>
        rw [h1] at c1
        exact False.elim (Nat.not_lt_zero k1' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ c1)))
  | succ k0 =>
    cases k0 with
    | zero =>
      cases h1 : (f ⟨1, by decide⟩).val with
      | zero =>
        cases h2 : (f ⟨2, by decide⟩).val with
        | zero => exact h12 (h1.trans h2.symm)
        | succ k2 =>
          cases k2 with
          | zero => exact h02 (h0.trans h2.symm)
          | succ k2' =>
            rw [h2] at c2
            exact False.elim (Nat.not_lt_zero k2' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ c2)))
      | succ k1 =>
        cases k1 with
        | zero => exact h01 (h0.trans h1.symm)
        | succ k1' =>
          rw [h1] at c1
          exact False.elim (Nat.not_lt_zero k1' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ c1)))
    | succ k0' =>
      rw [h0] at c0
      exact False.elim (Nat.not_lt_zero k0' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ c0)))

/-- Theorem 8 (Accidental Local Similarity Refuted & Non-Bijective Cross-Scale Bisimulation
    Discovered):
    - Part A: `cyc2Core` and `stop2Core` match at depth 1 (`StepBisimN 1 0 0`), fail at depth 2
      (`¬ StepBisimN 2 0 0`), and therefore admit NO full `StepBisim` linking `(0, 0)`.
    - Part B: `cyc4Core` (`Fin 4`) and `cyc2Core` (`Fin 2`) admit a total parity `StepBisim`
      across non-bijective scales (`Fin 4 ↛ Fin 2`). -/
theorem accidental_local_similarity_refuted_and_nonbijective_bisim_discovered :
    let Env2 : Fin 2 → Prop := fun x => x.val = 0
    let Env4 : Fin 4 → Prop := fun x => x.val = 0
    let B : Fin 4 → Fin 2 → Prop := fun x y =>
      ((x.val = 0 ∨ x.val = 2) ∧ y.val = 0) ∨ ((x.val = 1 ∨ x.val = 3) ∧ y.val = 1)
    (StepBisimN (Step cyc2Core Env2) (Step stop2Core Env2) 1 ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
     ¬ StepBisimN (Step cyc2Core Env2) (Step stop2Core Env2) 2 ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
     ¬ ∃ R, StepBisim (Step cyc2Core Env2) (Step stop2Core Env2) R ∧ R ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
    (StepBisim (Step cyc4Core Env4) (Step cyc2Core Env2) B ∧
     (∀ x : Fin 4, ∃ y : Fin 2, B x y) ∧
     (∀ y : Fin 2, ∃ x : Fin 4, B x y) ∧
     ¬ ∃ f : Fin 4 → Fin 2, ∀ x y, f x = f y → x = y) := by
  have hFilt := (cross_scale_bisim_composition_and_discovery_filter
    cyc2Core stop2Core cyc2Core
    (Step cyc2Core (fun x => x.val = 0))
    (Step stop2Core (fun x => x.val = 0))
    (Step cyc2Core (fun x => x.val = 0))).2.2.2.2
  have hNot2 : ¬ StepBisimN (Step cyc2Core (fun x => x.val = 0))
      (Step stop2Core (fun x => x.val = 0)) 2 ⟨0, by decide⟩ ⟨0, by decide⟩ := by
    rintro ⟨hfwd, _⟩
    obtain ⟨y2, ⟨_, _, _, _, hy2⟩, hy1, _⟩ :=
      hfwd ⟨1, by decide⟩ ⟨⟨0, by decide⟩, rfl, rfl, by decide⟩
    have hy2Eq : y2 = ⟨1, by decide⟩ := Fin.ext hy2
    rw [hy2Eq] at hy1
    obtain ⟨z2, ⟨_, _, _, hz0, _⟩, _⟩ :=
      hy1 ⟨0, by decide⟩ ⟨⟨0, by decide⟩, rfl, rfl, by decide⟩
    exact absurd hz0 (by decide)
  refine ⟨⟨⟨?_, ?_⟩, hNot2, ?_⟩, ?_, ?_, ?_, no_inj_fin4_to_fin2⟩
  · intro y1 _
    exact ⟨⟨1, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, rfl, rfl⟩, trivial⟩
  · intro y2 _
    exact ⟨⟨1, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, by decide⟩, trivial⟩
  · rintro ⟨R, hR, h00⟩
    exact hNot2 (hFilt R hR ⟨0, by decide⟩ ⟨0, by decide⟩ h00 2)
  · refine ⟨?_, ?_⟩
    · rintro x1 y1 x2 hB ⟨_, _, _, hStep⟩
      rcases hB with ⟨hxEven, hx2⟩ | ⟨hxOdd, hx2⟩
      · rcases hxEven with hx0 | hx2'
        · rcases hStep with ⟨_, hy1⟩ | ⟨h01, _⟩ | ⟨h02, _⟩ | ⟨h03, _⟩
          · exact ⟨⟨1, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, fun h => by
              have hv := congrArg Fin.val h; rw [hx2] at hv; exact absurd hv (by decide)⟩,
              Or.inr ⟨Or.inl hy1, rfl⟩⟩
          · rw [hx0] at h01; exact absurd h01 (by decide)
          · rw [hx0] at h02; exact absurd h02 (by decide)
          · rw [hx0] at h03; exact absurd h03 (by decide)
        · rcases hStep with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨_, hy3⟩ | ⟨h23, _⟩
          · rw [hx2'] at h20; exact absurd h20 (by decide)
          · rw [hx2'] at h21; exact absurd h21 (by decide)
          · exact ⟨⟨1, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, fun h => by
              have hv := congrArg Fin.val h; rw [hx2] at hv; exact absurd hv (by decide)⟩,
              Or.inr ⟨Or.inr hy3, rfl⟩⟩
          · rw [hx2'] at h23; exact absurd h23 (by decide)
      · rcases hxOdd with hx1 | hx3
        · rcases hStep with ⟨h10, _⟩ | ⟨_, hy2⟩ | ⟨h12, _⟩ | ⟨h13, _⟩
          · rw [hx1] at h10; exact absurd h10 (by decide)
          · exact ⟨⟨0, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, fun h => by
              have hv := congrArg Fin.val h; rw [hx2] at hv; exact absurd hv (by decide)⟩,
              Or.inl ⟨Or.inr hy2, rfl⟩⟩
          · rw [hx1] at h12; exact absurd h12 (by decide)
          · rw [hx1] at h13; exact absurd h13 (by decide)
        · rcases hStep with ⟨h30, _⟩ | ⟨h31, _⟩ | ⟨h32, _⟩ | ⟨_, hy0⟩
          · rw [hx3] at h30; exact absurd h30 (by decide)
          · rw [hx3] at h31; exact absurd h31 (by decide)
          · rw [hx3] at h32; exact absurd h32 (by decide)
          · exact ⟨⟨0, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, fun h => by
              have hv := congrArg Fin.val h; rw [hx2] at hv; exact absurd hv (by decide)⟩,
              Or.inl ⟨Or.inl hy0, rfl⟩⟩
    · rintro x2 y2 x1 hB ⟨_, _, _, hNe⟩
      have hy2val : (x2.val = 0 → y2.val = 1) ∧ (x2.val = 1 → y2.val = 0) := by
        constructor
        · intro hx0
          cases y2 with
          | mk yv hyv =>
            match yv with
            | 0 => exact False.elim (hNe (Fin.ext (hx0.trans rfl)))
            | 1 => rfl
        · intro hx1
          cases y2 with
          | mk yv hyv =>
            match yv with
            | 0 => rfl
            | 1 => exact False.elim (hNe (Fin.ext (hx1.trans rfl)))
      rcases hB with ⟨hxEven, hx0⟩ | ⟨hxOdd, hx1⟩
      · have hy1 := hy2val.1 hx0
        rcases hxEven with h0 | h2
        · exact ⟨⟨1, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, Or.inl ⟨h0, rfl⟩⟩,
            Or.inr ⟨Or.inl rfl, hy1⟩⟩
        · exact ⟨⟨3, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩,
            Or.inr ⟨Or.inr rfl, hy1⟩⟩
      · have hy0 := hy2val.2 hx1
        rcases hxOdd with h1 | h3
        · exact ⟨⟨2, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inl ⟨h1, rfl⟩)⟩,
            Or.inl ⟨Or.inr rfl, hy0⟩⟩
        · exact ⟨⟨0, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨h3, rfl⟩))⟩,
            Or.inl ⟨Or.inl rfl, hy0⟩⟩
  · intro x
    cases x with
    | mk xv hxv =>
      match xv with
      | 0 => exact ⟨⟨0, by decide⟩, Or.inl ⟨Or.inl rfl, rfl⟩⟩
      | 1 => exact ⟨⟨1, by decide⟩, Or.inr ⟨Or.inl rfl, rfl⟩⟩
      | 2 => exact ⟨⟨0, by decide⟩, Or.inl ⟨Or.inr rfl, rfl⟩⟩
      | 3 => exact ⟨⟨1, by decide⟩, Or.inr ⟨Or.inr rfl, rfl⟩⟩
  · intro y
    cases y with
    | mk yv hyv =>
      match yv with
      | 0 => exact ⟨⟨0, by decide⟩, Or.inl ⟨Or.inl rfl, rfl⟩⟩
      | 1 => exact ⟨⟨1, by decide⟩, Or.inr ⟨Or.inl rfl, rfl⟩⟩

/-! ### Section 4: Neutral Ontological Taxonomy & Testing Original Assumptions (Theorems 9–10) -/

/-- Environmental enabling relation: `a` enables `b` relative to `Env` iff `b` has no
    operative step under `Env`, yet gains one once `a` is adjoined. -/
def Enables {P : Type} (C : ParticipatoryCore P) (Env : P → Prop) (a b : P) : Prop :=
  (¬ ∃ y : P, Step C Env b y) ∧ (∃ y : P, Step C (addEnv Env a) b y)

/-- Strictly asymmetric hierarchical core (`0` enables `1`, not vice versa). -/
def hierCore : ParticipatoryCore (Fin 3) where
  comp b e y := b.val = 1 ∧ e.val = 0 ∧ y.val = 2

/-- Strictly symmetric reciprocal co-constitution core (`0` and `1` mutually enable each other). -/
def recipCore : ParticipatoryCore (Fin 3) where
  comp b e y := y.val = 2 ∧ ((b.val = 1 ∧ e.val = 0) ∨ (b.val = 0 ∧ e.val = 1))

/-- Contextual relative-fundamentality core (`0` enables `1` in `Env₁ = {2}`;
    `1` enables `0` in `Env₂ = {3}`). -/
def relFundCore : ParticipatoryCore (Fin 4) where
  comp b e y :=
    y.val = 0 ∧
    ((b.val = 1 ∧ e.val = 0) ∨ (b.val = 0 ∧ e.val = 2) ∨
     (b.val = 0 ∧ e.val = 1) ∨ (b.val = 1 ∧ e.val = 3))

/-- Theorem 9 (Neutrality of `ParticipatoryCore` Across Ontological Regimes):
    The single-primitive framework enforces neither universal hierarchy nor universal
    non-hierarchy: it admits strict asymmetric enabling, mutual reciprocal enabling,
    and context-reversing relative fundamentality. -/
theorem participatory_core_neutral_across_ontological_regimes :
    let Env3 : Fin 3 → Prop := fun x => x.val = 2
    let EnvA : Fin 4 → Prop := fun x => x.val = 2
    let EnvB : Fin 4 → Prop := fun x => x.val = 3
    (Enables hierCore Env3 ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
     ¬ Enables hierCore Env3 ⟨1, by decide⟩ ⟨0, by decide⟩) ∧
    (Enables recipCore Env3 ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
     Enables recipCore Env3 ⟨1, by decide⟩ ⟨0, by decide⟩) ∧
    ((Enables relFundCore EnvA ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
      ¬ Enables relFundCore EnvA ⟨1, by decide⟩ ⟨0, by decide⟩) ∧
     (Enables relFundCore EnvB ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
      ¬ Enables relFundCore EnvB ⟨0, by decide⟩ ⟨1, by decide⟩)) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
  · rintro ⟨_, _, he2, _, he0, _⟩; rw [he2] at he0; exact absurd he0 (by decide)
  · exact ⟨⟨2, by decide⟩, ⟨0, by decide⟩, Or.inr rfl, rfl, rfl, rfl⟩
  · rintro ⟨_, _, _, _, h01, _⟩; exact absurd h01 (by decide)
  · rintro ⟨_, _, he2, _, ⟨_, he0⟩ | ⟨h10, _⟩⟩
    · rw [he2] at he0; exact absurd he0 (by decide)
    · exact absurd h10 (by decide)
  · exact ⟨⟨2, by decide⟩, ⟨0, by decide⟩, Or.inr rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨_, _, he2, _, ⟨h01, _⟩ | ⟨_, he1⟩⟩
    · exact absurd h01 (by decide)
    · rw [he2] at he1; exact absurd he1 (by decide)
  · exact ⟨⟨2, by decide⟩, ⟨1, by decide⟩, Or.inr rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨_, _, he2, _, ⟨_, he0⟩ | ⟨h10, _⟩ | ⟨h10, _⟩ | ⟨_, he3⟩⟩
    · rw [he2] at he0; exact absurd he0 (by decide)
    · exact absurd h10 (by decide)
    · exact absurd h10 (by decide)
    · rw [he2] at he3; exact absurd he3 (by decide)
  · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, Or.inr rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨hNo, _⟩
    exact hNo ⟨⟨0, by decide⟩, ⟨2, by decide⟩, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · rintro ⟨_, _, he3, _, ⟨h01, _⟩ | ⟨_, he2⟩ | ⟨_, he1⟩ | ⟨h01, _⟩⟩
    · exact absurd h01 (by decide)
    · rw [he3] at he2; exact absurd he2 (by decide)
    · rw [he3] at he1; exact absurd he1 (by decide)
    · exact absurd h01 (by decide)
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inr rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · rintro ⟨hNo, _⟩
    exact hNo ⟨⟨0, by decide⟩, ⟨3, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

/-- Asymmetric viable core where element `0` enables selective toggle `1 ↔ 2`. -/
def hierViableCore : ParticipatoryCore (Fin 3) where
  comp a e b := e.val = 0 ∧ ((a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1))

/-- Perfectly symmetric viable toggle core on `Fin 2` (`0 ↔ 1`, invariant under swapping `0, 1`). -/
def symViableCore : ParticipatoryCore (Fin 2) where
  comp a _ b := a ≠ b

/-- Swap involution on `Fin 2`. -/
def swapFin2 (x : Fin 2) : Fin 2 :=
  if x.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Theorem 10 (Relational Fitness Does Not Force a Single Ontological Primacy):
    `IsSIW_Strong` is satisfied BOTH by a strictly asymmetric hierarchical core (`hierViableCore`,
    where `0` enables `1` and `1` does not enable `0`) AND by a perfectly symmetric
    non-hierarchical core (`symViableCore`, admitting an environment-preserving self-inverse
    `CoreHom` swapping `0` and `1` so neither element can be asymmetrically primary). -/
theorem relational_fitness_does_not_force_single_ontological_primacy :
    let EnvH : Fin 3 → Prop := fun x => x.val = 2
    let EnvS : Fin 2 → Prop := fun _ => True
    (Enables hierViableCore EnvH ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
     ¬ Enables hierViableCore EnvH ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
     IsSIW_Strong (Step hierViableCore (addEnv EnvH ⟨0, by decide⟩))) ∧
    (IsSIW_Strong (Step symViableCore EnvS) ∧
     ∃ h : CoreHom symViableCore symViableCore,
       h.fn ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
       h.fn ⟨1, by decide⟩ = ⟨0, by decide⟩ ∧
       (∀ x, h.fn (h.fn x) = x) ∧
       (∀ x, EnvS (h.fn x) ↔ EnvS x)) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨_, _, he2, he0, _⟩; rw [he2] at he0; exact absurd he0 (by decide)
  · exact ⟨⟨2, by decide⟩, ⟨0, by decide⟩, Or.inr rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨_, _, _, _, _, ⟨h01, _⟩ | ⟨h02, _⟩⟩
    · exact absurd h01 (by decide)
    · exact absurd h02 (by decide)
  · refine ⟨fun x => x.val = 1 ∨ x.val = 2, ?_, ?_, ?_⟩
    · intro x hx
      rcases hx with hx1 | hx2
      · exact ⟨⟨2, by decide⟩, ⟨⟨0, by decide⟩, Or.inr rfl, rfl, Or.inl ⟨hx1, rfl⟩⟩, Or.inr rfl⟩
      · exact ⟨⟨1, by decide⟩, ⟨⟨0, by decide⟩, Or.inr rfl, rfl, Or.inr ⟨hx2, rfl⟩⟩, Or.inl rfl⟩
    · refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, Or.inl rfl, Or.inr rfl,
        ⟨⟨0, by decide⟩, Or.inr rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨_, _, _, ⟨h21, _⟩ | ⟨_, h21⟩⟩
      · exact absurd h21 (by decide)
      · exact absurd h21 (by decide)
    · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, Or.inl rfl, Or.inr rfl, by decide,
        ⟨⟨0, by decide⟩, Or.inr rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro x _
      cases x with
      | mk xv hxv =>
        match xv with
        | 0 =>
          exact ⟨⟨1, by decide⟩,
            ⟨⟨0, by decide⟩, trivial, fun h => by cases congrArg Fin.val h⟩, trivial⟩
        | 1 =>
          exact ⟨⟨0, by decide⟩,
            ⟨⟨0, by decide⟩, trivial, fun h => by cases congrArg Fin.val h⟩, trivial⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial,
        ⟨⟨0, by decide⟩, trivial, fun h => by cases congrArg Fin.val h⟩, ?_⟩
      rintro ⟨_, _, hNe⟩; exact hNe rfl
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, ?_,
        ⟨⟨0, by decide⟩, trivial, ?_⟩⟩
      · intro h; cases congrArg Fin.val h
      · intro h; cases congrArg Fin.val h
  · refine ⟨⟨swapFin2, ?_⟩, rfl, rfl, ?_, fun _ => Iff.rfl⟩
    · intro a _ b hNe hSwap
      apply hNe
      cases a with
      | mk av hav =>
        cases b with
        | mk bv hbv =>
          match av, bv with
          | 0, 0 => rfl
          | 1, 1 => rfl
          | 0, 1 =>
            have hv : (1 : Nat) = 0 := congrArg Fin.val hSwap
            cases hv
          | 1, 0 =>
            have hv : (0 : Nat) = 1 := congrArg Fin.val hSwap
            cases hv
    · intro x
      cases x with
      | mk xv hxv =>
        match xv with
        | 0 => rfl
        | 1 => rfl

end GRF.RecursiveConstitutionAndInvariance
