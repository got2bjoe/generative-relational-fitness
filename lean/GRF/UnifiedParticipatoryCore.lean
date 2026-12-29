/-
  GRF/UnifiedParticipatoryCore.lean

  Unified Participatory Core — Deriving GRF's Foundational Ontology from ONE Single Primitive.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - GRF Foundational Research Charter (`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`)
    - John C. Baez & Blake S. Pollard (2017), *Rev. Math. Phys.* 29:1750028 (open-network black-boxing)
    - Wim Hordijk, Mike Steel & Peter Dittrich (2018), *New J. Phys.* 20:015011 (bootstrap barriers)
    - GRF Phases A2–C2, E2, F2, W+ (`FormalHardening`), `InvariantConstitution`,
      `UnifiedRelationalObstruction`, and `FoundationalOntologicalInvariants`

  Governing Design Invariant (Anti-Cheating Rule):
    All core GRF structures — consequential differentiation (`CtxEq`), participatory affordances
    (`Aff`), operative transitions (`Step`), derivative substance (`IsDerivative`), bootstrap
    barriers (`IsCompClosed`), contextual polarity, superadditive/subadditive novelty, clock-free
    endogenous constraint rewriting, local-to-global obstruction, hitting cuts, interior
    black-box vulnerability, cross-substrate transfer (`CoreHom`), and proof-relevant derivation
    trees (`GenTree`) — are derived strictly from ONE single primitive structure:

        `structure ParticipatoryCore (P : Type) where comp : P → P → P → Prop`

    Zero extra fields, zero `hasForm : Bool`, zero `Orientation` enum, zero external `Nat` clock,
    and zero separate `Rule` field.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening

namespace GRF.UnifiedParticipatoryCore

open GRF.FormalHardening

/-! ### Single Primitive & Purely Derived Structures -/

/-- The single primitive structure of the Unified Participatory Core:
    a ternary compositional participation relation `comp a b c` ("`a` and `b` participate
    together to constitute/realize `c`"). Zero extra fields. -/
structure ParticipatoryCore (P : Type) where
  comp : P → P → P → Prop

/-- Contextual indistinguishability (consequential differentiation derived from `comp`). -/
def CtxEq {P : Type} (C : ParticipatoryCore P) (x y : P) : Prop :=
  ∀ e z : P, (C.comp x e z ↔ C.comp y e z) ∧ (C.comp e x z ↔ C.comp e y z)

/-- Participatory affordance: `x` can participate with partner `e` to yield some outcome. -/
def Aff {P : Type} (C : ParticipatoryCore P) (x e : P) : Prop :=
  ∃ y : P, C.comp x e y

/-- Operative transition step induced by an available environment of participating partners. -/
def Step {P : Type} (C : ParticipatoryCore P) (Env : P → Prop) (x y : P) : Prop :=
  ∃ e : P, Env e ∧ C.comp x e y

/-- Adjoin a newly constituted participant `d` to an available environment. -/
def addEnv {P : Type} (Env : P → Prop) (d : P) (x : P) : Prop :=
  Env x ∨ x = d

/-- Inductive compositional generation closure from initial base determinations. -/
inductive Gen {P : Type} (C : ParticipatoryCore P) (Base : P → Prop) : P → Prop where
  | base {x : P} : Base x → Gen C Base x
  | step {a b c : P} : Gen C Base a → Gen C Base b → C.comp a b c → Gen C Base c

/-- Derivative substance: not in `Base`, yet constituted through compositional participation. -/
def IsDerivative {P : Type} (C : ParticipatoryCore P) (Base : P → Prop) (x : P) : Prop :=
  ¬ Base x ∧ Gen C Base x

/-- Compositionally closed subset above `Base` (dual of a bootstrap barrier). -/
def IsCompClosed {P : Type} (C : ParticipatoryCore P) (Base A : P → Prop) : Prop :=
  (∀ x, Base x → A x) ∧ (∀ a b c, A a → A b → C.comp a b c → A c)

/-- Surgical removal of a cut predicate `Cut` from a participatory core. -/
def compWithout {P : Type} (Cut : P → Prop) (C : ParticipatoryCore P) : ParticipatoryCore P where
  comp a b c := C.comp a b c ∧ ¬ Cut a ∧ ¬ Cut b ∧ ¬ Cut c

/-- Generation surviving surgical removal of `Cut`. -/
def GenWithout {P : Type} (Cut : P → Prop) (C : ParticipatoryCore P) (Base : P → Prop) (x : P) : Prop :=
  Gen (compWithout Cut C) (fun u => Base u ∧ ¬ Cut u) x

/-- Compositional generation depth of the fixed `comp` (no external rule-switching clock). -/
def GenStep {P : Type} (C : ParticipatoryCore P) (Base : P → Prop) : Nat → P → Prop
  | 0, x => Base x
  | n + 1, x =>
    GenStep C Base n x ∨ ∃ a b, GenStep C Base n a ∧ GenStep C Base n b ∧ C.comp a b x

/-- Proof-relevant derivation tree retaining full compositional provenance (`Type`). -/
inductive GenTree {P : Type} (C : ParticipatoryCore P) (Base : P → Prop) : P → Type where
  | base {x : P} : Base x → GenTree C Base x
  | step {a b c : P} : GenTree C Base a → GenTree C Base b → C.comp a b c → GenTree C Base c

/-- Whether node `u` is used anywhere inside a derivation tree `tr`. -/
def UsesNode {P : Type} {C : ParticipatoryCore P} {Base : P → Prop} :
    {x : P} → GenTree C Base x → P → Prop
  | x, .base _, u => u = x
  | c, .step ta tb _, u => u = c ∨ UsesNode ta u ∨ UsesNode tb u

/-- Structure-preserving morphism between two participatory cores. -/
structure CoreHom {P1 P2 : Type} (C1 : ParticipatoryCore P1) (C2 : ParticipatoryCore P2) where
  fn   : P1 → P2
  pres : ∀ a b c, C1.comp a b c → C2.comp (fn a) (fn b) (fn c)

/-! ### Part 1: Differentiation, Bootstrap Barrier & Derivative Substance (Theorems 1–4) -/

/-- Theorem 1 (Differentiation & Unselective Collapse, Arbitrary `{P : Type}`):
    `CtxEq C` is an equivalence relation on any `ParticipatoryCore P`, and if `comp` is
    completely unselective (`∀ a b c, C.comp a b c`), all consequential differentiation collapses. -/
theorem ctxEq_equiv_and_unselective_collapse {P : Type} (C : ParticipatoryCore P) :
    (∀ x, CtxEq C x x) ∧
    (∀ x y, CtxEq C x y → CtxEq C y x) ∧
    (∀ x y z, CtxEq C x y → CtxEq C y z → CtxEq C x z) ∧
    ((∀ a b c, C.comp a b c) → ∀ x y, CtxEq C x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ _
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro x y hxy e z
    exact ⟨(hxy e z).1.symm, (hxy e z).2.symm⟩
  · intro x y z hxy hyz e w
    exact ⟨(hxy e w).1.trans (hyz e w).1, (hxy e w).2.trans (hyz e w).2⟩
  · intro hAll x y e z
    exact ⟨⟨fun _ => hAll y e z, fun _ => hAll x e z⟩,
           ⟨fun _ => hAll e y z, fun _ => hAll e x z⟩⟩

/-- Theorem 2 (Universal Bootstrap Barrier From `comp` Alone, Arbitrary `{P : Type}`):
    `x` is unreachable from `Base` iff some compositionally closed set above `Base` excludes `x`. -/
theorem comp_bootstrap_barrier_iff {P : Type} (C : ParticipatoryCore P) (Base : P → Prop) (x : P) :
    ¬ Gen C Base x ↔ ∃ A : P → Prop, IsCompClosed C Base A ∧ ¬ A x := by
  constructor
  · intro hNot
    refine ⟨Gen C Base, ⟨fun u hu => Gen.base hu, ?_⟩, hNot⟩
    intro a b c ha hb hab
    exact Gen.step ha hb hab
  · rintro ⟨A, ⟨hBase, hStep⟩, hNotA⟩ hGen
    have hAll : ∀ u, Gen C Base u → A u := by
      intro u hu
      induction hu with
      | base hb => exact hBase _ hb
      | step _ _ hab iha ihb => exact hStep _ _ _ iha ihb hab
    exact hNotA (hAll x hGen)

/-- Concrete core on `Fin 4`: `Base = {0, 1}`; `0 + 1 ⇝ 2` (derivative); `2 + 1 ⇝ 3`. -/
def derivCore : ParticipatoryCore (Fin 4) where
  comp a b c :=
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 2) ∨
    (a.val = 2 ∧ b.val = 1 ∧ c.val = 3)

/-- Theorem 3 (Derivative Substance Indispensability Without Primordial Need):
    Element `2` is genuinely derivative (`¬ Base 2 ∧ Gen 2`), enables higher-order
    constitution of `3`, and surgically removing `2` eliminates ALL generation of `3`. -/
theorem derivative_substance_indispensable_without_primordial_need :
    let Base : Fin 4 → Prop := fun x => x.val < 2
    IsDerivative derivCore Base ⟨2, by decide⟩ ∧
    Gen derivCore Base ⟨3, by decide⟩ ∧
    ¬ GenWithout (fun x => x.val = 2) derivCore Base ⟨3, by decide⟩ := by
  have hBase0 : Gen derivCore (fun x => x.val < 2) ⟨0, by decide⟩ := Gen.base (Nat.zero_lt_succ 1)
  have hBase1 : Gen derivCore (fun x => x.val < 2) ⟨1, by decide⟩ := Gen.base (Nat.lt_succ_self 1)
  have hGen2 : Gen derivCore (fun x => x.val < 2) ⟨2, by decide⟩ :=
    Gen.step hBase0 hBase1 (Or.inl ⟨rfl, rfl, rfl⟩)
  have hGen3 : Gen derivCore (fun x => x.val < 2) ⟨3, by decide⟩ :=
    Gen.step hGen2 hBase1 (Or.inr ⟨rfl, rfl, rfl⟩)
  refine ⟨⟨fun h => Nat.not_succ_le_self 1 (Nat.le_of_lt_succ h), hGen2⟩, hGen3, ?_⟩
  intro hWithout
  have hNo3 : ∀ u : Fin 4, GenWithout (fun x => x.val = 2) derivCore (fun x => x.val < 2) u → u.val ≠ 3 := by
    intro u hu
    induction hu with
    | base hb =>
      intro h3
      have hlt : _ < 2 := hb.1
      rw [h3] at hlt
      exact Nat.not_succ_le_self 1 (Nat.le_of_lt_succ (Nat.lt_of_succ_lt hlt))
    | step _ _ hab _ _ =>
      rcases hab with ⟨⟨_, _, hc2⟩ | ⟨ha2, _, _⟩, hna, _, _⟩
      · intro h3; rw [hc2] at h3; cases h3
      · exact absurd ha2 hna
  exact hNo3 ⟨3, by decide⟩ hWithout rfl

/-- Ordered dead-end core on `Fin 3` (`0 → 1 → 2` with partner `0`). -/
def deadEndCore : ParticipatoryCore (Fin 3) where
  comp a e b :=
    e.val = 0 ∧ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2))

/-- Selective viable toggle core on `Fin 2` (`0 ↔ 1` with partner `0`). -/
def viableCore : ParticipatoryCore (Fin 2) where
  comp a e b :=
    e.val = 0 ∧ a ≠ b

/-- Theorem 4 (Intelligence Ordering Separated From Wisdom Inside `ParticipatoryCore`):
    A deterministic selector consistent with `deadEndCore` produces an ordered chain that
    fails `IsSIW_Strong`, whereas selective `viableCore` satisfies `IsSIW_Strong`. -/
theorem intelligence_ordering_separated_from_wisdom_in_core :
    let Env3 : Fin 3 → Prop := fun x => x.val = 0
    let Env2 : Fin 2 → Prop := fun x => x.val = 0
    let sel : Fin 3 → Fin 3 → Option (Fin 3) := fun a _ =>
      if a.val = 0 then some ⟨1, by decide⟩ else if a.val = 1 then some ⟨2, by decide⟩ else none
    (∀ a e b, sel a e = some b → Env3 e → deadEndCore.comp a e b) ∧
    ¬ IsSIW_Strong (Step deadEndCore Env3) ∧
    IsSIW_Strong (Step viableCore Env2) := by
  have hSink : ¬ ∃ y : Fin 3, Step deadEndCore (fun x => x.val = 0) ⟨2, by decide⟩ y := by
    rintro ⟨_, _, _, _, ⟨h0, _⟩ | ⟨h1, _⟩⟩
    · cases h0
    · cases h1
  refine ⟨?_, ?_, ?_⟩
  · intro a e b hs he
    cases a with
    | mk av hav =>
      match av with
      | 0 =>
        have hb : b = ⟨1, by decide⟩ := by
          dsimp only at hs; exact (Option.some.inj hs).symm
        subst hb
        exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
      | 1 =>
        have hb : b = ⟨2, by decide⟩ := by
          dsimp only at hs; exact (Option.some.inj hs).symm
        subst hb
        exact ⟨he, Or.inr ⟨rfl, rfl⟩⟩
      | 2 =>
        dsimp only at hs; cases hs
  · rintro ⟨Core, hCont, _, ⟨x, y, hx, _, _, _, _, _, hxy⟩⟩
    have hyC : Core y := by
      obtain ⟨z, ⟨_, _, _, hxz⟩, hzC⟩ := hCont x hx
      have hyz : y = z := by
        rcases hxy with ⟨hx0, hy1⟩ | ⟨hx1, hy2⟩
        · rcases hxz with ⟨_, hz1⟩ | ⟨hx1', _⟩
          · exact Fin.ext (hy1.trans hz1.symm)
          · exact absurd (hx0.symm.trans hx1') (by decide)
        · rcases hxz with ⟨hx0', _⟩ | ⟨_, hz2⟩
          · exact absurd (hx1.symm.trans hx0') (by decide)
          · exact Fin.ext (hy2.trans hz2.symm)
      rw [hyz]; exact hzC
    rcases hxy with ⟨_, hy1⟩ | ⟨_, hy2⟩
    · have hyEq : y = ⟨1, by decide⟩ := Fin.ext hy1
      rw [hyEq] at hyC
      obtain ⟨z, ⟨_, _, _, h1z⟩, hzC⟩ := hCont ⟨1, by decide⟩ hyC
      have hz2 : z = ⟨2, by decide⟩ := by
        dsimp only [deadEndCore] at h1z
        rcases h1z with ⟨h0, _⟩ | ⟨_, hz⟩
        · exact absurd h0 (by decide)
        · exact Fin.ext hz
      rw [hz2] at hzC
      obtain ⟨w, h2w, _⟩ := hCont ⟨2, by decide⟩ hzC
      exact hSink ⟨w, h2w⟩
    · have hyEq : y = ⟨2, by decide⟩ := Fin.ext hy2
      rw [hyEq] at hyC
      obtain ⟨w, h2w, _⟩ := hCont ⟨2, by decide⟩ hyC
      exact hSink ⟨w, h2w⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro x _
      cases x with
      | mk xv hxv =>
        match xv with
        | 0 => exact ⟨⟨1, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, fun h => by cases congrArg Fin.val h⟩, trivial⟩
        | 1 => exact ⟨⟨0, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, fun h => by cases congrArg Fin.val h⟩, trivial⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial,
        ⟨⟨0, by decide⟩, rfl, rfl, by decide⟩, ?_⟩
      rintro ⟨_, _, _, hNe⟩
      exact hNe rfl
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, by decide,
        ⟨⟨0, by decide⟩, rfl, rfl, by decide⟩⟩

/-! ### Part 2: Contextual Polarity, Novelty & Clock-Free Endogenous Rewriting (Theorems 5–9) -/

/-- Single core exhibiting dual contextual polarity of unmutated element `d = 2`:
    - With `e = 1` alone (`Env₁`), `0` only self-loops (`0 → 0`, fails `IsSIW_Strong`).
    - Adding `d = 2` to `Env₁` enables `0 ↔ 1` (`IsSIW_Strong`).
    - Under `Env₂ := {2}`, `d = 2` also admits `1 → 3` into dead-end trap `3`. -/
def polarityCore : ParticipatoryCore (Fin 4) where
  comp a e b :=
    (a.val = 0 ∧ e.val = 1 ∧ b.val = 0) ∨
    (a.val = 0 ∧ e.val = 2 ∧ b.val = 1) ∨
    (a.val = 1 ∧ e.val = 2 ∧ b.val = 0) ∨
    (a.val = 1 ∧ e.val = 2 ∧ b.val = 3)

/-- Theorem 5 (Derived E2 Contextual Polarity & Generative Innocence From `comp` Alone):
    One unmutated element `d = 2` enables `IsSIW_Strong` when adjoined to `Env₁` AND
    participates in a dead-end trap transition `1 → 3` under `Env₂`. -/
theorem endogenous_contextual_polarity_and_generative_innocence :
    let Env1 : Fin 4 → Prop := fun x => x.val = 1
    let Env2 : Fin 4 → Prop := fun x => x.val = 2
    let d : Fin 4 := ⟨2, by decide⟩
    let trap : Fin 4 := ⟨3, by decide⟩
    ¬ IsSIW_Strong (Step polarityCore Env1) ∧
    IsSIW_Strong (Step polarityCore (addEnv Env1 d)) ∧
    (polarityCore.comp ⟨1, by decide⟩ d trap ∧ ¬ ∃ e y, Env2 e ∧ polarityCore.comp trap e y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, _, ⟨x, y, _, _, hNe, e, he1, hcomp⟩⟩
    rcases hcomp with ⟨hx0, _, hy0⟩ | ⟨_, he2, _⟩ | ⟨_, he2, _⟩ | ⟨_, he2, _⟩
    · exact hNe (Fin.ext (hx0.trans hy0.symm))
    · rw [he1] at he2; cases he2
    · rw [he1] at he2; cases he2
    · rw [he1] at he2; cases he2
  · refine ⟨fun x => x.val = 0 ∨ x.val = 1, ?_, ?_, ?_⟩
    · intro x hx
      rcases hx with hx0 | hx1
      · refine ⟨⟨1, by decide⟩, ⟨⟨2, by decide⟩, Or.inr rfl, ?_⟩, Or.inr rfl⟩
        exact Or.inr (Or.inl ⟨hx0, rfl, rfl⟩)
      · refine ⟨⟨0, by decide⟩, ⟨⟨2, by decide⟩, Or.inr rfl, ?_⟩, Or.inl rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨hx1, rfl, rfl⟩))
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
        ⟨⟨2, by decide⟩, Or.inr rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, ?_⟩
      rintro ⟨_, _, hcomp⟩
      rcases hcomp with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h0⟩ | ⟨_, _, h3⟩
      · cases h1
      · cases h1
      · cases h0
      · cases h3
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl, by decide,
        ⟨⟨2, by decide⟩, Or.inr rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  · rintro ⟨_, _, _, hcomp⟩
    dsimp only [polarityCore] at hcomp
    rcases hcomp with ⟨h3, _, _⟩ | ⟨h3, _, _⟩ | ⟨h3, _, _⟩ | ⟨h3, _, _⟩
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)

/-- Core on `Fin 5` where composing `0 + 1 ⇝ 2` simultaneously creates a brand-new
    affordance with `eNew = 3` and forbids the shared old partner `eOld = 4`. -/
def noveltyCore : ParticipatoryCore (Fin 5) where
  comp a b c :=
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 2) ∨
    (a.val = 2 ∧ b.val = 3 ∧ c.val = 2) ∨
    (a.val = 0 ∧ b.val = 4 ∧ c.val = 0) ∨
    (a.val = 1 ∧ b.val = 4 ∧ c.val = 1)

/-- Theorem 6 (Simultaneous Superadditive Affordance & Subadditive Constraint Emergence):
    Inside one `ParticipatoryCore`, `0 + 1 ⇝ 2` creates a brand-new affordance with `3`
    while simultaneously forbidding the old partner `4` shared by both `0` and `1`. -/
theorem compositional_superadditive_and_subadditive_novelty :
    let a : Fin 5 := ⟨0, by decide⟩
    let b : Fin 5 := ⟨1, by decide⟩
    let c : Fin 5 := ⟨2, by decide⟩
    let eNew : Fin 5 := ⟨3, by decide⟩
    let eOld : Fin 5 := ⟨4, by decide⟩
    noveltyCore.comp a b c ∧
    (¬ Aff noveltyCore a eNew ∧ ¬ Aff noveltyCore b eNew ∧ Aff noveltyCore c eNew) ∧
    (Aff noveltyCore a eOld ∧ Aff noveltyCore b eOld ∧ ¬ Aff noveltyCore c eOld) := by
  refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, h⟩
    rcases h with ⟨_, h1, _⟩ | ⟨h2, _, _⟩ | ⟨_, h4, _⟩ | ⟨h1, _, _⟩
    · cases h1
    · cases h2
    · cases h4
    · cases h1
  · rintro ⟨_, h⟩
    rcases h with ⟨h0, _, _⟩ | ⟨h2, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, h4, _⟩
    · cases h0
    · cases h2
    · cases h0
    · cases h4
  · exact ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · exact ⟨⟨0, by decide⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
  · exact ⟨⟨1, by decide⟩, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
  · rintro ⟨_, h⟩
    rcases h with ⟨h0, _, _⟩ | ⟨_, h3, _⟩ | ⟨h0, _, _⟩ | ⟨h1, _, _⟩
    · cases h0
    · cases h3
    · cases h0
    · cases h1

/-- Riverbed core on `Fin 4`: `Base = {0, 1}`; `0 + 1 ⇝ 2` (derivative channel),
    and `1 + 2 ⇝ 3` (new transition enabled only once derivative `2` enters the environment). -/
def riverbedCore : ParticipatoryCore (Fin 4) where
  comp a b c :=
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 2) ∨
    (a.val = 1 ∧ b.val = 2 ∧ c.val = 3)

/-- Theorem 7 (Endogenous Riverbed — Derivative Substance Rewrites Operative Law, No Clock):
    Starting from `Base = {0, 1}`, transition `1 → 3` is strictly inadmissible (`¬ Step`).
    Yet `0 + 1 ⇝ 2` constitutes derivative substance `2`, and adjoining `2` to `Base`
    endogenously unlocks `Step 1 3` — with no external clock or separate rule field. -/
theorem endogenous_riverbed_rewrites_operative_law_without_clock :
    let Base : Fin 4 → Prop := fun x => x.val < 2
    let d : Fin 4 := ⟨2, by decide⟩
    ¬ Step riverbedCore Base ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
    riverbedCore.comp ⟨0, by decide⟩ ⟨1, by decide⟩ d ∧
    Step riverbedCore (addEnv Base d) ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
    IsDerivative riverbedCore Base d := by
  have hB0 : Gen riverbedCore (fun x => x.val < 2) ⟨0, by decide⟩ := Gen.base (Nat.zero_lt_succ 1)
  have hB1 : Gen riverbedCore (fun x => x.val < 2) ⟨1, by decide⟩ := Gen.base (Nat.lt_succ_self 1)
  have hG2 : Gen riverbedCore (fun x => x.val < 2) ⟨2, by decide⟩ :=
    Gen.step hB0 hB1 (Or.inl ⟨rfl, rfl, rfl⟩)
  refine ⟨?_, Or.inl ⟨rfl, rfl, rfl⟩, ?_, ⟨fun h => Nat.not_succ_le_self 1 (Nat.le_of_lt_succ h), hG2⟩⟩
  · rintro ⟨e, heBase, hcomp⟩
    rcases hcomp with ⟨h10, _, _⟩ | ⟨_, he2, _⟩
    · cases h10
    · have hlt : e.val < 2 := heBase
      rw [he2] at hlt
      exact Nat.not_succ_le_self 1 (Nat.le_of_lt_succ hlt)
  · exact ⟨⟨2, by decide⟩, Or.inr rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩

/-- Unbounded endogenous core on `Nat`: participating with self yields successor `a + 1`. -/
def unboundedCore : ParticipatoryCore Nat where
  comp a b c := a = b ∧ c = a + 1

private theorem genStep_unbounded_iff (n x : Nat) :
    GenStep unboundedCore (fun u => u = 0) n x ↔ x ≤ n := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro h; change x = 0 at h; exact h ▸ Nat.le_refl 0
    · intro h; exact Nat.eq_zero_of_le_zero h
  | succ k ih =>
    constructor
    · rintro (hPrev | ⟨a, b, ha, hb, hab, hxc⟩)
      · exact Nat.le_succ_of_le ((ih x).mp hPrev)
      · have hleA : a ≤ k := (ih a).mp ha
        rw [hxc]
        exact Nat.succ_le_succ hleA
    · intro hx
      cases hx with
      | refl =>
        right
        exact ⟨k, k, (ih k).mpr (Nat.le_refl k), (ih k).mpr (Nat.le_refl k), rfl, rfl⟩
      | step hle =>
        left
        exact (ih x).mpr hle

/-- Theorem 8 (Unbounded Endogenous Novelty Escapes Every Finite Rule Envelope):
    At every depth `n`, transition `n + 1 → n + 2` is strictly inadmissible under the
    `n`-step environment yet becomes admissible at depth `n + 1` purely through `comp`. -/
theorem unbounded_endogenous_novelty_escapes_finite_rule_envelope :
    (∀ n x, GenStep unboundedCore (fun u => u = 0) n x ↔ x ≤ n) ∧
    (∀ n, ¬ Step unboundedCore (GenStep unboundedCore (fun u => u = 0) n) (n + 1) (n + 2)) ∧
    (∀ n, Step unboundedCore (GenStep unboundedCore (fun u => u = 0) (n + 1)) (n + 1) (n + 2)) := by
  refine ⟨genStep_unbounded_iff, ?_, ?_⟩
  · intro n ⟨e, he, heq, _⟩
    have hle : e ≤ n := (genStep_unbounded_iff n e).mp he
    rw [← heq] at hle
    exact Nat.not_succ_le_self n hle
  · intro n
    exact ⟨n + 1, (genStep_unbounded_iff (n + 1) (n + 1)).mpr (Nat.le_refl (n + 1)), rfl, rfl⟩

/-- Core where constituted derivative `d = 1` enables a self-locking trap `1 → 1`. -/
def selfLockCore : ParticipatoryCore (Fin 2) where
  comp a e b :=
    a.val = 1 ∧ e.val = 1 ∧ b.val = 1

/-- Theorem 9 (Honest Pathology — Endogenous Constitution Can Self-Lock):
    Even when a derivative environment `Env := {1}` enables an active transition `1 → 1`,
    it fails `IsSIW_Strong` (endogenous novelty does not guarantee wisdom). -/
theorem endogenous_composition_can_self_lock_pathology :
    Step selfLockCore (fun x => x.val = 1) ⟨1, by decide⟩ ⟨1, by decide⟩ ∧
    ¬ IsSIW_Strong (Step selfLockCore (fun x => x.val = 1)) := by
  refine ⟨⟨⟨1, by decide⟩, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, _, ⟨x, y, _, _, hNe, _, _, hx1, _, hy1⟩⟩
  exact hNe (Fin.ext (hx1.trans hy1.symm))

/-! ### Part 3: Local-to-Global Obstruction, Black-Box Vulnerability, Transfer & Provenance (Theorems 10–14) -/

/-- Core on `Fin 3` encoding an ambivalent local-to-global obstruction inside `comp`:
    context `0` fits global element `0`; context `1` fits global element `1`; no element fits both. -/
def obstructCore : ParticipatoryCore (Fin 3) where
  comp g ctx y :=
    y.val = 2 ∧ ((g.val = 0 ∧ ctx.val = 0) ∨ (g.val = 1 ∧ ctx.val = 1))

/-- Theorem 10 (Local-to-Global Obstruction Derived From `comp` Alone):
    Every individual context `ctx i` (`i ∈ {0, 1}`) admits a compatible partner, yet NO
    single global element `g` fits both contexts simultaneously. -/
theorem local_to_global_obstruction_derived_from_comp :
    let ctx : Fin 2 → Fin 3 := fun i => ⟨i.val, by omega⟩
    (∀ i : Fin 2, ∃ g y : Fin 3, obstructCore.comp g (ctx i) y) ∧
    (¬ ∃ g : Fin 3, ∀ i : Fin 2, ∃ y : Fin 3, obstructCore.comp g (ctx i) y) := by
  refine ⟨?_, ?_⟩
  · intro i
    cases i with
    | mk iv hiv =>
      match iv with
      | 0 => exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
      | 1 => exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨g, hg⟩
    obtain ⟨_, _, h0⟩ := hg ⟨0, by decide⟩
    obtain ⟨_, _, h1⟩ := hg ⟨1, by decide⟩
    rcases h0 with ⟨hg0, _⟩ | ⟨_, h10⟩
    · rcases h1 with ⟨_, h01⟩ | ⟨hg1, _⟩
      · cases h01
      · rw [hg0] at hg1; cases hg1
    · cases h10

/-- Theorem 11 (Universal Hitting-Cut Elimination Over Proof-Relevant `GenTree`, Arbitrary `{P : Type}`):
    If `Cut` intersects every derivation tree constituting `t`, then zero `Cut`-free
    derivation trees for `t` exist. -/
theorem hitting_cut_eliminates_all_derivation_trees {P : Type}
    (C : ParticipatoryCore P) (Base : P → Prop) (t : P) (Cut : P → Prop)
    (hHits : ∀ tr : GenTree C Base t, ∃ u, UsesNode tr u ∧ Cut u) :
    ¬ ∃ tr : GenTree C Base t, ∀ u, UsesNode tr u → ¬ Cut u := by
  rintro ⟨tr, hAvoid⟩
  obtain ⟨u, huUse, huCut⟩ := hHits tr
  exact hAvoid u huUse huCut

/-- Fragile core on `Fin 5`: `Base = {0, 1}`, external target `Ext = {4}`.
    Only path: `0 + 1 ⇝ 2` then `2 + 1 ⇝ 4` (single interior bottleneck `2`). -/
def coreFragile : ParticipatoryCore (Fin 5) where
  comp a b c :=
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 2) ∨
    (a.val = 2 ∧ b.val = 1 ∧ c.val = 4)

/-- Redundant core on `Fin 5`: identical `Base = {0, 1}` and `Ext = {4}`, adding backup
    path `0 + 1 ⇝ 3` then `3 + 1 ⇝ 4`. -/
def coreRedundant : ParticipatoryCore (Fin 5) where
  comp a b c :=
    coreFragile.comp a b c ∨
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 3) ∨
    (a.val = 3 ∧ b.val = 1 ∧ c.val = 4)

/-- Theorem 12 (Identical External Behavior, Divergent Interior Perturbation — Baez–Pollard Rival):
    `coreFragile` and `coreRedundant` share identical `Base = {0, 1}` and identical external
    reachability on `Ext = {4}`, yet surgically removing interior derivative node `2`
    leaves `coreRedundant` reaching `4` while `coreFragile` collapses completely. -/
theorem identical_external_behavior_divergent_interior_perturbation :
    let Base : Fin 5 → Prop := fun x => x.val < 2
    let Ext  : Fin 5 → Prop := fun x => x.val = 4
    let Cut2 : Fin 5 → Prop := fun x => x.val = 2
    (∀ t : Fin 5, Ext t → (Gen coreFragile Base t ↔ Gen coreRedundant Base t)) ∧
    GenWithout Cut2 coreRedundant Base ⟨4, by decide⟩ ∧
    ¬ GenWithout Cut2 coreFragile Base ⟨4, by decide⟩ := by
  have hB0 : Gen coreFragile (fun x => x.val < 2) ⟨0, by decide⟩ := Gen.base (Nat.zero_lt_succ 1)
  have hB1 : Gen coreFragile (fun x => x.val < 2) ⟨1, by decide⟩ := Gen.base (Nat.lt_succ_self 1)
  have hF2 : Gen coreFragile (fun x => x.val < 2) ⟨2, by decide⟩ :=
    Gen.step hB0 hB1 (Or.inl ⟨rfl, rfl, rfl⟩)
  have hF4 : Gen coreFragile (fun x => x.val < 2) ⟨4, by decide⟩ :=
    Gen.step hF2 hB1 (Or.inr ⟨rfl, rfl, rfl⟩)
  have hRB0 : Gen coreRedundant (fun x => x.val < 2) ⟨0, by decide⟩ := Gen.base (Nat.zero_lt_succ 1)
  have hRB1 : Gen coreRedundant (fun x => x.val < 2) ⟨1, by decide⟩ := Gen.base (Nat.lt_succ_self 1)
  have hR2 : Gen coreRedundant (fun x => x.val < 2) ⟨2, by decide⟩ :=
    Gen.step hRB0 hRB1 (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))
  have hR4 : Gen coreRedundant (fun x => x.val < 2) ⟨4, by decide⟩ :=
    Gen.step hR2 hRB1 (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩))
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have ht4 : t = ⟨4, by decide⟩ := Fin.ext ht
    subst ht4
    exact ⟨fun _ => hR4, fun _ => hF4⟩
  · have hW0 : GenWithout (fun x => x.val = 2) coreRedundant (fun x => x.val < 2) ⟨0, by decide⟩ :=
      Gen.base ⟨Nat.zero_lt_succ 1, by decide⟩
    have hW1 : GenWithout (fun x => x.val = 2) coreRedundant (fun x => x.val < 2) ⟨1, by decide⟩ :=
      Gen.base ⟨Nat.lt_succ_self 1, by decide⟩
    have hW3 : GenWithout (fun x => x.val = 2) coreRedundant (fun x => x.val < 2) ⟨3, by decide⟩ :=
      Gen.step hW0 hW1 ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by decide, by decide, by decide⟩
    exact Gen.step hW3 hW1 ⟨Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), by decide, by decide, by decide⟩
  · intro hW4
    have hNo4 : ∀ u : Fin 5,
        GenWithout (fun x => x.val = 2) coreFragile (fun x => x.val < 2) u → u.val ≠ 4 := by
      intro u hu
      induction hu with
      | base hb =>
        intro h4
        have hlt : _ < 2 := hb.1
        rw [h4] at hlt
        exact Nat.not_succ_le_self 1 (Nat.le_of_lt_succ (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hlt)))
      | step _ _ hab _ _ =>
        rcases hab with ⟨⟨_, _, hc2⟩ | ⟨ha2, _, _⟩, hna, _, _⟩
        · intro h4; rw [hc2] at h4; cases h4
        · exact absurd ha2 hna
    exact hNo4 ⟨4, by decide⟩ hW4 rfl

private theorem no_inj_fin4_to_fin3 : ¬ ∃ f : Fin 4 → Fin 3, ∀ x y, f x = f y → x = y := by
  rintro ⟨f, hInj⟩
  have c0 := (f ⟨0, by decide⟩).isLt
  have c1 := (f ⟨1, by decide⟩).isLt
  have c2 := (f ⟨2, by decide⟩).isLt
  have c3 := (f ⟨3, by decide⟩).isLt
  have ne01 : (f ⟨0, by decide⟩).val ≠ (f ⟨1, by decide⟩).val :=
    fun h => absurd (hInj ⟨0, by decide⟩ ⟨1, by decide⟩ (Fin.ext h)) (by decide)
  have ne02 : (f ⟨0, by decide⟩).val ≠ (f ⟨2, by decide⟩).val :=
    fun h => absurd (hInj ⟨0, by decide⟩ ⟨2, by decide⟩ (Fin.ext h)) (by decide)
  have ne03 : (f ⟨0, by decide⟩).val ≠ (f ⟨3, by decide⟩).val :=
    fun h => absurd (hInj ⟨0, by decide⟩ ⟨3, by decide⟩ (Fin.ext h)) (by decide)
  have ne12 : (f ⟨1, by decide⟩).val ≠ (f ⟨2, by decide⟩).val :=
    fun h => absurd (hInj ⟨1, by decide⟩ ⟨2, by decide⟩ (Fin.ext h)) (by decide)
  have ne13 : (f ⟨1, by decide⟩).val ≠ (f ⟨3, by decide⟩).val :=
    fun h => absurd (hInj ⟨1, by decide⟩ ⟨3, by decide⟩ (Fin.ext h)) (by decide)
  have ne23 : (f ⟨2, by decide⟩).val ≠ (f ⟨3, by decide⟩).val :=
    fun h => absurd (hInj ⟨2, by decide⟩ ⟨3, by decide⟩ (Fin.ext h)) (by decide)
  omega

/-- Theorem 13 (Cross-Substrate `CoreHom` Transfer Across Arbitrary & Non-Isomorphic Carriers):
    Every `CoreHom` universally preserves `Gen`; any step-reflecting, non-collapsing
    `CoreHom` preserves `IsSIW_Strong (Step C1 Env)`; and `Fin 4` cannot even be injected
    into `Fin 3`, confirming cross-substrate transfer without isomorphism. -/
theorem coreHom_transfers_generation_and_siw_across_non_isomorphic_substrates
    {P1 P2 : Type} {C1 : ParticipatoryCore P1} {C2 : ParticipatoryCore P2}
    (h : CoreHom C1 C2) (Base : P1 → Prop) (Env : P1 → Prop) :
    (∀ x, Gen C1 Base x → Gen C2 (fun y => ∃ u, Base u ∧ h.fn u = y) (h.fn x)) ∧
    ((∀ x y, Step C1 Env x y ↔ Step C2 (fun e2 => ∃ e1, Env e1 ∧ h.fn e1 = e2) (h.fn x) (h.fn y)) →
     (∀ x y, Step C1 Env x y → x ≠ y → h.fn x ≠ h.fn y) →
     IsSIW_Strong (Step C1 Env) →
     IsSIW_Strong (Step C2 (fun e2 => ∃ e1, Env e1 ∧ h.fn e1 = e2))) ∧
    (¬ ∃ f : Fin 4 → Fin 3, ∀ x y, f x = f y → x = y) := by
  refine ⟨?_, ?_, no_inj_fin4_to_fin3⟩
  · intro x hx
    induction hx with
    | base hb => exact Gen.base ⟨_, hb, rfl⟩
    | step _ _ hab iha ihb => exact Gen.step iha ihb (h.pres _ _ _ hab)
  · intro hRel hNonCol hSIW
    rcases hSIW with ⟨Core1, hCont, ⟨x1, x2, y, hx1, hx2, hR1, hNotR1⟩, ⟨xa, xb, hxa, hxb, hNe, hRab⟩⟩
    refine ⟨fun y2 => ∃ u, Core1 u ∧ h.fn u = y2, ?_, ?_, ?_⟩
    · rintro y2 ⟨u, huC, rfl⟩
      obtain ⟨v, hRuv, hvC⟩ := hCont u huC
      exact ⟨h.fn v, (hRel u v).mp hRuv, v, hvC, rfl⟩
    · exact ⟨h.fn x1, h.fn x2, h.fn y, ⟨x1, hx1, rfl⟩, ⟨x2, hx2, rfl⟩,
        (hRel x1 y).mp hR1, fun hR2 => hNotR1 ((hRel x2 y).mpr hR2)⟩
    · exact ⟨h.fn xa, h.fn xb, ⟨xa, hxa, rfl⟩, ⟨xb, hxb, rfl⟩,
        hNonCol xa xb hRab hNe, (hRel xa xb).mp hRab⟩

/-- Symmetric 3-element core admitting two distinct derivations of target `2`. -/
def twinCore : ParticipatoryCore (Fin 3) where
  comp a b c :=
    c.val = 2 ∧ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0))

/-- Theorem 14 (Proof-Relevant `GenTree` vs. Extensional `Prop` Collapse):
    Two distinct derivation trees `tr1 ≠ tr2 : GenTree twinCore Base 2` constitute the
    exact same extensional element `2`, while in `Prop` all proofs of `Gen twinCore Base 2`
    are definitionally indistinguishable — exposing why `C2_NON_EXTENSIONAL_COMPOSITION`
    remains open for purely extensional quotients lacking provenance. -/
theorem proof_relevant_genTree_vs_extensional_collapse :
    let Base : Fin 3 → Prop := fun x => x.val < 2
    (∃ tr1 tr2 : GenTree twinCore Base ⟨2, by decide⟩, tr1 ≠ tr2) ∧
    (∀ p1 p2 : Gen twinCore Base ⟨2, by decide⟩, p1 = p2) := by
  refine ⟨?_, fun _ _ => rfl⟩
  let b0 : GenTree twinCore (fun x => x.val < 2) ⟨0, by decide⟩ := GenTree.base (Nat.zero_lt_succ 1)
  let b1 : GenTree twinCore (fun x => x.val < 2) ⟨1, by decide⟩ := GenTree.base (Nat.lt_succ_self 1)
  exact ⟨GenTree.step b0 b1 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
         GenTree.step b1 b0 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩,
         fun h => by cases h⟩

end GRF.UnifiedParticipatoryCore
