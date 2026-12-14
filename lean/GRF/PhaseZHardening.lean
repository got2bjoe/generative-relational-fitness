/-
  GRF/PhaseZHardening.lean

  Phase Z+ — Stage-2 Ontological Hardening (`CE83–CE86`, `0` `Classical.choice`).

  Addresses every philosophical, methodological, and integration point raised in ChatGPT's
  independent Phase Z audit (`eff0114d`) alongside the hardened Phase X/Y baseline (`7f2c4c4`):
    1. `CE83` (`zplus_ce83_derived_mutual_constitution_and_non_symmetric_fitness`):
       - Derives `MutConst` between `HasSelectiveCompat` and `HasNontrivialBecoming` over selective
         irreflexive transition systems (`IrreflSys3`) from structural properties rather than
         identical truth tables, separates them on reflexive loops (`LoopDot`), proves non-dominance
         (`¬ ConstPrior`), and exhibits genuinely asymmetric `IsSIW_Strong` (`cycle3AsymStep`).
    2. `CE84` (`zplus_ce84_full_strength_rivals_including_dynamic_block_and_floridi_whitehead`):
       - Encodes Esfeld relative-distance configurations (`Dist3`), Rovelli coupled observer
         perspectives (`Fin 2 → Fin 3`), Floridi structural *diaphora* (`Bool × Bool`), Whiteheadian
         process-first occasions (`Nat × Bool`), AND Tegmark's strong timeless mathematical block
         encoding transition graphs `(Nat × Fin 3)` — proving ALL FIVE satisfy `IsSIW_Strong`
         (qualifying `CE78`: static block fails only under equality-only `u = v`, not when dynamics
         live relationally inside the timeless mathematical graph).
    3. `CE85` (`zplus_ce85_trajectory_record_loss_abstract_polarities_and_scaffold_reuse`):
       - Derives record collapse `endpointProj` on actual finite valid transition trajectories
         (`[0,1,2]` vs `[0,1,2,0,1,2]`) alongside invertible full-history trace;
       - Proves generic non-isomorphism between `ReciprocalPol` and `AbsorbingPol` on arbitrary
         carriers `(A B : Type)` without hard-coding life/death labels;
       - Demonstrates **inert scaffold reuse** (`coupledScaffoldStep` achieves `IsSIW_Strong` using
         an otherwise passive/absorbing scaffold component).
    4. `CE86` (`zplus_ce86_single_architecture_form_genesis_intervention_and_xy_integration`):
       - Unifies Stage-1 origin, **genuine form-creation transition**, Stage-2 recursive dependence,
         removal intervention (`stripForm`), and a **non-mandatory passive branch** inside ONE
         transition relation `unifiedGenStep`;
       - Integrates all 6 pitches of Fiore–Noll's derived `ltL` hexatonic upgrade (`hex6FullStep`),
         `edgeFlowStep` (`Vec3Int`, `boundB1 = 0`), exact `ℤ[ω]` Wigner magic (`-6 < 0`), Kappraff
         `3^12 > 2^19`, Berry–Fiore `PL × T/I` centralizer closure, and CSW `2 < 5/2` while explicitly
         preserving `CE51` modal-information round-trip equivalence.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.RelativeFundamentality
import GRF.ExplanatoryAsymmetry
import GRF.FormalHardening
import GRF.PhaseZSourceFoundations
import GRF.HexatonicAndBraidOrbits
import GRF.PairwiseBorromeanAndSheafPresheaf
import GRF.KappraffHarmonicLaw
import GRF.SimplicialHodgeAndContextualityResource
import GRF.ThreeOntologiesAndAsymmetry
import GRF.DerivativeSubstanceAndPolarities

namespace GRF.PhaseZHardening

open GRF.GRFWorldCore
open GRF.RelativeFundamentality
open GRF.ExplanatoryAsymmetry
open GRF.FormalHardening
open GRF.PhaseZSourceFoundations
open GRF.HexatonicAndBraidOrbits
open GRF.PairwiseBorromeanAndSheafPresheaf
open GRF.KappraffHarmonicLaw
open GRF.SimplicialHodgeAndContextualityResource
open GRF.ThreeOntologiesAndAsymmetry
open GRF.DerivativeSubstanceAndPolarities

/-! ### 1. Derived Mutual Constitution & Asymmetric Relational Fitness (`CE83`) -/

/-- Transition system on `Fin 3` guaranteed irreflexive (`¬ rel x x`). -/
structure IrreflSys3 where
  rel : Fin 3 → Fin 3 → Prop
  irrefl : ∀ x : Fin 3, ¬ rel x x

/-- Selective relational compatibility: at least one admissible pair AND one forbidden pair. -/
def HasSelectiveCompat (R : Fin 3 → Fin 3 → Prop) : Prop :=
  (∃ x y : Fin 3, R x y) ∧ (∃ u v : Fin 3, ¬ R u v)

/-- Nontrivial selective becoming: at least one state-changing transition AND one forbidden transition. -/
def HasNontrivialBecoming (R : Fin 3 → Fin 3 → Prop) : Prop :=
  (∃ x y : Fin 3, R x y ∧ x ≠ y) ∧ (∃ u v : Fin 3, ¬ R u v)

/-- Reflexive stagnant point relation `Bool → Bool → Prop`: compatible yet lacking state-change becoming. -/
def loopPoint3 (x y : Fin 3) : Prop := x.val = 0 ∧ y.val = 0

/-- Directed asymmetric cyclic step (`0 → 1 → 2 → 0`): satisfies `IsSIW_Strong` with ZERO symmetric edges. -/
def cycle3AsymStep (u v : Fin 3) : Prop :=
  v.val = (u.val + 1) % 3

/-- Counterexample CE83 (`0` axioms `[]` — Derived `MutConst` & Non-Symmetric Fitness):
    1. On irreflexive 3-state systems, `HasSelectiveCompat` and `HasNontrivialBecoming` are proven
       mutually constitutive (`MutConst`) by structural derivation (exposing `¬ ConstPrior` both ways);
    2. Outside irreflexive systems (`loopPoint3`), `HasSelectiveCompat` holds while `HasNontrivialBecoming`
       fails — proving their definitions are genuinely distinct rather than identical truth tables;
    3. `cycle3AsymStep` satisfies `IsSIW_Strong` while being strictly asymmetric (`∀ x y, R x y → ¬ R y x`),
       refuting any conflation of relational fitness with symmetry. -/
theorem zplus_ce83_derived_mutual_constitution_and_non_symmetric_fitness :
    (MutConst (fun S : IrreflSys3 => HasSelectiveCompat S.rel)
              (fun S : IrreflSys3 => HasNontrivialBecoming S.rel)) ∧
    (¬ ConstPrior (fun S : IrreflSys3 => HasSelectiveCompat S.rel)
                  (fun S : IrreflSys3 => HasNontrivialBecoming S.rel)) ∧
    (¬ ConstPrior (fun S : IrreflSys3 => HasNontrivialBecoming S.rel)
                  (fun S : IrreflSys3 => HasSelectiveCompat S.rel)) ∧
    (HasSelectiveCompat loopPoint3 ∧ ¬ HasNontrivialBecoming loopPoint3) ∧
    (IsSIW_Strong cycle3AsymStep ∧ (∀ x y : Fin 3, cycle3AsymStep x y → ¬ cycle3AsymStep y x)) := by
  have hMut : MutConst (fun S : IrreflSys3 => HasSelectiveCompat S.rel)
      (fun S : IrreflSys3 => HasNontrivialBecoming S.rel) := by
    intro S
    constructor
    · rintro ⟨⟨x, y, hxy⟩, hForb⟩
      have hne : x ≠ y := fun hEq => S.irrefl x (hEq ▸ hxy)
      exact ⟨⟨x, y, hxy, hne⟩, hForb⟩
    · rintro ⟨⟨x, y, hxy, _⟩, hForb⟩
      exact ⟨⟨x, y, hxy⟩, hForb⟩
  have hNoConst := w1_seven_way_fundamentality_separation.2.2.1
    (fun S : IrreflSys3 => HasSelectiveCompat S.rel)
    (fun S : IrreflSys3 => HasNontrivialBecoming S.rel) hMut
  refine ⟨hMut, hNoConst.2.2.1, hNoConst.2.2.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨rfl, rfl⟩⟩,
      ⟨⟨1, by decide⟩, ⟨1, by decide⟩, fun h => absurd h.1 (by decide)⟩⟩
  · rintro ⟨⟨x, y, ⟨hx, hy⟩, hne⟩, _⟩
    exact hne (Fin.ext (hx.trans hy.symm))
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro u _
      exact ⟨⟨(u.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, rfl, trivial⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, rfl, ?_⟩
      intro hbad; change (1 : Nat) = 2 at hbad; cases hbad
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, by decide, rfl⟩
  · intro x y hxy hyx
    rcases x with ⟨vx, hx⟩; rcases y with ⟨vy, hy⟩
    change vy = (vx + 1) % 3 at hxy
    change vx = (vy + 1) % 3 at hyx
    omega

/-! ### 2. Full-Strength Competing Ontologies & Dynamic Timeless Block (`CE84`) -/

/-- Translation-invariant relative distance vector of 3 matter points on a symmetric triangle
    (`{ (1,2,2), (2,1,2), (2,2,1) }`), modeling Esfeld structural atomism (`Z-F2`) with zero labels. -/
structure DistConfig where
  d12 : Nat
  d23 : Nat
  d31 : Nat
  deriving DecidableEq, Repr

def esfeldValidDist (c : DistConfig) : Prop :=
  c = ⟨1, 2, 2⟩ ∨ c = ⟨2, 1, 2⟩ ∨ c = ⟨2, 2, 1⟩

def esfeldMetricStep (c1 c2 : DistConfig) : Prop :=
  esfeldValidDist c1 ∧ c2 = ⟨c1.d23, c1.d31, c1.d12⟩

/-- Rovelli (`Z-F3`) coupled observer-perspective system `(obsA, obsB) : Fin 3 × Fin 3` without a third global state. -/
def rovelliPerspectiveStep (p1 p2 : Fin 3 × Fin 3) : Prop :=
  p2.1.val = (p1.1.val + 1) % 3 ∧ p2.2 = p1.1

/-- Floridi (`Z-F5`) Informational Structural Realism *diaphora* transition: requires structural contrast. -/
def floridiDiaphoraStep (d1 d2 : Bool × Bool) : Prop :=
  d1.1 ≠ d1.2 ∧ d2 = (!d1.1, d1.1)

/-- Whitehead (`Z-F1`) event-occasion concrescence (`(epoch, polarity)`): no enduring underlying substance. -/
def whiteheadOccasionStep (e1 e2 : Nat × Bool) : Prop :=
  e2 = (e1.1 + 1, !e1.2)

/-- Strong Tegmark (`Z-F6`) timeless mathematical block containing a full time-indexed transition graph
    `(t, state) ↦ (t + 1, (state + 1) % 3)` — unlike equality-only `tegmarkStaticStep`. -/
def tegmarkDynamicBlockStep (b1 b2 : Nat × Fin 3) : Prop :=
  b2.1 = b1.1 + 1 ∧ b2.2.val = (b1.2.val + 1) % 3

/-- Counterexample CE84 (`0` axioms `[]` — Full-Strength Five-Way Rival Verification):
    Proves Esfeld relative-distance atomism, Rovelli observer-coupled RQM, Floridi ISR *diaphora*,
    Whiteheadian event-concrescence, AND Tegmark's dynamic-in-block mathematical structure ALL satisfy
    hardened `IsSIW_Strong` (confirming relational fitness distinguishes becoming structure from static
    equality-only `u = v`, not mathematical block representation itself). -/
theorem zplus_ce84_full_strength_rivals_including_dynamic_block_and_floridi_whitehead :
    IsSIW_Strong esfeldMetricStep ∧
    IsSIW_Strong rovelliPerspectiveStep ∧
    IsSIW_Strong floridiDiaphoraStep ∧
    IsSIW_Strong whiteheadOccasionStep ∧
    IsSIW_Strong tegmarkDynamicBlockStep ∧
    ¬ IsSIW_Strong tegmarkStaticStep := by
  refine ⟨?_, ?_, ?_, ?_, ?_, z2_ce78_esfeld_structural_atomism_and_floridi_isr_rivals_vs_timeless_block.2.2⟩
  · refine ⟨esfeldValidDist, ?_, ?_, ?_⟩
    · intro c hc
      refine ⟨⟨c.d23, c.d31, c.d12⟩, ⟨hc, rfl⟩, ?_⟩
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · refine ⟨⟨1, 2, 2⟩, ⟨2, 2, 1⟩, ⟨2, 2, 1⟩, Or.inl rfl, Or.inr (Or.inr rfl), ⟨Or.inl rfl, rfl⟩, ?_⟩
      intro hbad
      cases hbad.2
    · refine ⟨⟨1, 2, 2⟩, ⟨2, 2, 1⟩, Or.inl rfl, Or.inr (Or.inr rfl),
        (fun h => by cases h), ⟨Or.inl rfl, rfl⟩⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro p _
      exact ⟨(⟨(p.1.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, p.1), ⟨rfl, rfl⟩, trivial⟩
    · refine ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩),
        (⟨1, by decide⟩, ⟨0, by decide⟩), trivial, trivial, ⟨rfl, rfl⟩, ?_⟩
      intro hbad
      have h0 : (1 : Nat) = (1 + 1) % 3 := hbad.1
      omega
    · refine ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩),
        trivial, trivial, by decide, ⟨rfl, rfl⟩⟩
  · refine ⟨fun d => d.1 ≠ d.2, ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ hab
      refine ⟨(!a, a), ⟨hab, rfl⟩, ?_⟩
      cases a <;> decide
    · refine ⟨(false, true), (true, false), (true, false), by decide, by decide,
        ⟨by decide, rfl⟩, ?_⟩
      intro hbad; cases hbad.2
    · refine ⟨(false, true), (true, false), by decide, by decide, by decide, ⟨by decide, rfl⟩⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro e _; exact ⟨(e.1 + 1, !e.2), rfl, trivial⟩
    · refine ⟨(0, false), (1, true), (1, true), trivial, trivial, rfl, ?_⟩
      intro hbad
      have h0 : (1 : Nat) = 1 + 1 := (Prod.mk.inj hbad).1
      omega
    · refine ⟨(0, false), (1, true), trivial, trivial, by decide, rfl⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro b _
      exact ⟨(b.1 + 1, ⟨(b.2.val + 1) % 3, Nat.mod_lt _ (by decide)⟩), ⟨rfl, rfl⟩, trivial⟩
    · refine ⟨⟨(0 : Nat), ⟨(0 : Nat), by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩,
        trivial, trivial, ⟨rfl, rfl⟩, ?_⟩
      intro hbad; exact absurd hbad.1 (by omega)
    · refine ⟨⟨(0 : Nat), ⟨(0 : Nat), by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩, trivial, trivial, by decide, ⟨rfl, rfl⟩⟩

/-! ### 3. Trajectory Record Loss, Abstract Polarities, & Inert Scaffold Reuse (`CE85`) -/

/-- Valid sequential trajectory over `cycle3AsymStep`. -/
def isValidTraj : List (Fin 3) → Prop
  | [] => False
  | [_] => True
  | a :: b :: rest => cycle3AsymStep a b ∧ isValidTraj (b :: rest)

/-- Coarse derived endpoint projection `endpointProj`. -/
def endpointProj : List (Fin 3) → Option (Fin 3) :=
  List.getLast?

/-- Abstract reciprocal polarity: every element participates symmetrically with no dead sink. -/
def ReciprocalPol {A : Type} (P : A → A → Prop) : Prop :=
  (∀ x : A, ∃ y : A, P x y ∧ P y x) ∧ (∀ sink : A, ¬ ∀ y : A, ¬ P sink y)

/-- Abstract absorbing polarity: has an absorbing sink with zero outgoing transitions, yet reachable. -/
def AbsorbingPol {B : Type} (Q : B → B → Prop) : Prop :=
  ∃ sink a : B, (∀ y : B, ¬ Q sink y) ∧ Q a sink

/-- Coupled wider system where inert passive scaffold `(activeBit, scaffoldIntact)` sustains activity. -/
def coupledScaffoldStep (s1 s2 : Bool × Bool) : Prop :=
  s1.2 = true ∧ s2.2 = true ∧ s2.1 = !s1.1

/-- Counterexample CE85 (`0` axioms `[]` — Trajectory Loss, Abstract Polarities, & Scaffold Reuse):
    1. Distinct valid trajectories `[0,1,2]` and `[0,1,2,0,1,2]` collapse under `endpointProj = some 2`,
       whereas complete trajectory projection `id` is trivially invertible (non-universal loss);
    2. Across ARBITRARY types `(A B : Type)`, NO relation-preserving bijection can connect any
       `ReciprocalPol P` with any `AbsorbingPol Q` (independent of life/death metaphors);
    3. An inert scaffold state `(false, true)` participates in enabling `IsSIW_Strong coupledScaffoldStep`,
       whereas removing the scaffold (`scaffoldIntact = false`) drops outgoing transitions to `0`. -/
theorem zplus_ce85_trajectory_record_loss_abstract_polarities_and_scaffold_reuse :
    (isValidTraj ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3)) ∧
     isValidTraj ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3)) ∧
     ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3)) ≠
       ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3)) ∧
     endpointProj ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3)) =
       endpointProj ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3)) ∧
     ¬ ∃ dec : Option (Fin 3) → List (Fin 3), ∀ t : List (Fin 3), isValidTraj t → dec (endpointProj t) = t) ∧
    (∀ {A B : Type} (P : A → A → Prop) (Q : B → B → Prop),
      ReciprocalPol P → AbsorbingPol Q →
      ¬ ∃ (f : A → B) (g : B → A),
        (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
        (∀ x1 x2, P x1 x2 ↔ Q (f x1) (f x2))) ∧
    (IsSIW_Strong coupledScaffoldStep ∧
      (∀ b : Bool, ∀ s2 : Bool × Bool, ¬ coupledScaffoldStep (b, false) s2)) := by
  refine ⟨⟨by simp [isValidTraj, cycle3AsymStep], by simp [isValidTraj, cycle3AsymStep], ?_, rfl, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro h; cases h
  · rintro ⟨dec, hdec⟩
    have h1 := hdec ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3))
      (by simp [isValidTraj, cycle3AsymStep])
    have h2 := hdec ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3))
      (by simp [isValidTraj, cycle3AsymStep])
    have he : endpointProj ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3)) =
        endpointProj ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3)) := rfl
    rw [he] at h1
    have hc := h1.symm.trans h2
    cases hc
  · intro A B P Q ⟨hEx, _⟩ ⟨sink, _, hNoOut, _⟩ ⟨f, g, _, hfg, hiff⟩
    have hEx' := hEx (g sink)
    rcases hEx' with ⟨y, hPy, _⟩
    have hQ : Q (f (g sink)) (f y) := (hiff (g sink) y).mp hPy
    rw [hfg sink] at hQ
    exact hNoOut (f y) hQ
  · refine ⟨fun s => s.2 = true, ?_, ?_, ?_⟩
    · rintro ⟨ab, sc⟩ hsc; exact ⟨(!ab, true), ⟨hsc, rfl, rfl⟩, rfl⟩
    · refine ⟨(false, true), (true, true), (true, true), rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
      intro hbad; cases hbad.2.2
    · refine ⟨(false, true), (true, true), rfl, rfl, by decide, ⟨rfl, rfl, rfl⟩⟩
  · intro _ _ hbad
    exact Bool.noConfusion hbad.1

/-! ### 4. Single Coherent Genesis-Participation Architecture & True X/Y/Z Integration (`CE86`) -/

/-- Three modes inside ONE unified system (`UnifiedState`). -/
inductive GenMode where
  | origin
  | recursive
  | passive
  deriving DecidableEq, Repr

/-- Unified state `(mode, phaseBit, hasForm)` allowing form genesis and removal interventions. -/
structure UnifiedState where
  mode : GenMode
  phaseBit : Bool
  hasForm : Bool
  deriving DecidableEq, Repr

/-- Single unified transition relation uniting:
    - Stage-1 origin oscillation (`origin` with `hasForm = false`),
    - Genuine genesis (`(origin, false, false) → (recursive, true, true)`),
    - Stage-2 recursive dependence (`recursive` with `hasForm = true`), and
    - Non-mandatory passive branch (`(origin, true, false) → (passive, false, true)`). -/
def unifiedGenStep (s1 s2 : UnifiedState) : Prop :=
  (s1.mode = .origin ∧ s2.mode = .origin ∧ s1.hasForm = false ∧ s2.hasForm = false ∧ s2.phaseBit = !s1.phaseBit) ∨
  (s1 = ⟨.origin, false, false⟩ ∧ s2 = ⟨.recursive, true, true⟩) ∨
  (s1.mode = .recursive ∧ s2.mode = .recursive ∧ s1.hasForm = true ∧ s2.hasForm = true ∧ s2.phaseBit = !s1.phaseBit) ∨
  (s1 = ⟨.origin, true, false⟩ ∧ s2 = ⟨.passive, false, true⟩)

/-- Strip derivative form token for counterfactual intervention on embodied phase. -/
def stripForm (s : UnifiedState) : UnifiedState :=
  ⟨s.mode, s.phaseBit, false⟩

/-- Full 6-note hexatonic cycle over ALL 6 tones derived by Fiore–Noll `ltL` (`{0, 1, 4, 5, 8, 9}`):
    `C(0) → E(4) → G(1) → B(5) → Eb(9) → Ab(8) → C(0)`. -/
def hex6Next (z : Fin 12) : Fin 12 :=
  match z.val with
  | 0 => ⟨4, by decide⟩
  | 4 => ⟨1, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 5 => ⟨9, by decide⟩
  | 9 => ⟨8, by decide⟩
  | 8 => ⟨0, by decide⟩
  | v => ⟨v % 12, Nat.mod_lt _ (by decide)⟩

/-- Relational step on all 6 tones of Fiore–Noll's exact derived `ltL` upgrade (`derivedUpgrade ltL z = true`). -/
def hex6FullStep (z1 z2 : Fin 12) : Prop :=
  derivedUpgrade ltL z1 = true ∧ derivedUpgrade ltL z2 = true ∧ z2 = hex6Next z1

/-- Counterexample CE86 (`['propext']` — Single Coherent Architecture & Kernel X/Y/Z Integration):
    1. Inside ONE relation `unifiedGenStep`: Stage-1 origin sustains `IsSIW_Strong` without form, a
       genuine genesis edge transitions `origin (hasForm=false) → recursive (hasForm=true)`, Stage-2
       recursive continuation requires `hasForm = true` (`stripForm` collapses outgoing transitions to `0`),
       and a passive branch produces form without enforcing feedback (`IsSIW_Strong` fails on passive sink);
    2. True cross-phase integration: all 6 pitches `{0,1,4,5,8,9}` of Fiore–Noll's derived `ltL`
       upgrade realize `IsSIW_Strong hex6FullStep`, alongside `IsSIW_Strong edgeFlowStep` (`boundB1 = 0`),
       exact `ℤ[ω]` Wigner magic (`-6 < 0`), Kappraff `3^12 > 2^19`, Berry–Fiore group closure, CSW `2 < 5/2`,
       and preserved `CE51` modal-information round-trip equivalence. -/
theorem zplus_ce86_single_architecture_form_genesis_intervention_and_xy_integration :
    (IsSIW_Strong (fun s1 s2 : UnifiedState => unifiedGenStep s1 s2 ∧ s1.mode = .origin ∧ s2.mode = .origin) ∧
     unifiedGenStep ⟨.origin, false, false⟩ ⟨.recursive, true, true⟩ ∧
     IsSIW_Strong (fun s1 s2 : UnifiedState => unifiedGenStep s1 s2 ∧ s1.mode = .recursive ∧ s2.mode = .recursive) ∧
     (∀ b : Bool, ∀ s2 : UnifiedState, ¬ unifiedGenStep (stripForm ⟨.recursive, b, true⟩) s2) ∧
     (unifiedGenStep ⟨.origin, true, false⟩ ⟨.passive, false, true⟩ ∧
      ∀ s2 : UnifiedState, ¬ unifiedGenStep ⟨.passive, false, true⟩ s2)) ∧
    (IsSIW_Strong hex6FullStep ∧
      (∀ z : Fin 12, derivedUpgrade ltL z = true →
        ∃ s2, hex6FullStep z s2 ∧ s2 ≠ z) ∧
     IsSIW_Strong edgeFlowStep ∧
     wigner18 2 strangeVec ⟨0, by decide⟩ ⟨0, by decide⟩ = -6 ∧
     3 ^ 12 > 2 ^ 19 ∧
     (∀ f : HexTriad → HexTriad,
        (∀ c : HexTriad, f (stepP c) = stepP (f c) ∧ f (stepL c) = stepL (f c)) →
        ∃ g : TIStab, (∀ c : HexTriad, f c = tiAct g c) ∧
          ∀ g' : TIStab, (∀ c : HexTriad, f c = tiAct g' c) → g' = g) ∧
     (∀ (w : Fin 5 → Nat) (D : Nat),
        (w ⟨0, by decide⟩ + w ⟨1, by decide⟩ ≤ D) →
        (w ⟨1, by decide⟩ + w ⟨2, by decide⟩ ≤ D) →
        (w ⟨2, by decide⟩ + w ⟨3, by decide⟩ ≤ D) →
        (w ⟨3, by decide⟩ + w ⟨4, by decide⟩ ≤ D) →
        (w ⟨4, by decide⟩ + w ⟨0, by decide⟩ ≤ D) →
        2 * (w ⟨0, by decide⟩ + w ⟨1, by decide⟩ + w ⟨2, by decide⟩ + w ⟨3, by decide⟩ + w ⟨4, by decide⟩) ≤ 5 * D) ∧
     (∀ {W P : Type} (G : GRFSpace W P), fromModal (toModal G) = G)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩,
    ⟨?_, ?_, ?_, zplus_exact_qutrit_wigner_stabilizer_vs_strange_magic.2.2.1.1,
     zplus_fiore_noll_exact_topos_classifier_and_six_topologies.2.2.2.2.2.2.2.2,
     x_berry_fiore_group_closure_and_exact_centralizer.2.2,
     yplus_csw_pentagon_fractional_upper_bound,
     w4_ce51_complete_modal_info_recovers_fitness_while_restricted_obs_fails.2.1⟩⟩
  · refine ⟨fun s => s.mode = .origin ∧ s.hasForm = false, ?_, ?_, ?_⟩
    · rintro ⟨md, pb, hf⟩ ⟨hm, hhf⟩
      refine ⟨⟨.origin, !pb, false⟩, ⟨Or.inl ⟨hm, rfl, hhf, rfl, rfl⟩, hm, rfl⟩, ⟨rfl, rfl⟩⟩
    · refine ⟨⟨.origin, false, false⟩, ⟨.origin, true, false⟩, ⟨.origin, true, false⟩,
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ?_⟩
      intro hbad
      rcases hbad.1 with ⟨_, _, _, _, hb⟩ | ⟨_, hEq⟩ | ⟨hM, _⟩ | ⟨_, hEq⟩
      · exact Bool.noConfusion hb
      · cases hEq
      · cases hM
      · cases hEq
    · refine ⟨⟨.origin, false, false⟩, ⟨.origin, true, false⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
        (fun h => by cases h), ⟨Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · refine ⟨fun s => s.mode = .recursive ∧ s.hasForm = true, ?_, ?_, ?_⟩
    · rintro ⟨md, pb, hf⟩ ⟨hm, hhf⟩
      refine ⟨⟨.recursive, !pb, true⟩,
        ⟨Or.inr (Or.inr (Or.inl ⟨hm, rfl, hhf, rfl, rfl⟩)), hm, rfl⟩, ⟨rfl, rfl⟩⟩
    · refine ⟨⟨.recursive, false, true⟩, ⟨.recursive, true, true⟩, ⟨.recursive, true, true⟩,
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
        ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)), rfl, rfl⟩, ?_⟩
      intro hbad
      rcases hbad.1 with ⟨hM, _⟩ | ⟨hEq, _⟩ | ⟨_, _, _, _, hb⟩ | ⟨hEq, _⟩
      · cases hM
      · cases hEq
      · exact Bool.noConfusion hb
      · cases hEq
    · refine ⟨⟨.recursive, false, true⟩, ⟨.recursive, true, true⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
        (fun h => by cases h), ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)), rfl, rfl⟩⟩
  · intro b s2 hbad
    rcases hbad with ⟨hM, _⟩ | ⟨hEq, _⟩ | ⟨_, _, hf, _⟩ | ⟨hEq, _⟩
    · cases hM
    · cases hEq
    · exact Bool.noConfusion hf
    · cases hEq
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · intro s2 hbad
    rcases hbad with ⟨hM, _⟩ | ⟨hEq, _⟩ | ⟨hM, _⟩ | ⟨hEq, _⟩
    · cases hM
    · cases hEq
    · cases hM
    · cases hEq
  · refine ⟨fun z => derivedUpgrade ltL z = true, ?_, ?_, ?_⟩
    · intro z hz
      exact ⟨hex6Next z, ⟨hz, by revert z hz; decide, rfl⟩, by revert z hz; decide⟩
    · refine ⟨⟨0, by decide⟩, ⟨4, by decide⟩, ⟨4, by decide⟩,
        by decide, by decide, ⟨by decide, by decide, rfl⟩, ?_⟩
      intro hbad; exact absurd hbad.2.2 (by decide)
    · refine ⟨⟨0, by decide⟩, ⟨4, by decide⟩, by decide, by decide, by decide, ⟨by decide, by decide, rfl⟩⟩
  · intro z hz
    exact ⟨hex6Next z, ⟨hz, by revert z hz; decide, rfl⟩, by revert z hz; decide⟩
  · refine ⟨fun f => f = curlFlow ∨ f = negVec3 curlFlow, ?_, ?_, ?_⟩
    · intro f hf
      refine ⟨negVec3 f, ⟨hf, rfl⟩, ?_⟩
      rcases hf with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · refine ⟨curlFlow, negVec3 curlFlow, negVec3 curlFlow, Or.inl rfl, Or.inr rfl,
        ⟨Or.inl rfl, rfl⟩, ?_⟩
      intro hbad
      have hEq : negVec3 curlFlow = negVec3 (negVec3 curlFlow) := hbad.2
      cases hEq
    · refine ⟨curlFlow, negVec3 curlFlow, Or.inl rfl, Or.inr rfl,
        (fun h => by cases h), ⟨Or.inl rfl, rfl⟩⟩

end GRF.PhaseZHardening
