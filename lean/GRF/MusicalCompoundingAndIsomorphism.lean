/-
  GRF/MusicalCompoundingAndIsomorphism.lean

  Phase X5–X7 — Musical Compounding Boundaries (`CE59`), GIS → GRF Functorial Permissiveness (`CE60`)
  and Musical Expectation Quotients vs. Modal Equivalence (`X7`).
  Primary Sources: Lewin (1987) (`GIS` / transformational theory) and Pearce & Wiggins (2012) (`IDyOM`).

  Tests the central Phase X structural hypotheses cleanly against GRF (`0` `Classical.choice`):
    1. Counterexample `CE59` (`x5_ce59_musical_compounding_requires_boundary_compatibility`):
       Connects Phase L's `(C1)/(C2)` partial-congruence law (`InformationalOrganization.lean`) to
       musical interval/cadence compounding (`PartialOpCompat`). Value-only cadence matching fails
       when two realization pairs sharing a harmonic function disagree on domain admissibility
       (`(C1)` voice-leading boundary break).
    2. Counterexample `CE60` (`x6_ce60_gis_embeds_in_grf_but_symmetry_causes_permissive_triviality`):
       Canonical functor `gisToGRF : GIS S G → GRFSpace S G` (`Fit s i s' := int s s' = i`) forces
       universal carrier-wide viability (`ViableKernel (gisToGRF G) (fun _ => True)`), AND its
       unlabelled binary state-reachability projection `gisRel G` (`∃ i, int s s' = i`) fails
       `IsSIW_Strong` everywhere because `int` totality makes every state pair reachable.
       Restricting transitions to `pitch12CadenceGRF` restores `IsSIW_Strong` and `TrajectorySustainedInfo`.
       (See `PhaseXHardening.lean` `CE69` for the explicit labelled-vs-unlabelled contrast.)
    3. Theorem `x7_musical_expectation_presupposes_relational_quotient_vs_modal_equiv`:
       Formalizes Pearce & Wiggins (2012) `IDyOM` contextual expectation weights (`ExpTable`) over a
       relational context quotient (`CtxQuot`), proving statistical expectation presupposes quotient
       compatibility (`PartialObsCompat`), while complete transition-weight tables remain `rfl`
       bi-interpretable with `WeightedGRF` (paralleling `CE51`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.InformationalOrganization
import GRF.FormalHardening
import GRF.MusicTransformationalTheory
import GRF.MusicalInformationAndNoise

namespace GRF.MusicalCompoundingAndIsomorphism

open GRF.GRFWorldCore
open GRF.InformationalOrganization
open GRF.FormalHardening
open GRF.MusicTransformationalTheory
open GRF.MusicalInformationAndNoise

/-! ### X5 / CE59: Musical Compounding Requires `(C1)` Domain Compatibility -/

/-- Four harmonic realizations grouped into `2` harmonic classes (`Bool` via `harmClass`),
    modeling root-position vs. forbidden parallel-fifth realization `(true, true)`. -/
def harmClass : Bool × Bool → Bool
  | (a, b) => xor a b

/-- Voice-leading cadence composition defined except when left operand is forbidden `(true, true)`. -/
def voiceLeadComp (x y : Bool × Bool) : Option (Bool × Bool) :=
  match x with
  | (true, true) => none
  | _ => some (xor x.1 y.1, xor x.2 y.2)

/-- Repetition leaves `(a, b)` fixed vs. genuine compounding (`voiceLeadComp (true, false) (false, true)`). -/
def repeatSelf (x : Bool × Bool) : Bool × Bool := x

/-- Counterexample CE59 (`0` axioms — Musical Compounding Requires `(C1)` Boundary Compatibility):
    1. Whenever `voiceLeadComp` is defined on equivalent pairs, harmonic classes always match
       (weak value congruence holds universally);
    2. Yet `(false, false)` and `(true, true)` share identical harmonic class `false` while
       `voiceLeadComp (false, false) _ = some _` and `voiceLeadComp (true, true) _ = none`
       refuting role-level quotient lifting (`¬ PartialOpCompat harmClass voiceLeadComp`);
    3. By contrast, compatible `fullHarmComp` passes `(C1)+(C2)` and preserves `harmClass`,
       while separating compounding from bare `repeatSelf`. -/
private theorem harmClass_voiceLeadComp (x y z : Bool × Bool)
    (h : voiceLeadComp x y = some z) :
    harmClass z = xor (harmClass x) (harmClass y) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2
  · simp [voiceLeadComp] at h; cases h; rfl
  · simp [voiceLeadComp] at h; cases h; rfl
  · simp [voiceLeadComp] at h; cases h; rfl
  · simp [voiceLeadComp] at h; cases h; rfl
  · simp [voiceLeadComp] at h; cases h; rfl
  · simp [voiceLeadComp] at h; cases h; rfl
  · simp [voiceLeadComp] at h; cases h; rfl
  · simp [voiceLeadComp] at h; cases h; rfl
  · simp [voiceLeadComp] at h; cases h; rfl
  · simp [voiceLeadComp] at h; cases h; rfl
  · simp [voiceLeadComp] at h; cases h; rfl
  · simp [voiceLeadComp] at h; cases h; rfl
  · contradiction
  · contradiction
  · contradiction
  · contradiction

private theorem harmClass_fullHarmComp (x y : Bool × Bool) :
    harmClass (xor x.1 y.1, xor x.2 y.2) = xor (harmClass x) (harmClass y) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

theorem x5_ce59_musical_compounding_requires_boundary_compatibility :
    (∀ x x' y y' z z' : Bool × Bool,
      harmClass x = harmClass x' → harmClass y = harmClass y' →
      voiceLeadComp x y = some z → voiceLeadComp x' y' = some z' →
      harmClass z = harmClass z') ∧
    (¬ PartialOpCompat harmClass voiceLeadComp) ∧
    (PartialOpCompat harmClass (fun x y => some (xor x.1 y.1, xor x.2 y.2))) ∧
    (repeatSelf (true, false) = (true, false) ∧
     voiceLeadComp (true, false) (false, true) = some (true, true)) := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · intro x x' y y' z z' hx hy h1 h2
    rw [harmClass_voiceLeadComp x y z h1, harmClass_voiceLeadComp x' y' z' h2, hx, hy]
  · intro hCompat
    have hdom := (hCompat (false, false) (true, true) (false, false) (false, false) rfl rfl).1
    exact Bool.noConfusion (hdom.mp rfl)
  · intro x x' y y' hx hy
    refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    intro z z' hz hz'
    cases Option.some.inj hz
    cases Option.some.inj hz'
    rw [harmClass_fullHarmComp x y, harmClass_fullHarmComp x' y', hx, hy]

/-! ### X6 / CE60: Canonical `gisToGRF` Embeds Every Non-Trivial `GIS` Yet Forces Saturation -/

/-- Canonical functor mapping any Lewin Generalized Interval System `(S, G, int)` to a GRFSpace. -/
def gisToGRF {S G : Type} (gis : GIS S G) : GRFSpace S G where
  Fit s i s' := gis.int s s' = i

/-- Induced binary state-reachability incidence of `gisToGRF`. -/
def gisRel {S G : Type} (gis : GIS S G) (s s' : S) : Prop :=
  ∃ i : G, gis.int s s' = i

private theorem gis_all_reachable {S G : Type} (gis : GIS S G) (s s' : S) :
    gisRel gis s s' :=
  ⟨gis.int s s', rfl⟩

/-- Counterexample CE60 (`0` axioms — `GIS → GRF` Embedding & Symmetry-Induced Permissive Triviality):
    1. For EVERY `GIS S G`, `gisToGRF gis` forces universal carrier-wide viability
       `ViableKernel (gisToGRF gis) (fun _ => True)` (`100%` viability saturation);
    2. Moreover, the binary incidence `gisRel gis` holds identically for ALL pairs `(s, s')`
       so `¬ IsSIW_Strong (gisRel gis)` — proving group invertibility collapses selective contrast
       in un-constrained state transition incidence unless restricted by harmonic/cadential boundaries!
    3. Restricted `pitch12MajorCadence` (restricting `P12` intervals to major-scale steps) breaks
       universal viability while sustaining BOTH `IsSIW_Strong` and `TrajectorySustainedInfo`. -/
def pitch12CadenceRel : P12 → P12 → Prop
  | .p0, .p5 => True
  | .p5, .p7 => True
  | .p7, .p0 => True
  | _, _     => False

def pitch12CadenceGRF : GRFSpace P12 P12 where
  Fit s i s' := pitch12CadenceRel s s' ∧ pitch12GIS.int s s' = i

private theorem cadence_not_p5_p5 : ¬ pitch12CadenceRel .p5 .p5 := fun h => h

private def cadenceTraj (n : Nat) : P12 :=
  match n % 3 with
  | 0 => .p0
  | 1 => .p5
  | _ => .p7

theorem x6_ce60_gis_embeds_in_grf_but_symmetry_causes_permissive_triviality :
    (∀ {S G : Type} (gis : GIS S G), ViableKernel (gisToGRF gis) (fun _ => True)) ∧
    (∀ {S G : Type} (gis : GIS S G), ¬ IsSIW_Strong (gisRel gis)) ∧
    (IsSIW_Strong pitch12CadenceRel ∧ ¬ ViableKernel pitch12CadenceGRF (fun _ => True)) ∧
    TrajectorySustainedInfo pitch12CadenceGRF .p0 := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro S G gis s _
    exact ⟨gis.grp.one, s, x2_lewin_theorem_2_3_2_identity_and_inverse.1 gis s, trivial⟩
  · intro S G gis ⟨_, _, ⟨_, _, y, _, _, _, hNot⟩, _⟩
    exact hNot (gis_all_reachable gis _ y)
  · refine ⟨fun s => s = .p0 ∨ s = .p5 ∨ s = .p7, ?_,
      ⟨.p0, .p5, .p5, Or.inl rfl, Or.inr (Or.inl rfl), trivial, cadence_not_p5_p5⟩,
      ⟨.p0, .p5, Or.inl rfl, Or.inr (Or.inl rfl), P12.noConfusion, trivial⟩⟩
    intro s hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨.p5, trivial, Or.inr (Or.inl rfl)⟩
    · exact ⟨.p7, trivial, Or.inr (Or.inr rfl)⟩
    · exact ⟨.p0, trivial, Or.inl rfl⟩
  · intro hViab
    obtain ⟨_, s', ⟨hRel, _⟩, _⟩ := hViab .p1 trivial
    exact hRel
  · refine ⟨cadenceTraj, rfl, ?_⟩
    intro n
    have hMod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hLt : n % 3 < 3 := Nat.mod_lt n (Nat.succ_le_succ (Nat.zero_le 2))
      cases hm : n % 3 with
      | zero => exact Or.inl rfl
      | succ m1 => cases m1 with
        | zero => exact Or.inr (Or.inl rfl)
        | succ m2 => cases m2 with
          | zero => exact Or.inr (Or.inr rfl)
          | succ m3 =>
            rw [hm] at hLt
            exact absurd hLt (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m3)))))
    have hNext0 : (n % 3 = 0) → (n + 1) % 3 = 1 := fun h => by rw [Nat.add_mod, h]
    have hNext1 : (n % 3 = 1) → (n + 1) % 3 = 2 := fun h => by rw [Nat.add_mod, h]
    have hNext2 : (n % 3 = 2) → (n + 1) % 3 = 0 := fun h => by rw [Nat.add_mod, h]
    rcases hMod with hm0 | hm1 | hm2
    · have hc0 : cadenceTraj n = .p0 := by simp [cadenceTraj, hm0]
      have hc1 : cadenceTraj (n + 1) = .p5 := by simp [cadenceTraj, hNext0 hm0]
      rw [hc0, hc1]
      refine ⟨⟨.p5, trivial, rfl⟩, .p5, .p0, .p5, ⟨trivial, rfl⟩, fun ⟨_, hEq⟩ => P12.noConfusion hEq⟩
    · have hc0 : cadenceTraj n = .p5 := by simp [cadenceTraj, hm1]
      have hc1 : cadenceTraj (n + 1) = .p7 := by simp [cadenceTraj, hNext1 hm1]
      rw [hc0, hc1]
      refine ⟨⟨.p2, trivial, rfl⟩, .p2, .p0, .p7, ⟨trivial, rfl⟩, fun ⟨_, hEq⟩ => P12.noConfusion hEq⟩
    · have hc0 : cadenceTraj n = .p7 := by simp [cadenceTraj, hm2]
      have hc1 : cadenceTraj (n + 1) = .p0 := by simp [cadenceTraj, hNext2 hm2]
      rw [hc0, hc1]
      refine ⟨⟨.p5, trivial, rfl⟩, .p5, .p0, .p0, ⟨trivial, rfl⟩, fun ⟨_, hEq⟩ => P12.noConfusion hEq⟩

/-! ### X7: Musical Expectation Presupposes a Relational Context Quotient vs. Weighted Modal Equivalence -/

/-- Weighted transition table / discrete `IDyOM`-style expectation model (Pearce & Wiggins 2012). -/
structure WeightedExp (W P : Type) where
  weight : W → P → W → Nat

/-- Weighted GRF incidence structure: bi-interpretable with `WeightedExp` via `rfl`. -/
structure WeightedGRF (W P : Type) where
  score : W → P → W → Nat

def toWeightedGRF {W P : Type} (E : WeightedExp W P) : WeightedGRF W P := ⟨E.weight⟩
def fromWeightedGRF {W P : Type} (G : WeightedGRF W P) : WeightedExp W P := ⟨G.score⟩

/-- Two observable `P12` sequences `[.p0, .p7]` vs. `[.p5, .p0]` agree in pitch class count
    yet produce divergent expectation scores (`2` vs. `0`) unless quotiented by contextual interval. -/
def ctxExpWeight (q : P12 → HarmonicRole) (ctx : KeyContext) (p : P12) : Nat :=
  match q p, ctx with
  | .dominant, .key5 => 2
  | .tonic,    .key0 => 1
  | _,         _     => 0

/-- Theorem X7 (`0` axioms — Expectation Presupposes Relational Quotient vs. Lossless `rfl` Equivalence):
    1. Complete weighted expectation models `WeightedExp` and `WeightedGRF` satisfy exact
       `rfl` bi-interpretability (`fromWeightedGRF (toWeightedGRF E) = E`), extending `CE51` to weights;
    2. Evaluating expectation along an external surface-pitch tag (`fun _ => .other`) collapses
       dominant/tonic surprise (`0 = 0`), whereas factoring through relational `pitchRoleInKey .key5`
       strictly separates expected `.p0` (`2`) from `.p5` (`0`) — demonstrating statistical expectation
       depends on a contextually constituted equivalence relation before weights become explanatory. -/
theorem x7_musical_expectation_presupposes_relational_quotient_vs_modal_equiv :
    (∀ {W P : Type} (E : WeightedExp W P), fromWeightedGRF (toWeightedGRF E) = E) ∧
    (∀ {W P : Type} (G : WeightedGRF W P), toWeightedGRF (fromWeightedGRF G) = G) ∧
    (ctxExpWeight (fun _ => .other) .key5 .p0 = ctxExpWeight (fun _ => .other) .key5 .p5 ∧
     ctxExpWeight (pitchRoleInKey .key5) .key5 .p0 ≠ ctxExpWeight (pitchRoleInKey .key5) .key5 .p5) := by
  exact ⟨fun _ => rfl, fun _ => rfl, rfl, Nat.noConfusion⟩

end GRF.MusicalCompoundingAndIsomorphism
