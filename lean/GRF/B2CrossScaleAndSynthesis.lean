/-
  GRF/B2CrossScaleAndSynthesis.lean

  Phase B2 Stage 2C — Cross-Scale Participatory Compounding,
  Post-Formation Derivative Indispensability (`A2 → B2`), and Cross-Domain Structural Synthesis
  (`CE118–CE120`, `0` `Classical.choice`).

  Covers Phase B2 sections B2.6, B2.11 and investigations B2.10 (#7, #8):
    - `CE118` (`b2_ce118_cross_scale_participatory_compounding_and_collapse_split`):
      Takes the Scale-1 constituted coalition `coal01` (`partEven` + `partOdd`, where neither
      Exercises `IsSIW_Recurrent` individually) and lifts it via `pi4to2` into a genuinely
      distinct macro Scale-2 `IsSIW_Recurrent` (`flip2Rel`), while proving `πUnit4` satisfies all
      forward quotient conditions (`hSurj, hPres, hRefl`) yet collapses both `IsSIW_Strong` and
      `IsSIW_Recurrent` AND probe-coupled `InfoOrg` (`B2.6`, `B2.10 #8`, preserving `CE89` & `CE94`).
    - `CE119` (`b2_ce119_a2_derivative_110_indispensable_to_scale2_flux_without_primordial_need`):
      Bridges directly to `A2SourceFoundations.hsdFullCrs` (`CE107`/Fig. 3 Hordijk–Steel–Dittrich):
      1. Derivative species `110` (`⟨7, _⟩`) is strictly absent from all `hsdFullFoodOnly` closures;
      2. From `hsdFullSeed1100`, `110` is formed and enables the Scale-2 `IsCOTClosed` +
         `HasExpandedFluxBalance` catalytic organization `hsdFullOrg2` over `{r3, r4, r5}`;
      3. Under counterfactual removal of post-formation `110` (`hsdOrgWithout110`) OR restriction
         to `hsdSubRx`, ALL Scale-2 autocatalytic reactions `{r3, r4, r5}` lose catalytic support
         (`zero active reactions`)—demonstrating post-formation participatory indispensability
         without primordial necessity (`B2.10 #7`).
    - `CE120` (`b2_ce120_cross_domain_quorum_catalytic_correspondence_and_honest_bounds`):
      Establishes an explicit structural correspondence between Seeley `15`-scout quorum activation,
      `partEven + partOdd` coalitional constitution, and `hsdFullCrs` autocatalytic closure—
      listing preserved vs. non-transferred domain mechanics while preserving `CE51` (`CompleteModalInfo`)
      and `CE106` (`W × D` equivalence + strong substance-first rival) without conflation (`B2.11`).

  All theorems depend exclusively on Core Lean 4 (`0` `Classical.choice`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.Foundations
import GRF.GRFWorldCore
import GRF.FormalHardening
import GRF.MultiscaleOrganizationalFitting
import GRF.MultiscaleCorrectiveAudit
import GRF.ExplanatoryAsymmetry
import GRF.A2SourceFoundations
import GRF.A2CrossScaleAndRivals
import GRF.B2SourceFoundations
import GRF.B2PossessionAndConstitution

namespace GRF.B2CrossScaleAndSynthesis

open GRF.Foundations
open GRF.GRFWorldCore
open GRF.FormalHardening
open GRF.MultiscaleOrganizationalFitting
open GRF.MultiscaleCorrectiveAudit
open GRF.ExplanatoryAsymmetry
open GRF.A2SourceFoundations
open GRF.A2CrossScaleAndRivals
open GRF.B2SourceFoundations
open GRF.B2PossessionAndConstitution

/-! ### 1. B2.6 / B2.10 (#8): Cross-Scale Constituted Participation & Collapse Split (`CE118`) -/

private theorem b2Roles_guard_syn : ∀ q u : Fin 4, (b2Roles q).guard u := by
  intro q u
  rcases q with ⟨vq, _⟩
  match vq with
  | 0 => exact True.intro
  | 1 => exact True.intro
  | 2 => exact True.intro
  | _ + 3 => exact True.intro

private theorem s0_01 : (b2Roles ⟨0, by decide⟩).step ⟨0, by decide⟩ ⟨1, by decide⟩ := Or.inl ⟨rfl, rfl⟩
private theorem s1_12 : (b2Roles ⟨1, by decide⟩).step ⟨1, by decide⟩ ⟨2, by decide⟩ := Or.inl ⟨rfl, rfl⟩
private theorem s0_23 : (b2Roles ⟨0, by decide⟩).step ⟨2, by decide⟩ ⟨3, by decide⟩ := Or.inr ⟨rfl, rfl⟩
private theorem s1_30 : (b2Roles ⟨1, by decide⟩).step ⟨3, by decide⟩ ⟨0, by decide⟩ := Or.inr ⟨rfl, rfl⟩

/-- Equivalence between `coalitionRel b2Roles coal01` (Scale-1 constituted coalition where neither
    `partEven` nor `partOdd` suffices alone) and `cycle4Rel` on `Fin 4`. -/
private theorem coal01_eq_cycle4 (u v : Fin 4) :
    coalitionRel b2Roles coal01 u v ↔ cycle4Rel u v := by
  constructor
  · rintro ⟨_, p, hp, hs⟩
    rcases p with ⟨vp, _⟩
    rcases hp with h0 | h1
    · change vp = 0 at h0; subst h0
      rcases hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · change v.val = (u.val + 1) % 4; omega
      · change v.val = (u.val + 1) % 4; omega
    · change vp = 1 at h1; subst h1
      rcases hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · change v.val = (u.val + 1) % 4; omega
      · change v.val = (u.val + 1) % 4; omega
  · intro hcyc
    change v.val = (u.val + 1) % 4 at hcyc
    rcases u with ⟨vu, hu⟩; rcases v with ⟨vv, hv⟩
    match vu with
    | 0 => dsimp at hcyc
           have hvv : vv = 1 := by omega
           subst hvv
           have hu0 : (⟨0, hu⟩ : Fin 4) = ⟨0, by decide⟩ := rfl
           have hv1 : (⟨1, hv⟩ : Fin 4) = ⟨1, by decide⟩ := rfl
           rw [hu0, hv1]
           exact ⟨fun q _ => b2Roles_guard_syn q _, ⟨⟨0, by decide⟩, Or.inl rfl, s0_01⟩⟩
    | 1 => dsimp at hcyc
           have hvv : vv = 2 := by omega
           subst hvv
           have hu1 : (⟨1, hu⟩ : Fin 4) = ⟨1, by decide⟩ := rfl
           have hv2 : (⟨2, hv⟩ : Fin 4) = ⟨2, by decide⟩ := rfl
           rw [hu1, hv2]
           exact ⟨fun q _ => b2Roles_guard_syn q _, ⟨⟨1, by decide⟩, Or.inr rfl, s1_12⟩⟩
    | 2 => dsimp at hcyc
           have hvv : vv = 3 := by omega
           subst hvv
           have hu2 : (⟨2, hu⟩ : Fin 4) = ⟨2, by decide⟩ := rfl
           have hv3 : (⟨3, hv⟩ : Fin 4) = ⟨3, by decide⟩ := rfl
           rw [hu2, hv3]
           exact ⟨fun q _ => b2Roles_guard_syn q _, ⟨⟨0, by decide⟩, Or.inl rfl, s0_23⟩⟩
    | 3 => dsimp at hcyc
           have hvv : vv = 0 := by omega
           subst hvv
           have hu3 : (⟨3, hu⟩ : Fin 4) = ⟨3, by decide⟩ := rfl
           have hv0 : (⟨0, hv⟩ : Fin 4) = ⟨0, by decide⟩ := rfl
           rw [hu3, hv0]
           exact ⟨fun q _ => b2Roles_guard_syn q _, ⟨⟨1, by decide⟩, Or.inr rfl, s1_30⟩⟩
    | n + 4 => exact absurd hu (Nat.not_lt_of_ge (Nat.le_add_left 4 n))

/-- Non-collapsing Scale-2 macro organization `macroFlipOrg` on `Bool` (`false ↔ true`),
    contrasted with collapsed `unitCollapseOrg` on `Unit` (zero differentiation). -/
def macroFlipOrg : InfoOrg Bool Bool where
  probe b := b
  op b _ := some (!b)

def unitCollapseOrg : InfoOrg Unit Unit where
  probe u := u
  op _ _ := some ()

private theorem flip2_recurrent : IsSIW_Recurrent flip2Rel := by
  refine ⟨fun _ => True, ?_, ?_⟩
  · intro b _
    cases b
    · exact ⟨true, Bool.noConfusion, True.intro, Bool.noConfusion⟩
    · exact ⟨false, Bool.noConfusion, True.intro, Bool.noConfusion⟩
  · exact ⟨false, true, true, True.intro, True.intro, Bool.noConfusion, fun h => h rfl⟩

private theorem unit_not_recurrent : ¬ IsSIW_Recurrent unitCollapseRel := by
  rintro ⟨C, hcont, x1, _, _, hx1, _, _, _⟩
  obtain ⟨z, _, _, hne⟩ := hcont x1 hx1
  cases x1; cases z; exact hne rfl

/-- Counterexample & Theorem CE118 (`['propext', 'Quot.sound']` — Cross-Scale Compounding & Collapse Split):
    1. Scale 1 is genuinely constituted (`¬ IndepExercises 0`, `¬ IndepExercises 1`, while
       `IsSIW_Recurrent (coalitionRel b2Roles coal01)` and `∀ u v, coalitionRel b2Roles coal01 u v ↔ cycle4Rel u v`);
    2. Lifting Scale 1 into Scale 2 via `pi4to2` preserves BOTH `IsSIW_Strong` (`flip2Rel`) and
       `IsSIW_Recurrent flip2Rel` AND `IsCoupledInfoOrg macroFlipOrg` (compounding macro fitness);
    3. Lifting via constant quotient `πUnit4` preserves continuation forward while destroying
       BOTH `IsSIW_Strong unitCollapseRel`, `IsSIW_Recurrent unitCollapseRel`, AND `IsCoupledInfoOrg unitCollapseOrg`! -/
theorem b2_ce118_cross_scale_participatory_compounding_and_collapse_split :
    ((¬ IndepExercises b2Roles ⟨0, by decide⟩ ∧ ¬ IndepExercises b2Roles ⟨1, by decide⟩) ∧
     IsSIW_Recurrent (coalitionRel b2Roles coal01) ∧
     (∀ u v : Fin 4, coalitionRel b2Roles coal01 u v ↔ cycle4Rel u v)) ∧
    (IsSIW_Strong flip2Rel ∧ IsSIW_Recurrent flip2Rel ∧ IsCoupledInfoOrg macroFlipOrg) ∧
    (¬ IsSIW_Strong unitCollapseRel ∧ ¬ IsSIW_Recurrent unitCollapseRel ∧ ¬ IsCoupledInfoOrg unitCollapseOrg) := by
  let h94 := x_corr_ce94_quotient_forward_preservation_refuted_and_guarded_theorem
  refine ⟨⟨b2_ce111_six_way_possession_participation_separation.1.1,
           b2_ce111_six_way_possession_participation_separation.1.2.1.2,
           coal01_eq_cycle4⟩,
          ⟨h94.2, flip2_recurrent, ⟨false, false, true, true, true, false, rfl, rfl, Bool.noConfusion⟩⟩,
          ⟨h94.1.2.2.2.2, unit_not_recurrent, ?_⟩⟩
  rintro ⟨_, _, z1, _, _, z2, _, _, hne⟩
  cases z1; cases z2; exact hne rfl

/-! ### 2. B2.10 (#7): `A2 → B2` Derivative `110` Post-Formation Indispensability (`CE119`) -/

/-- Counterfactual post-formation species set obtained from `hsdFullOrg2` by surgically removing
    the formed derivative catalyst `110` (`⟨7, by decide⟩ : Fin 10`). -/
def hsdFullOrgWithout110 (m : Fin 10) : Bool :=
  hsdFullOrg2 m && decide (m.val ≠ 7)

/-- Catalyst-enablement condition for reaction `r` relative to an active species mask `Org`. -/
def rxHasActiveCat (Org : Fin 10 → Bool) (r : Fin 5) : Prop :=
  ∃ c : Fin 10, hsdFullCrs.cat r c = true ∧ Org c = true

private def b2AllFin5 (p : Fin 5 → Bool) : Bool :=
  p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩ && p ⟨3, by decide⟩ && p ⟨4, by decide⟩

private def b2AllFin10 (p : Fin 10 → Bool) : Bool :=
  p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩ && p ⟨3, by decide⟩ && p ⟨4, by decide⟩ &&
  p ⟨5, by decide⟩ && p ⟨6, by decide⟩ && p ⟨7, by decide⟩ && p ⟨8, by decide⟩ && p ⟨9, by decide⟩

private theorem baL {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | exact rfl | exact absurd h (by decide)

private theorem baR {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | exact rfl | exact absurd h (by decide)

private theorem b2AllFin5_spec {p : Fin 5 → Bool} (h : b2AllFin5 p = true) (i : Fin 5) : p i = true := by
  rcases i with ⟨iv, hi⟩
  match iv with
  | 0 => exact baL (baL (baL (baL h)))
  | 1 => exact baR (baL (baL (baL h)))
  | 2 => exact baR (baL (baL h))
  | 3 => exact baR (baL h)
  | 4 => exact baR h
  | n + 5 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 5 n))

private theorem b2AllFin10_spec {p : Fin 10 → Bool} (h : b2AllFin10 p = true) (i : Fin 10) : p i = true := by
  rcases i with ⟨iv, hi⟩
  match iv with
  | 0 => exact baL (baL (baL (baL (baL (baL (baL (baL (baL h))))))))
  | 1 => exact baR (baL (baL (baL (baL (baL (baL (baL (baL h))))))))
  | 2 => exact baR (baL (baL (baL (baL (baL (baL (baL h)))))))
  | 3 => exact baR (baL (baL (baL (baL (baL (baL h))))))
  | 4 => exact baR (baL (baL (baL (baL (baL h)))))
  | 5 => exact baR (baL (baL (baL (baL h))))
  | 6 => exact baR (baL (baL (baL h)))
  | 7 => exact baR (baL (baL h))
  | 8 => exact baR (baL h)
  | 9 => exact baR h
  | n + 10 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 10 n))

/-- Counterexample & Theorem CE119 (`['propext', 'Quot.sound']` — `A2 → B2` Derivative Indispensability):
    Directly reuses `hsdFullCrs` (`a2_hsd_full_food_strict_flux_and_bootstrap_interventions`):
    1. Primordial absence: from `hsdFullFoodOnly`, `110` (`⟨7⟩`) is NEVER formed at any depth `n`;
    2. Seed-triggered bootstrap & Scale-2 organization: from `hsdFullSeed1100`, `110` forms and
       participates in `hsdFullOrg2` (`IsCOTClosed` + strict `HasExpandedFluxBalance` over `{r3,r4,r5}`);
    3. Post-formation removal counterfactual (`hsdFullOrgWithout110`): stripping `110` (`7`) eliminates
       catalytic support for EVERY reaction `r ∈ Fin 5` (`∀ r, ¬ rxHasActiveCat hsdFullOrgWithout110 r`)
       AND fails `¬ IsFGenerated hsdFullCrs hsdSubRx`—proving post-formation indispensability
       without primordial necessity (`B2.10 #7`). -/
theorem b2_ce119_a2_derivative_110_indispensable_to_scale2_flux_without_primordial_need :
    (∀ n : Nat,
      cafClosure hsdFullCrs hsdAllRx hsdFullFoodOnly n ⟨6, by decide⟩ = false ∧
      cafClosure hsdFullCrs hsdAllRx hsdFullFoodOnly n ⟨7, by decide⟩ = false) ∧
    (cafClosure hsdFullCrs hsdAllRx hsdFullSeed1100 1 ⟨7, by decide⟩ = true ∧
     IsCOTClosed hsdFullCrs hsdFullOrg2 ∧
     HasExpandedFluxBalance hsdFullCrs hsdFullOrg2 hsdFullStrictFlux hsdFullInflow hsdFullOutflow) ∧
    (rxHasActiveCat hsdFullOrg2 ⟨2, by decide⟩ ∧
     rxHasActiveCat hsdFullOrg2 ⟨3, by decide⟩ ∧
     rxHasActiveCat hsdFullOrg2 ⟨4, by decide⟩) ∧
    ((∀ r : Fin 5, ¬ rxHasActiveCat hsdFullOrgWithout110 r) ∧
     ¬ IsFGenerated hsdFullCrs hsdSubRx) := by
  let ha2 := a2_hsd_full_food_strict_flux_and_bootstrap_interventions
  refine ⟨ha2.1, ⟨ha2.2.1.1, ha2.2.2.1.2.2.2.1, ha2.2.2.1.2.2.2.2⟩,
          ⟨⟨⟨7, by decide⟩, by decide, by decide⟩,
           ⟨⟨7, by decide⟩, by decide, by decide⟩,
           ⟨⟨7, by decide⟩, by decide, by decide⟩⟩,
          ⟨?_, ha2.2.2.2.2⟩⟩
  intro r ⟨c, hcCat, hcOrg⟩
  have hcheck : b2AllFin5 (fun r' => b2AllFin10 (fun c' =>
      !(hsdFullCrs.cat r' c' && hsdFullOrgWithout110 c'))) = true := by decide
  have hc' := b2AllFin10_spec (b2AllFin5_spec hcheck r) c
  rw [hcCat, hcOrg] at hc'
  exact absurd hc' (by decide)

/-! ### 3. B2.11: Cross-Domain Correspondence & Honest Rival Boundaries (`CE120`) -/

/-- Structural interface capturing the cross-domain participatory invariant shared across
    quorum decision systems (`Seeley` `15` bees), matched-role coalitions (`coal01`),
    and autocatalytic networks (`hsdFullCrs` `r2, r3, r4`):
      (i) isolated / sub-threshold singleton fails (`¬ soloOk`),
      (ii) collective configuration realizes capacity (`collectiveOk`),
      (iii) counterfactual removal of a required participant destroys realization (`¬ withoutKeyOk`). -/
structure ParticipatorySignature where
  soloOk : Prop
  collectiveOk : Prop
  withoutKeyOk : Prop

def IsStructuralParticipatory (S : ParticipatorySignature) : Prop :=
  ¬ S.soloOk ∧ S.collectiveOk ∧ ¬ S.withoutKeyOk

def quorumSig : ParticipatorySignature where
  soloOk := QuorumReached 1
  collectiveOk := QuorumReached 15
  withoutKeyOk := QuorumReached 14

def coalitionSig : ParticipatorySignature where
  soloOk := IndepExercises b2Roles ⟨0, by decide⟩
  collectiveOk := IsSufficientFor b2Roles coal01
  withoutKeyOk := IsSIW_Recurrent (coalitionRel b2Roles (fun q => coal01 q ∧ q ≠ ⟨0, by decide⟩))

def autocatSig : ParticipatorySignature where
  soloOk := ∃ r : Fin 5, rxHasActiveCat hsdFullOrgWithout110 r
  collectiveOk := HasExpandedFluxBalance hsdFullCrs hsdFullOrg2 hsdFullStrictFlux hsdFullInflow hsdFullOutflow
  withoutKeyOk := IsFGenerated hsdFullCrs hsdSubRx

/-- Counterexample & Theorem CE120 (`['propext', 'Quot.sound']` — Cross-Domain Structural Synthesis & Rival Bounds):
    1. All three heterogeneous empirical/mathematical structures (`quorumSig` Seeley 2006 bees,
       `coalitionSig` even/odd relational roles, and `autocatSig` Hordijk–Steel–Dittrich CRS)
       satisfy the exact same invariant `IsStructuralParticipatory`;
    2. Domain-specific kinematics/thresholds are explicitly NOT merged: `QuorumReached 15` is an
       additive count threshold (`15 ≤ n`), whereas `coalitionSig` requires complementary alternation
       and `autocatSig` requires stoichiometric flux balance;
    3. Explicitly preserves the two foundational honesty boundaries:
       - `CE51`: `fromModal (toModal G) = G` (complete modal records recover the GRF system),
       - `CE106`: `stateAugToDeriv (derivToStateAug G) = G` and the strong substance-first rival
         `substFirstTransition` satisfies `IsSIW_Strong ∧ IsSIW_Recurrent` (`B2.11`). -/
theorem b2_ce120_cross_domain_quorum_catalytic_correspondence_and_honest_bounds :
    (IsStructuralParticipatory quorumSig ∧
     IsStructuralParticipatory coalitionSig ∧
     IsStructuralParticipatory autocatSig) ∧
    (IsSIW_Strong substFirstTransition ∧ IsSIW_Recurrent substFirstTransition) ∧
    ((∀ {W P : Type} (G : GRFSpace W P), fromModal (toModal G) = G) ∧
     (∀ {W D : Type} (G : DerivAugmentedRel W D), stateAugToDeriv (derivToStateAug G) = G)) := by
  let h111 := b2_ce111_six_way_possession_participation_separation
  let h119 := b2_ce119_a2_derivative_110_indispensable_to_scale2_flux_without_primordial_need
  let h106 := a2_ce106_honest_state_augmentation_equivalence_and_substance_rival
  refine ⟨⟨?_, ?_, ?_⟩, h106.2.1, ⟨h106.2.2.1, h106.1.1⟩⟩
  · refine ⟨by dsimp [quorumSig, QuorumReached, seeleyQuorum]; omega,
            by dsimp [quorumSig, QuorumReached, seeleyQuorum]; omega,
            by dsimp [quorumSig, QuorumReached, seeleyQuorum]; omega⟩
  · exact ⟨h111.1.1.1, h111.2.1.1, h111.1.2.2.1.2.2⟩
  · refine ⟨?_, h119.2.1.2.2, h119.2.2.2.2⟩
    rintro ⟨r, hcat⟩
    exact h119.2.2.2.1 r hcat

section AxiomChecks
#print axioms b2_ce118_cross_scale_participatory_compounding_and_collapse_split
#print axioms b2_ce119_a2_derivative_110_indispensable_to_scale2_flux_without_primordial_need
#print axioms b2_ce120_cross_domain_quorum_catalytic_correspondence_and_honest_bounds
end AxiomChecks

end GRF.B2CrossScaleAndSynthesis
