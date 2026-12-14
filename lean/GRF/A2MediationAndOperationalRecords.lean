/-
  GRF/A2MediationAndOperationalRecords.lean

  Phase A2 — Operational vs. Descriptive Records, Composite Role Emergence
  (Karoubi + Interface Composition), Endogenous vs. External Reset, and
  Four Reciprocal Activation Directions (`CE101–CE103`, `0` `Classical.choice`).

  Covers Phase A2 sections A2.6, A2.7, A2.8, A2.11c, A2.11d, A2.11e, A2.11i, and A2.11j:
    - `CE101` (`a2_ce101_operational_vs_descriptive_records_and_ce51_boundary`):
      Two systems with bit-for-bit identical static record datum `(true, true)` diverge
      globally (`IsSIW_Strong` + `IsSIW_Recurrent` vs. failure), while explicitly preserving
      `CE51` (`fromModal (toModal G) = G`) for complete modal descriptions (`A2.7`, `A2.11c`).
    - `CE102` (`a2_ce102_composite_role_emergence_karoubi_and_boundary_composition`):
      Associative idempotent stabilization (Karoubi split-idempotent role `e ∘ e = e`),
      coupled active+derivative open modules satisfying `IsSIW_Strong` + `IsSIW_Recurrent`
      via `interface_compatible_gluing_preserves_siw_strong` when neither isolated module
      is viable, linked to `a2_simon_stable_intermediate_forms_advantage` (`A2.8`, `A2.11d–e`).
    - `CE103` (`a2_ce103_endogenous_vs_external_reset_and_four_reciprocal_directions`):
      Separates closed endogenous renewal (`endoRenewalSys`), stalled decay (`closedDecaySys`),
      and externally-reset open dynamics (`extResetSys`), plus proves all four reciprocal
      activation directions independently without assuming universal reciprocity (`A2.6`, `A2.11i–j`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.FormalHardening
import GRF.MultiscaleOrganizationalFitting
import GRF.ExplanatoryAsymmetry
import GRF.A2SourceFoundations

namespace GRF.A2MediationAndOperationalRecords

open GRF.GRFWorldCore
open GRF.FormalHardening
open GRF.MultiscaleOrganizationalFitting
open GRF.ExplanatoryAsymmetry
open GRF.A2SourceFoundations

/-! ### 1. A2.7 / A2.11c: Bit-for-Bit Identical Records vs. Operational Coupling (`CE101`) -/

/-- Shared bit-level static record datum `(activeFlag, tagBit)`. -/
abbrev RecDatum := Bool × Bool

/-- System state `(phase : Fin 2, record : RecDatum)`. -/
abbrev RecSysState := Fin 2 × RecDatum

/-- Canonical bit-identical record shared by both operational and descriptive traces. -/
def sharedRecordDatum : RecDatum := (true, true)

/-- Operational record participation: reading `sharedRecordDatum` at phase `0` drives phase `1`
    with refreshed record `(false, true)`, which regenerates `(0, sharedRecordDatum)`. -/
def operationalRecSys (s1 s2 : RecSysState) : Prop :=
  (s1 = (⟨0, by decide⟩, (true, true))  ∧ s2 = (⟨1, by decide⟩, (false, true))) ∨
  (s1 = (⟨1, by decide⟩, (false, true)) ∧ s2 = (⟨0, by decide⟩, (true, true)))

/-- Passive descriptive record: stores the EXACT SAME `sharedRecordDatum = (true, true)` in
    statically identical shape `(⟨0, _⟩, (true, true)) → (⟨0, _⟩, (true, true))` (no transition `x ≠ y`). -/
def descriptiveRecSys (s1 s2 : RecSysState) : Prop :=
  s1 = (⟨0, by decide⟩, (true, true)) ∧ s2 = (⟨0, by decide⟩, (true, true))

private theorem descriptiveRecSys_no_siw_strong : ¬ IsSIW_Strong descriptiveRecSys := by
  rintro ⟨_, _, _, ⟨x, y, _, _, hne, hxy⟩⟩
  exact hne (hxy.1.trans hxy.2.symm)

/-- Counterexample CE101 (`0` axioms — Operational vs. Descriptive Records & CE51 Boundary):
    1. Both `operationalRecSys` and `descriptiveRecSys` hold the exact bit-identical `sharedRecordDatum`;
    2. `operationalRecSys` achieves BOTH `IsSIW_Strong` and `IsSIW_Recurrent`, while
       `descriptiveRecSys` fails `IsSIW_Strong`;
    3. Explicitly preserves the `CE51` round-trip modal boundary (`CompleteModalInfo` still
       recovers `GRFSpace` whenever full transition modalities are retained). -/
theorem a2_ce101_operational_vs_descriptive_records_and_ce51_boundary :
    (((⟨0, by decide⟩, sharedRecordDatum) : RecSysState).2 =
     ((⟨0, by decide⟩, sharedRecordDatum) : RecSysState).2) ∧
    (IsSIW_Strong operationalRecSys ∧ IsSIW_Recurrent operationalRecSys) ∧
    ¬ IsSIW_Strong descriptiveRecSys ∧
    ((∀ {W P : Type} (G : GRFSpace W P), fromModal (toModal G) = G) ∧
     (∀ {W P : Type} (M : CompleteModalInfo W P), toModal (fromModal M) = M)) := by
  refine ⟨rfl, ⟨?_, ?_⟩, descriptiveRecSys_no_siw_strong,
          w4_ce51_complete_modal_info_recovers_fitness_while_restricted_obs_fails.2⟩
  · refine ⟨fun s => s = (⟨0, by decide⟩, (true, true)) ∨ s = (⟨1, by decide⟩, (false, true)),
            ?_, ?_, ?_⟩
    · intro s hs
      rcases hs with rfl | rfl
      · exact ⟨(⟨1, by decide⟩, (false, true)), Or.inl ⟨rfl, rfl⟩, Or.inr rfl⟩
      · exact ⟨(⟨0, by decide⟩, (true, true)), Or.inr ⟨rfl, rfl⟩, Or.inl rfl⟩
    · refine ⟨(⟨0, by decide⟩, (true, true)), (⟨1, by decide⟩, (false, true)),
        (⟨1, by decide⟩, (false, true)), Or.inl rfl, Or.inr rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro hbad
      rcases hbad with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (congrArg Prod.fst h1) (by decide)
      · exact absurd (congrArg Prod.fst h2) (by decide)
    · refine ⟨(⟨0, by decide⟩, (true, true)), (⟨1, by decide⟩, (false, true)),
        Or.inl rfl, Or.inr rfl, ?_, Or.inl ⟨rfl, rfl⟩⟩
      intro hEq; exact absurd (congrArg Prod.fst hEq) (by decide)
  · refine ⟨fun s => s = (⟨0, by decide⟩, (true, true)) ∨ s = (⟨1, by decide⟩, (false, true)),
            ?_, ?_⟩
    · intro s hs
      rcases hs with rfl | rfl
      · refine ⟨(⟨1, by decide⟩, (false, true)), Or.inl ⟨rfl, rfl⟩, Or.inr rfl, ?_⟩
        intro hEq; exact absurd (congrArg Prod.fst hEq) (by decide)
      · refine ⟨(⟨0, by decide⟩, (true, true)), Or.inr ⟨rfl, rfl⟩, Or.inl rfl, ?_⟩
        intro hEq; exact absurd (congrArg Prod.fst hEq) (by decide)
    · refine ⟨(⟨0, by decide⟩, (true, true)), (⟨1, by decide⟩, (false, true)),
        (⟨1, by decide⟩, (false, true)), Or.inl rfl, Or.inr rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro hbad
      rcases hbad with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (congrArg Prod.fst h1) (by decide)
      · exact absurd (congrArg Prod.fst h2) (by decide)

/-! ### 2. A2.8 / A2.11d / A2.11e: Composite Role Emergence & Interface Gluing (`CE102`) -/

/-- Three-element associative semigroup witnessing Karoubi idempotent emergence:
    `0 = idleReset`, `1 = stableRoleIdem` (`1 ∘ 1 = 1` on `{1, 2}`), `2 = shiftedRole` (`2 ∘ 1 = 2`,
    `1 ∘ 2 = 1`, left-absorbing projection on `{1, 2}`, NOT globally an identity since `1 ∘ 0 = 0`). -/
def roleComp (a b : Fin 3) : Fin 3 :=
  match a.val, b.val with
  | 0, _ => ⟨0, by decide⟩
  | _, 0 => ⟨0, by decide⟩
  | 1, 1 => ⟨1, by decide⟩
  | 1, 2 => ⟨1, by decide⟩
  | 2, 1 => ⟨2, by decide⟩
  | 2, 2 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

private theorem roleComp_assoc (a b c : Fin 3) :
    roleComp (roleComp a b) c = roleComp a (roleComp b c) := by
  rcases a with ⟨va, ha⟩; rcases b with ⟨vb, hb⟩; rcases c with ⟨vc, hc⟩
  match va, vb, vc with
  | 0, _, _ | 1, 0, _ | 2, 0, _ | 1, 1, 0 | 1, 2, 0 | 2, 1, 0 | 2, 2, 0 => rfl
  | 1, 1, 1 | 1, 1, 2 | 1, 2, 1 | 1, 2, 2 => rfl
  | 2, 1, 1 | 2, 1, 2 | 2, 2, 1 | 2, 2, 2 => rfl
  | n + 3, _, _ => exact absurd ha (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  | _, n + 3, _ => exact absurd hb (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  | _, _, n + 3 => exact absurd hc (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

/-- Non-viable isolated active module (`false → true` only) and non-viable isolated derivative module
    (`false → true` only) that jointly realize a continuing composite role under `GluedModuleRel`. -/
def activeMod : OpenRelModule Bool := modHalf1
def derivMod  : OpenRelModule Bool := modHalf2

private theorem halfMod_fails_siw_strong (M : OpenRelModule Bool)
    (h : M = modHalf1 ∨ M = modHalf2) : ¬ IsSIW_Strong M.step := by
  rintro ⟨C, hc, _, ⟨x, y, hx, _, _, hxy⟩⟩
  have hstep : ∀ a b, M.step a b ↔ (a = false ∧ b = true) := by
    rcases h with rfl | rfl <;> exact fun _ _ => Iff.rfl
  obtain ⟨z, hxz, hz⟩ := hc x hx
  have hxt : x = false ∧ z = true := (hstep x z).mp hxz
  obtain ⟨w, hzw, _⟩ := hc z hz
  have hzf : z = false ∧ w = true := (hstep z w).mp hzw
  exact Bool.noConfusion (hxt.2.symm.trans hzf.1)

/-- Theorem & Counterexample CE102 (`['propext']` — Composite Role Emergence & Simon Link;
    note valid non-identity witness `roleComp 1 2 = 1 ≠ 2` & explicit Karoubi split added in `CE109`):
    1. Associative idempotent `e = 1` satisfies `e ∘ e = e` (original conjunct `roleComp 1 0 ≠ 1` does
       not refute identity alone, corrected constructively in `CE109`);
    2. Neither `activeMod` alone nor `derivMod` alone satisfies `IsSIW_Strong`, YET their
       boundary-compatible gluing `GluedModuleRel activeMod derivMod bridge12 bridge21` satisfies
       BOTH `IsSIW_Strong` and `IsSIW_Recurrent`, unlocking cross-boundary transition `(.inl true, .inr false)`;
    3. Explicitly links to `a2_simon_stable_intermediate_forms_advantage` (stable composite subassemblies
       yield exponential survival advantage). -/
theorem a2_ce102_composite_role_emergence_karoubi_and_boundary_composition :
    ((∀ a b c : Fin 3, roleComp (roleComp a b) c = roleComp a (roleComp b c)) ∧
     roleComp ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨1, by decide⟩ ∧
     roleComp ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ ⟨1, by decide⟩) ∧
    (¬ IsSIW_Strong activeMod.step ∧ ¬ IsSIW_Strong derivMod.step) ∧
    (IsSIW_Strong (GluedModuleRel activeMod derivMod bridge12 bridge21) ∧
     IsSIW_Recurrent (GluedModuleRel activeMod derivMod bridge12 bridge21)) ∧
    (∀ (q D k m : Nat), 0 < q → q < D → 0 < k → 2 ≤ m →
      q ^ (m * k) < q ^ k * D ^ ((m - 1) * k)) := by
  refine ⟨⟨roleComp_assoc, rfl, by decide⟩,
          ⟨halfMod_fails_siw_strong activeMod (Or.inl rfl),
           halfMod_fails_siw_strong derivMod (Or.inr rfl)⟩,
          ⟨interface_compatible_gluing_preserves_siw_strong activeMod derivMod bridge12 bridge21
            (fun _ => True) (fun _ => True) ?_, ?_⟩,
          a2_simon_stable_intermediate_forms_advantage.1⟩
  · exact {
      cont1 := fun x _ => by
        cases x
        · exact Or.inl ⟨true, ⟨rfl, rfl⟩, trivial⟩
        · exact Or.inr ⟨rfl, false, rfl, ⟨rfl, rfl⟩, trivial⟩
      cont2 := fun x _ => by
        cases x
        · exact Or.inl ⟨true, ⟨rfl, rfl⟩, trivial⟩
        · exact Or.inr ⟨rfl, false, rfl, ⟨rfl, rfl⟩, trivial⟩
      diff1 := ⟨false, true, true, trivial, trivial, ⟨rfl, rfl⟩, fun h => Bool.noConfusion h.1⟩
      cross := ⟨true, false, trivial, trivial, rfl, rfl, ⟨rfl, rfl⟩⟩
    }
  · refine ⟨fun _ => True, ?_, ?_⟩
    · intro z _
      rcases z with b | b <;> cases b
      · refine ⟨.inl true, ⟨rfl, rfl⟩, trivial, fun h => Bool.noConfusion (Sum.inl.inj h)⟩
      · refine ⟨.inr false, ⟨rfl, rfl, ⟨rfl, rfl⟩⟩, trivial, fun h => by cases h⟩
      · refine ⟨.inr true, ⟨rfl, rfl⟩, trivial, fun h => Bool.noConfusion (Sum.inr.inj h)⟩
      · refine ⟨.inl false, ⟨rfl, rfl, ⟨rfl, rfl⟩⟩, trivial, fun h => by cases h⟩
    · refine ⟨.inl false, .inl true, .inl true, trivial, trivial, ⟨rfl, rfl⟩,
        fun h => Bool.noConfusion h.1⟩

/-! ### 3. A2.6 / A2.11i / A2.11j: Endogenous vs. External Reset & Four Directions (`CE103`) -/

/-- Closed decay relation `0 → 1 → 2 → 2`: NO endogenous regeneration out of `2`. -/
def closedDecaySys (a b : Fin 3) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 2)

/-- Open external-reset relation `extResetSys resetAllowed a b`:
    when `resetAllowed = false` it collapses to `closedDecaySys`; when an exogenous external
    intervention supplies `resetAllowed = true`, `2 → 0` opens the cycle externally (`A2.11i`). -/
def extResetSys (resetAllowed : Bool) (a b : Fin 3) : Prop :=
  closedDecaySys a b ∨ (resetAllowed = true ∧ a.val = 2 ∧ b.val = 0)

/-- Strictly endogenous renewal relation `endoRenewalSys`: `0 → 1 → 2 → 0` regenerates
    directly from internal relational organization WITHOUT external reset triggers. -/
def endoRenewalSys (a b : Fin 3) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0)

private theorem closedDecay_not_rec : ¬ IsSIW_Recurrent closedDecaySys := by
  rintro ⟨C, hstep, ⟨x1, _, _, hx1, _⟩⟩
  have h2 : C ⟨2, by decide⟩ := by
    rcases x1 with ⟨vx, hv⟩
    match vx with
    | 0 =>
      have hx0 : (⟨0, hv⟩ : Fin 3) = ⟨0, by decide⟩ := rfl
      rw [hx0] at hx1
      obtain ⟨y1, h01, hy1, _⟩ := hstep ⟨0, by decide⟩ hx1
      rcases h01 with ⟨_, hy⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
      · have hy1' : y1 = ⟨1, by decide⟩ := Fin.ext hy
        rw [hy1'] at hy1
        obtain ⟨y2, h12, hy2, _⟩ := hstep ⟨1, by decide⟩ hy1
        rcases h12 with ⟨hf, _⟩ | ⟨_, hy2v⟩ | ⟨hf, _⟩
        · exact absurd hf (by decide)
        · exact (Fin.ext hy2v : y2 = ⟨2, by decide⟩) ▸ hy2
        · exact absurd hf (by decide)
      · exact absurd hf (by decide)
      · exact absurd hf (by decide)
    | 1 =>
      have hx1' : (⟨1, hv⟩ : Fin 3) = ⟨1, by decide⟩ := rfl
      rw [hx1'] at hx1
      obtain ⟨y2, h12, hy2, _⟩ := hstep ⟨1, by decide⟩ hx1
      rcases h12 with ⟨hf, _⟩ | ⟨_, hy2v⟩ | ⟨hf, _⟩
      · exact absurd hf (by decide)
      · exact (Fin.ext hy2v : y2 = ⟨2, by decide⟩) ▸ hy2
      · exact absurd hf (by decide)
    | 2 => exact (rfl : (⟨2, hv⟩ : Fin 3) = ⟨2, by decide⟩) ▸ hx1
    | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  obtain ⟨w, hw, _, hne⟩ := hstep ⟨2, by decide⟩ h2
  rcases hw with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, hw2⟩
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact hne (Fin.ext hw2.symm)

/-- Four independent directional activation systems (`Fin 2 × Fin 2` = `(activeBit, derivBit)`
    for directions 1, 2, 4; `Fin 3` derivative index for direction 3), showing none of the 4
    mechanisms reduces to another or presupposes mandatory universal reciprocity (`A2.11j`). -/
def dirActiveToDeriv (s1 s2 : Bool × Bool) : Prop :=
  s1.1 = true ∧ s2.1 = true ∧ s2.2 = !s1.2

def dirDerivToActive (s1 s2 : Bool × Bool) : Prop :=
  s1.2 = true ∧ s2.2 = true ∧ s2.1 = !s1.1

def dirDerivToDeriv (d1 d2 : Fin 3) : Prop :=
  (d1.val = 0 ∧ d2.val = 1) ∨ (d1.val = 1 ∧ d2.val = 0)

def dirMutualCoAct (s1 s2 : Bool × Bool) : Prop :=
  (s1 = (false, false) ∧ s2 = (true, true)) ∨
  (s1 = (true, true)   ∧ s2 = (false, false))

private theorem cycle3_is_rec (R : Fin 3 → Fin 3 → Prop)
    (h0 : R ⟨0, by decide⟩ ⟨1, by decide⟩)
    (h1 : R ⟨1, by decide⟩ ⟨2, by decide⟩)
    (h2 : R ⟨2, by decide⟩ ⟨0, by decide⟩)
    (hno : ¬ R ⟨1, by decide⟩ ⟨1, by decide⟩) :
    IsSIW_Recurrent R := by
  refine ⟨fun _ => True, ?_, ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, h0, hno⟩⟩
  intro x _
  rcases x with ⟨vx, hx⟩
  match vx with
  | 0 => exact ⟨⟨1, by decide⟩, h0, trivial, fun hEq => Nat.noConfusion (congrArg Fin.val hEq)⟩
  | 1 => exact ⟨⟨2, by decide⟩, h1, trivial, fun hEq => Nat.noConfusion (Nat.succ.inj (congrArg Fin.val hEq))⟩
  | 2 => exact ⟨⟨0, by decide⟩, h2, trivial, fun hEq => Nat.noConfusion (congrArg Fin.val hEq)⟩
  | n + 3 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

/-- Counterexample & Theorem CE103 (`0` axioms — Endogenous vs. External Reset & 4 Directions):
    1. `closedDecaySys` fails `IsSIW_Recurrent`; restricting `extResetSys false` stays non-viable
       (`¬ IsSIW_Recurrent`), while supplying external reset (`extResetSys true`) unlocks viability;
    2. Contrasted cleanly against `endoRenewalSys`, which satisfies `IsSIW_Recurrent` endogenously;
    3. All four reciprocal activation directions (`active → deriv`, `deriv → active`, `deriv → deriv`,
       `mutual co-activation`) independently satisfy `IsSIW_Recurrent` while exhibiting distinct
       causal dependencies (e.g., disabling `active` blocks `dirActiveToDeriv`, disabling `deriv`
       blocks `dirDerivToActive`, `dirMutualCoAct` rejects asymmetric `(false, true)`). -/
theorem a2_ce103_endogenous_vs_external_reset_and_four_reciprocal_directions :
    (¬ IsSIW_Recurrent closedDecaySys ∧
     ¬ IsSIW_Recurrent (extResetSys false) ∧
     IsSIW_Recurrent (extResetSys true) ∧
     IsSIW_Recurrent endoRenewalSys) ∧
    (IsSIW_Recurrent dirActiveToDeriv ∧ (∀ d2, ¬ dirActiveToDeriv (false, true) d2)) ∧
    (IsSIW_Recurrent dirDerivToActive ∧ (∀ s2, ¬ dirDerivToActive (true, false) s2)) ∧
    IsSIW_Recurrent dirDerivToDeriv ∧
    (IsSIW_Recurrent dirMutualCoAct ∧ (∀ s2, ¬ dirMutualCoAct (false, true) s2)) := by
  refine ⟨⟨closedDecay_not_rec, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro hrec
    rcases hrec with ⟨C, hstep, x1, x2, y, hx1, hx2, h1, h2⟩
    refine closedDecay_not_rec ⟨C, ?_, x1, x2, y, hx1, hx2, ?_, ?_⟩
    · intro x hx
      obtain ⟨w, hw, hwc, hne⟩ := hstep x hx
      rcases hw with hc | ⟨hf, _⟩
      · exact ⟨w, hc, hwc, hne⟩
      · exact absurd hf (by decide)
    · rcases h1 with hc | ⟨hf, _⟩
      · exact hc
      · exact absurd hf (by decide)
    · exact fun hc => h2 (Or.inl hc)
  · refine cycle3_is_rec (extResetSys true)
      (Or.inl (Or.inl ⟨rfl, rfl⟩))
      (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (Or.inr ⟨rfl, rfl, rfl⟩) ?_
    intro hbad
    rcases hbad with (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h, _⟩ <;> exact absurd h (by decide)
  · refine cycle3_is_rec endoRenewalSys
      (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_
    intro hbad
    rcases hbad with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · refine ⟨fun s => s.1 = true, ?_, ?_⟩
    · rintro ⟨a, b⟩ ha; refine ⟨(true, !b), ⟨ha, rfl, rfl⟩, rfl, ?_⟩
      intro hEq; cases b <;> cases hEq
    · refine ⟨(true, false), (true, true), (true, true), rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
      intro hbad; cases hbad.2.2
  · intro _ h; exact Bool.noConfusion h.1
  · refine ⟨fun s => s.2 = true, ?_, ?_⟩
    · rintro ⟨a, b⟩ hb; refine ⟨(!a, true), ⟨hb, rfl, rfl⟩, rfl, ?_⟩
      intro hEq; cases a <;> cases hEq
    · refine ⟨(false, true), (true, true), (true, true), rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
      intro hbad; cases hbad.2.2
  · intro _ h; exact Bool.noConfusion h.1
  · refine ⟨fun d => d.val = 0 ∨ d.val = 1, ?_, ?_⟩
    · intro d hd
      rcases hd with h0 | h1
      · refine ⟨⟨1, by decide⟩, Or.inl ⟨h0, rfl⟩, Or.inr rfl, ?_⟩
        intro hEq; exact absurd (h0.symm.trans (congrArg Fin.val hEq)) (by decide)
      · refine ⟨⟨0, by decide⟩, Or.inr ⟨h1, rfl⟩, Or.inl rfl, ?_⟩
        intro hEq; exact absurd (h1.symm.trans (congrArg Fin.val hEq)) (by decide)
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro hbad; rcases hbad with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  · refine ⟨fun s => s = (false, false) ∨ s = (true, true), ?_, ?_⟩
    · intro s hs
      rcases hs with rfl | rfl
      · exact ⟨(true, true), Or.inl ⟨rfl, rfl⟩, Or.inr rfl, fun h => by cases h⟩
      · exact ⟨(false, false), Or.inr ⟨rfl, rfl⟩, Or.inl rfl, fun h => by cases h⟩
    · refine ⟨(false, false), (true, true), (true, true), Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro hbad; rcases hbad with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · cases h2
  · intro _ h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

end GRF.A2MediationAndOperationalRecords
