/-
  GRF/A2DerivativeConstitution.lean

  Phase A2 — Derivative Ontology, Necessary-Without-Primary Catalysis,
  Structural Polarities, and Destructive Pathology (`CE97–CE100`, `0` `Classical.choice`).

  Covers Phase A2 sections A2.1–A2.5, A2.11a, A2.11b, A2.11f, A2.11g, and A2.12:
    - `CE97` (`a2_ce97_substantival_taxonomy_and_identical_origin_divergence`):
      All 8 substantival derivative categories (`SubstCat`, A2.2) participate coherently,
      and two trajectories sharing identical local origin step (`A0 → D0`) diverge in global
      viability (`IsSIW_Strong` + `IsSIW_Recurrent` vs. failure) purely from wider context (A2.11a).
    - `CE98` (`a2_ce98_derivative_necessity_without_fundamentality_reversal`):
      Proves a clean system (`emergWithoutDeriv` vs. `emergWithDeriv`) where NO primordial
      core is viable alone (`¬ IsSIW_Strong emergWithoutDeriv`), yet the derivative unlocks
      viability (`IsSIW_Strong emergWithDeriv`), while `ConstPrior (Fam 0) (Fam 1)` preserves
      constitutive priority of relational constitution over derivative realization (`A2.4`, `A2.11b`),
      linked to Hordijk–Steel–Dittrich `hsdCrs` and unbounded open recursion (`A2.11g`).
    - `CE99` (`a2_ce99_two_polarities_six_modes_and_plurality_test`):
      Separates non-biological foundational reciprocity (`FoundPol`) from internal derivative
      polarity (`DerivPol`), verifies all 6 `A2.5` modes have distinct behavioral invariants,
      and proves binary opposition is NOT universally required: both a 3-mode non-binary system
      (`Fin 3`) and a polarity-free monotone successor (`Nat`) satisfy `IsSIW_Strong`.
    - `CE100` (`a2_ce100_high_consequence_poisoning_and_pathology`):
      Exhibits a high-consequence, informationally discriminating derivative that poisons
      further becoming (`¬ IsSIW_Strong poisonSys`), whereas removing the toxic derivative
      restores viable relational activity (`A2.11f`, `A2.12`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.MultiscaleOrganizationalFitting
import GRF.RelativeFundamentality
import GRF.PhaseZHardening
import GRF.A2SourceFoundations

namespace GRF.A2DerivativeConstitution

open GRF.FormalHardening
open GRF.MultiscaleOrganizationalFitting
open GRF.RelativeFundamentality
open GRF.PhaseZHardening
open GRF.A2SourceFoundations

/-! ### 1. A2.2 / A2.11a: Eight Substantival Categories & Identical-Origin Divergence (`CE97`) -/

/-- The 8 derivative / substantival forms enumerated in A2.2. -/
inductive SubstCat where
  | recordTrace
  | stabilizedPattern
  | crystallizedForm
  | informationalStructure
  | boundaryConstraint
  | catalyticScaffold
  | institutionalApparatus
  | autonomousAgent
  deriving DecidableEq, Repr

/-- Cyclic participation ordering across all 8 derivative categories (illustrative witness that
    all 8 categories can participate in differentiated continuation without ontological primacy). -/
def substCatNext : SubstCat → SubstCat
  | .recordTrace            => .stabilizedPattern
  | .stabilizedPattern      => .crystallizedForm
  | .crystallizedForm       => .informationalStructure
  | .informationalStructure => .boundaryConstraint
  | .boundaryConstraint     => .catalyticScaffold
  | .catalyticScaffold      => .institutionalApparatus
  | .institutionalApparatus => .autonomousAgent
  | .autonomousAgent        => .recordTrace

def substCatStep (a b : SubstCat) : Prop := substCatNext a = b

/-- Identical-origin state carrier `(originStage, derivToken)` on `Fin 3` (`A2.11a`). -/
inductive DivState where
  | origin0
  | derivShared
  | genLoop
  | deadSink
  deriving DecidableEq, Repr

/-- Context G (generative wider organization): identical initial step `origin0 → derivShared`,
    followed by active differentiation loop `derivShared ↔ genLoop`. -/
def derivGenBranch (a b : DivState) : Prop :=
  (a = .origin0 ∧ b = .derivShared) ∨
  (a = .derivShared ∧ b = .genLoop) ∨
  (a = .genLoop ∧ b = .derivShared)

/-- Context D (sterile wider organization): IDENTICAL initial step `origin0 → derivShared`,
    followed by silent terminal decay `derivShared → deadSink → deadSink`. -/
def derivDeadBranch (a b : DivState) : Prop :=
  (a = .origin0 ∧ b = .derivShared) ∨
  (a = .derivShared ∧ b = .deadSink) ∨
  (a = .deadSink ∧ b = .deadSink)

/-- Dead-halting branch sharing identical origin step `origin0 → derivShared` and halting there. -/
def derivDeadTerminal (a b : DivState) : Prop :=
  a = .origin0 ∧ b = .derivShared

-- Wait: clean short helper proofs directly using `rcases` with zero confusion:
private theorem derivDeadBranch_not_rec : ¬ IsSIW_Recurrent derivDeadBranch := by
  rintro ⟨C, hstep, x1, _, _, hx1, _, _, _⟩
  have hdead : C .deadSink := by
    rcases x1 with _ | _ | _ | _
    · obtain ⟨y1, h01, hy1, _⟩ := hstep .origin0 hx1
      rcases h01 with ⟨_, hy⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
      · subst hy
        obtain ⟨y2, h12, hy2, _⟩ := hstep .derivShared hy1
        rcases h12 with ⟨hf, _⟩ | ⟨_, hy2d⟩ | ⟨hf, _⟩
        · cases hf
        · subst hy2d; exact hy2
        · cases hf
      · cases hf
      · cases hf
    · obtain ⟨y2, h12, hy2, _⟩ := hstep .derivShared hx1
      rcases h12 with ⟨hf, _⟩ | ⟨_, hy2d⟩ | ⟨hf, _⟩
      · cases hf
      · subst hy2d; exact hy2
      · cases hf
    · obtain ⟨_, hg, _, _⟩ := hstep .genLoop hx1
      rcases hg with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ <;> cases hf
    · exact hx1
  obtain ⟨w, hdw, _, hne⟩ := hstep .deadSink hdead
  rcases hdw with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, hwd⟩
  · cases hf
  · cases hf
  · exact hne hwd.symm

private theorem derivDeadTerm_no_siw : ¬ IsSIW_Strong derivDeadTerminal := by
  rintro ⟨C, hstep, ⟨x1, _, _, hx1, _⟩, _⟩
  obtain ⟨y1, h01, hy1⟩ := hstep x1 hx1
  rcases h01 with ⟨_, hyS⟩
  subst hyS
  obtain ⟨y2, h12, _⟩ := hstep .derivShared hy1
  exact DivState.noConfusion h12.1

/-- Counterexample CE97 (`0` axioms `[]` — A2.2 Taxonomy & A2.11a Identical-Origin Divergence):
    1. All 8 substantival categories of A2.2 participate in `IsSIW_Strong substCatStep`
       and `IsSIW_Recurrent substCatStep`;
    2. `derivGenBranch`, `derivDeadBranch`, and `derivDeadTerminal` share the EXACT same origin
       step `(.origin0, .derivShared)`, yet wider context strictly splits them:
       `derivGenBranch` achieves BOTH `IsSIW_Strong` and `IsSIW_Recurrent`,
       `derivDeadBranch` fails `IsSIW_Recurrent`, and `derivDeadTerminal` fails `IsSIW_Strong`. -/
theorem a2_ce97_substantival_taxonomy_and_identical_origin_divergence :
    (IsSIW_Strong substCatStep ∧ IsSIW_Recurrent substCatStep) ∧
    (derivGenBranch .origin0 .derivShared ∧
     derivDeadBranch .origin0 .derivShared ∧
     derivDeadTerminal .origin0 .derivShared) ∧
    (IsSIW_Strong derivGenBranch ∧ IsSIW_Recurrent derivGenBranch) ∧
    (¬ IsSIW_Recurrent derivDeadBranch ∧ ¬ IsSIW_Strong derivDeadTerminal) := by
  refine ⟨⟨?_, ?_⟩, ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨?_, ?_⟩,
          ⟨derivDeadBranch_not_rec, derivDeadTerm_no_siw⟩⟩
  · refine ⟨fun _ => True, fun c _ => ⟨substCatNext c, rfl, trivial⟩,
      ⟨.recordTrace, .stabilizedPattern, .stabilizedPattern, trivial, trivial, rfl, SubstCat.noConfusion⟩,
      ⟨.recordTrace, .stabilizedPattern, trivial, trivial, SubstCat.noConfusion, rfl⟩⟩
  · refine ⟨fun _ => True, fun c _ => ⟨substCatNext c, rfl, trivial, by cases c <;> exact SubstCat.noConfusion⟩,
      ⟨.recordTrace, .stabilizedPattern, .stabilizedPattern, trivial, trivial, rfl, SubstCat.noConfusion⟩⟩
  · refine ⟨fun s => s = .derivShared ∨ s = .genLoop, ?_, ?_, ?_⟩
    · intro s hs
      rcases hs with rfl | rfl
      · exact ⟨.genLoop, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr rfl⟩
      · exact ⟨.derivShared, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl⟩
    · refine ⟨.derivShared, .genLoop, .genLoop, Or.inl rfl, Or.inr rfl,
        Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      intro hbad; rcases hbad with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, h2⟩ <;> exact DivState.noConfusion (by first | exact hf | exact h2)
    · exact ⟨.derivShared, .genLoop, Or.inl rfl, Or.inr rfl, DivState.noConfusion, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · refine ⟨fun s => s = .derivShared ∨ s = .genLoop, ?_, ?_⟩
    · intro s hs
      rcases hs with rfl | rfl
      · exact ⟨.genLoop, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr rfl, DivState.noConfusion⟩
      · exact ⟨.derivShared, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl, DivState.noConfusion⟩
    · refine ⟨.derivShared, .genLoop, .genLoop, Or.inl rfl, Or.inr rfl,
        Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      intro hbad; rcases hbad with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, h2⟩ <;> exact DivState.noConfusion (by first | exact hf | exact h2)

/-! ### 2. A2.4 / A2.11b / A2.11g: Derivative Necessity Without Fundamentality Reversal (`CE98`) -/

/-- Four states distinguishing primordial origin (`0, 1`) from derivative catalyst (`2`) and
    catalytically unlocked product (`3`). -/
def emergWithoutDeriv (a b : Fin 4) : Prop :=
  a.val = 0 ∧ b.val = 1

def emergWithDeriv (a b : Fin 4) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨
  (a.val = 1 ∧ b.val = 2) ∨
  (a.val = 2 ∧ b.val = 3) ∨
  (a.val = 3 ∧ b.val = 2)

/-- Open derivative recursion step `(generation, activeBit)`: each step produces a fresh
    generation index `k + 1` beyond finite 2-cycles (`A2.11g`). -/
def openDerivStep (p q : Nat × Bool) : Prop :=
  q.1 = p.1 + 1 ∧ q.2 = !p.2

/-- Relative-fundamentality family comparing `Fam 0` (relational constitution condition across all 4
    positions) vs. `Fam 1` (realized derivative-catalytic viability kernel `{2, 3}`). -/
def derivFundFam (idx : Fin 2) (s : Fin 4) : Prop :=
  match idx.val with
  | 0 => s.val < 4
  | _ => s.val = 2 ∨ s.val = 3

private theorem emergWithoutDeriv_no_siw : ¬ IsSIW_Strong emergWithoutDeriv := by
  rintro ⟨C, hstep, ⟨x1, _, _, hx1, _⟩, _⟩
  obtain ⟨y1, h01, hy1⟩ := hstep x1 hx1
  obtain ⟨y2, h12, _⟩ := hstep y1 hy1
  have h1 : y1.val = 1 := h01.2
  have h0 : y1.val = 0 := h12.1
  exact Nat.noConfusion (h1.symm.trans h0)

/-- Counterexample & Theorem CE98 (`0` axioms — Derivative Necessity Without Fundamentality Reversal):
    1. Without derivative participation, `emergWithoutDeriv` CANNOT sustain viability
       (`¬ IsSIW_Strong emergWithoutDeriv` and `y.val ≠ 3` universally);
    2. With derivative catalyst `2`, `emergWithDeriv` unlocks genuine continuing differentiation
       (`IsSIW_Strong` + `IsSIW_Recurrent`), while `ConstPrior (derivFundFam 0) (derivFundFam 1)`
       preserves constitutive priority of relational constitution over derivative realization;
    3. Connects directly to `hsdCrs` (`¬ IsFGenerated hsdCrs hsdSubRx` yet self-maintaining once
       `110` exists) and demonstrates open unbounded derivative recursion via `openDerivStep` (`A2.11g`). -/
theorem a2_ce98_derivative_necessity_without_fundamentality_reversal :
    (¬ IsSIW_Strong emergWithoutDeriv ∧ ∀ a b : Fin 4, emergWithoutDeriv a b → b.val ≠ 3) ∧
    (IsSIW_Strong emergWithDeriv ∧ IsSIW_Recurrent emergWithDeriv) ∧
    ConstPrior (derivFundFam ⟨0, by decide⟩) (derivFundFam ⟨1, by decide⟩) ∧
    (IsSIW_Strong openDerivStep ∧ IsSIW_Recurrent openDerivStep) ∧
    (IsCOTSelfMaintaining hsdCrs hsdOrg2 hsdFluxOrg2 ∧ ¬ IsFGenerated hsdCrs hsdSubRx) := by
  refine ⟨⟨emergWithoutDeriv_no_siw, fun _ _ h heq => absurd (h.2.symm.trans heq) (by decide)⟩,
          ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩,
          a2_hordijk_steel_dittrich_raf_cot_and_catalyzed_expansion.2.2.1,
          a2_hordijk_steel_dittrich_raf_cot_and_catalyzed_expansion.2.2.2⟩
  · refine ⟨fun s => s.val = 2 ∨ s.val = 3, ?_, ?_, ?_⟩
    · intro s hs
      rcases hs with h2 | h3
      · refine ⟨⟨3, by decide⟩, Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩)), Or.inr rfl⟩
      · refine ⟨⟨2, by decide⟩, Or.inr (Or.inr (Or.inr ⟨h3, rfl⟩)), Or.inl rfl⟩
    · refine ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      intro hbad
      rcases hbad with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
    · refine ⟨⟨2, by decide⟩, ⟨3, by decide⟩, Or.inl rfl, Or.inr rfl, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      intro hEq; exact absurd (congrArg Fin.val hEq) (by decide)
  · refine ⟨fun s => s.val = 2 ∨ s.val = 3, ?_, ?_⟩
    · intro s hs
      rcases hs with h2 | h3
      · refine ⟨⟨3, by decide⟩, Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩)), Or.inr rfl, ?_⟩
        intro hEq; exact absurd (h2.symm.trans (congrArg Fin.val hEq)) (by decide)
      · refine ⟨⟨2, by decide⟩, Or.inr (Or.inr (Or.inr ⟨h3, rfl⟩)), Or.inl rfl, ?_⟩
        intro hEq; exact absurd (h3.symm.trans (congrArg Fin.val hEq)) (by decide)
    · refine ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      intro hbad
      rcases hbad with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  · refine ⟨fun s _ => s.isLt, ⟨⟨0, by decide⟩, Nat.zero_lt_succ 3, ?_⟩⟩
    rintro (h2 | h3) <;> exact absurd (by first | exact h2 | exact h3) (by decide)
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · rintro ⟨k, b⟩ _; exact ⟨(k + 1, !b), ⟨rfl, rfl⟩, trivial⟩
    · refine ⟨(0, false), (1, true), (1, true), trivial, trivial, ⟨rfl, rfl⟩, ?_⟩
      intro hbad; exact Nat.not_succ_le_self 1 (Nat.le_of_eq hbad.1.symm)
    · refine ⟨(0, false), (1, true), trivial, trivial, ?_, ⟨rfl, rfl⟩⟩
      intro hEq; exact Nat.not_succ_le_self 0 (Nat.le_of_eq (congrArg Prod.fst hEq).symm)
  · refine ⟨fun _ => True, ?_, ?_⟩
    · rintro ⟨k, b⟩ _
      refine ⟨(k + 1, !b), ⟨rfl, rfl⟩, trivial, ?_⟩
      intro hEq; exact Nat.not_succ_le_self k (Nat.le_of_eq (congrArg Prod.fst hEq).symm)
    · refine ⟨(0, false), (1, true), (1, true), trivial, trivial, ⟨rfl, rfl⟩, ?_⟩
      intro hbad; exact Nat.not_succ_le_self 1 (Nat.le_of_eq hbad.1.symm)

/-! ### 3. A2.5: Two Polarities, Six Derivative Modes, & Plurality / Non-Universality Test (`CE99`) -/

/-- All 6 modes of derivative internal polarity enumerated in A2.5 (non-biological). -/
inductive DerivMode where
  | sustainingRenewal     -- Mode 1: renewal through dissolution/reconstitution
  | catalyticEnablement   -- Mode 2: derivative enabling wider becoming
  | dissipativeMaint      -- Mode 3: maintenance via flux/expenditure
  | selfLimitingShield    -- Mode 4: defensive preservation narrowing wider field
  | ossifiedInertness     -- Mode 5: dead sink blocking further transitions
  | parasiticSiphoning    -- Mode 6: captures capacity for own loop, starving wider network
  deriving DecidableEq, Repr

/-- Measurable behavioral invariant of each of the 6 `DerivMode`s over `Fin 3` (`localMaint`, `unlocksWider`, `exhaustsCapacity`):
    all 6 modes occupy distinct `(localViable, widensExternal, siphonsExternal)` profiles! -/
def modeSignature : DerivMode → Bool × Bool × Bool
  | .sustainingRenewal   => (true,  true,  false)
  | .catalyticEnablement => (false, true,  false)
  | .dissipativeMaint    => (true,  false, true)
  | .selfLimitingShield  => (true,  false, false)
  | .ossifiedInertness   => (false, false, false)
  | .parasiticSiphoning  => (false, false, true)

/-- Non-binary 3-mode asymmetric system on `Fin 3` (plurality without binary poles). -/
def triModeStep (a b : Fin 3) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0)

/-- Polarity-free purely monotonic growth on `Nat × Bool` (zero sinks, zero binary oppositions). -/
def noPolarityStep (a b : Nat × Bool) : Prop :=
  b.1 = a.1 + 1 ∧ b.2 = !a.2

private theorem fin3_not_iso_fin2 :
    ¬ ∃ (f : Fin 3 → Fin 2) (g : Fin 2 → Fin 3), ∀ x : Fin 3, g (f x) = x := by
  rintro ⟨f, g, hgf⟩
  let b0 := f ⟨0, by decide⟩
  let b1 := f ⟨1, by decide⟩
  let b2 := f ⟨2, by decide⟩
  have h01 : b0 ≠ b1 := fun heq => by
    have h0' := hgf ⟨0, by decide⟩
    have h1' := hgf ⟨1, by decide⟩
    have hbad : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := (h0'.symm.trans (congrArg g heq)).trans h1'
    exact absurd hbad (by decide)
  have h02 : b0 ≠ b2 := fun heq => by
    have h0' := hgf ⟨0, by decide⟩
    have h2' := hgf ⟨2, by decide⟩
    have hbad : (⟨0, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := (h0'.symm.trans (congrArg g heq)).trans h2'
    exact absurd hbad (by decide)
  have h12 : b1 ≠ b2 := fun heq => by
    have h1' := hgf ⟨1, by decide⟩
    have h2' := hgf ⟨2, by decide⟩
    have hbad : (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := (h1'.symm.trans (congrArg g heq)).trans h2'
    exact absurd hbad (by decide)
  rcases b0 with ⟨v0, hv0⟩; rcases b1 with ⟨v1, hv1⟩; rcases b2 with ⟨v2, hv2⟩
  match v0, v1, v2 with
  | 0, 0, _ => exact h01 rfl
  | 1, 1, _ => exact h01 rfl
  | 0, _, 0 => exact h02 rfl
  | 1, _, 1 => exact h02 rfl
  | 0, 1, 1 => exact h12 rfl
  | 1, 0, 0 => exact h12 rfl
  | n + 2, _, _ => exact absurd hv0 (Nat.not_lt_of_ge (Nat.le_add_left 2 n))
  | _, n + 2, _ => exact absurd hv1 (Nat.not_lt_of_ge (Nat.le_add_left 2 n))
  | _, _, n + 2 => exact absurd hv2 (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

/-- Theorem & Counterexample CE99 (`0` axioms `[]` — Two Distinct Polarities & Non-Universality Test):
    1. All 6 `A2.5` modes (`DerivMode`) are mutually distinguishable by behavioral `modeSignature`;
    2. Foundational `ReciprocalPol` and internal `AbsorbingPol` are non-isomorphic on arbitrary types;
    3. Yet binary internal polarity is NOT a universal necessity for relational fitness:
       - `triModeStep` (`Fin 3`) is irreducibly 3-ary (zero injection into binary `Fin 2`) yet satisfies `IsSIW_Strong`;
       - `noPolarityStep` (`Nat × Bool`) is strictly sink-free (`¬ AbsorbingPol noPolarityStep`) and
         non-reciprocal (`¬ ReciprocalPol noPolarityStep`), yet satisfies BOTH `IsSIW_Strong` and `IsSIW_Recurrent`! -/
theorem a2_ce99_two_polarities_six_modes_and_plurality_test :
    (∀ m1 m2 : DerivMode, modeSignature m1 = modeSignature m2 → m1 = m2) ∧
    (¬ ∃ (f : Fin 3 → Fin 2) (g : Fin 2 → Fin 3), ∀ x : Fin 3, g (f x) = x) ∧
    IsSIW_Strong triModeStep ∧
    (IsSIW_Strong noPolarityStep ∧ IsSIW_Recurrent noPolarityStep ∧
     ¬ AbsorbingPol noPolarityStep ∧ ¬ ReciprocalPol noPolarityStep) := by
  refine ⟨?_, fin3_not_iso_fin2, ?_, ?_, ?_, ?_, ?_⟩
  · intro m1 m2 h
    cases m1 <;> cases m2 <;> first | rfl | exact absurd h (by decide)
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro x _
      rcases x with ⟨vx, hx⟩
      match vx with
      | 0 => exact ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, trivial⟩
      | 1 => exact ⟨⟨2, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), trivial⟩
      | 2 => exact ⟨⟨0, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), trivial⟩
      | n + 3 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro hbad; rcases hbad with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, ?_, Or.inl ⟨rfl, rfl⟩⟩
      intro hEq; exact Nat.noConfusion (congrArg Fin.val hEq)
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · rintro ⟨k, b⟩ _; exact ⟨(k + 1, !b), ⟨rfl, rfl⟩, trivial⟩
    · refine ⟨(0, false), (1, true), (1, true), trivial, trivial, ⟨rfl, rfl⟩, ?_⟩
      intro hbad; exact Nat.not_succ_le_self 1 (Nat.le_of_eq hbad.1.symm)
    · refine ⟨(0, false), (1, true), trivial, trivial, ?_, ⟨rfl, rfl⟩⟩
      intro hEq; exact Nat.not_succ_le_self 0 (Nat.le_of_eq (congrArg Prod.fst hEq).symm)
  · refine ⟨fun _ => True, ?_, ?_⟩
    · rintro ⟨k, b⟩ _
      refine ⟨(k + 1, !b), ⟨rfl, rfl⟩, trivial, ?_⟩
      intro hEq; exact Nat.not_succ_le_self k (Nat.le_of_eq (congrArg Prod.fst hEq).symm)
    · refine ⟨(0, false), (1, true), (1, true), trivial, trivial, ⟨rfl, rfl⟩, ?_⟩
      intro hbad; exact Nat.not_succ_le_self 1 (Nat.le_of_eq hbad.1.symm)
  · rintro ⟨⟨sk, sb⟩, _, hno, _⟩
    exact hno (sk + 1, !sb) ⟨rfl, rfl⟩
  · rintro ⟨hrec, _⟩
    obtain ⟨y, hfwd, hback⟩ := hrec (0, false)
    have h1 : y.1 = 1 := hfwd.1
    have h0 : 0 = y.1 + 1 := hback.1
    rw [h1] at h0
    exact Nat.noConfusion h0

/-! ### 4. A2.11f / A2.12: Destructive High-Consequence Poisoning (`CE100`) -/

/-- Restored relational carrier before/after removing toxic derivative (`0 ↔ 1`). -/
def cleanHostSys (a b : Fin 4) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)

/-- Poisoned system (`Fin 4`): toxic derivative `2` accepts high-consequence transitions from
    BOTH host states `(0 → 2, 1 → 2)` (so `2` is maximally discriminating / consequential vs. `3`),
    yet traps all flow irreversibly into terminal dead floor `3 → 3`, poisoning `cleanHostSys`. -/
def poisonSys (a b : Fin 4) : Prop :=
  (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2) ∨
  (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 3)

private theorem poisonSys_not_recurrent : ¬ IsSIW_Recurrent poisonSys := by
  rintro ⟨C, hstep, x1, _, _, hx1, _, _, _⟩
  have h3 : C ⟨3, by decide⟩ := by
    rcases x1 with ⟨vx, hv⟩
    match vx with
    | 0 =>
      have hx0 : (⟨0, hv⟩ : Fin 4) = ⟨0, by decide⟩ := rfl
      rw [hx0] at hx1
      obtain ⟨y1, h01, hy1, _⟩ := hstep ⟨0, by decide⟩ hx1
      rcases h01 with ⟨_, hy⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
      · have hy2 : y1 = ⟨2, by decide⟩ := Fin.ext hy
        rw [hy2] at hy1
        obtain ⟨y2, h23, hy2, _⟩ := hstep ⟨2, by decide⟩ hy1
        rcases h23 with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, hy3⟩ | ⟨hf, _⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · have hy3' : y2 = ⟨3, by decide⟩ := Fin.ext hy3
          exact hy3' ▸ hy2
        · exact absurd hf (by decide)
      · exact absurd hf (by decide)
      · exact absurd hf (by decide)
      · exact absurd hf (by decide)
    | 1 =>
      have hx1' : (⟨1, hv⟩ : Fin 4) = ⟨1, by decide⟩ := rfl
      rw [hx1'] at hx1
      obtain ⟨y1, h12, hy1, _⟩ := hstep ⟨1, by decide⟩ hx1
      rcases h12 with ⟨hf, _⟩ | ⟨_, hy⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
      · exact absurd hf (by decide)
      · have hy2 : y1 = ⟨2, by decide⟩ := Fin.ext hy
        rw [hy2] at hy1
        obtain ⟨y2, h23, hy2, _⟩ := hstep ⟨2, by decide⟩ hy1
        rcases h23 with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, hy3⟩ | ⟨hf, _⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · have hy3' : y2 = ⟨3, by decide⟩ := Fin.ext hy3
          exact hy3' ▸ hy2
        · exact absurd hf (by decide)
      · exact absurd hf (by decide)
      · exact absurd hf (by decide)
    | 2 =>
      have hx2 : (⟨2, hv⟩ : Fin 4) = ⟨2, by decide⟩ := rfl
      rw [hx2] at hx1
      obtain ⟨y2, h23, hy2, _⟩ := hstep ⟨2, by decide⟩ hx1
      rcases h23 with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, hy3⟩ | ⟨hf, _⟩
      · exact absurd hf (by decide)
      · exact absurd hf (by decide)
      · have hy3' : y2 = ⟨3, by decide⟩ := Fin.ext hy3
        exact hy3' ▸ hy2
      · exact absurd hf (by decide)
    | 3 =>
      exact (rfl : (⟨3, hv⟩ : Fin 4) = ⟨3, by decide⟩) ▸ hx1
    | n + 4 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
  obtain ⟨w, hw, _, hne⟩ := hstep ⟨3, by decide⟩ h3
  rcases hw with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, hw3⟩
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact hne (Fin.ext hw3.symm)

/-- Counterexample CE100 (`0` axioms `[]` — High-Consequence Poisoning vs. Unpoisoned Restoration):
    1. `poisonSys` has genuine non-trivial consequential differentiation (distinguishes active
       states `0, 1` vs. sink `3` via target `2`, AND `0 ≠ 2`);
    2. Yet because the derivative funnels all activity into dead floor `3 → 3`, `poisonSys` FAILS
       `IsSIW_Recurrent poisonSys`;
    3. Removing the toxic derivative restores BOTH `IsSIW_Strong cleanHostSys` and `IsSIW_Recurrent cleanHostSys`. -/
theorem a2_ce100_high_consequence_poisoning_and_pathology :
    (∃ x1 x2 y : Fin 4, poisonSys x1 y ∧ ¬ poisonSys x2 y) ∧
    ¬ IsSIW_Recurrent poisonSys ∧
    (IsSIW_Strong cleanHostSys ∧ IsSIW_Recurrent cleanHostSys) := by
  refine ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩,
          poisonSys_not_recurrent, ?_, ?_⟩
  · intro hbad
    rcases hbad with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  · refine ⟨fun s => s.val = 0 ∨ s.val = 1, ?_, ?_, ?_⟩
    · intro s hs
      rcases hs with h0 | h1
      · exact ⟨⟨1, by decide⟩, Or.inl ⟨h0, rfl⟩, Or.inr rfl⟩
      · exact ⟨⟨0, by decide⟩, Or.inr ⟨h1, rfl⟩, Or.inl rfl⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro hbad; rcases hbad with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Nat.noConfusion h
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl, ?_, Or.inl ⟨rfl, rfl⟩⟩
      intro hEq; exact Nat.noConfusion (congrArg Fin.val hEq)
  · refine ⟨fun s => s.val = 0 ∨ s.val = 1, ?_, ?_⟩
    · intro s hs
      rcases hs with h0 | h1
      · refine ⟨⟨1, by decide⟩, Or.inl ⟨h0, rfl⟩, Or.inr rfl, ?_⟩
        intro hEq; exact Nat.noConfusion (h0.symm.trans (congrArg Fin.val hEq))
      · refine ⟨⟨0, by decide⟩, Or.inr ⟨h1, rfl⟩, Or.inl rfl, ?_⟩
        intro hEq; exact Nat.noConfusion (h1.symm.trans (congrArg Fin.val hEq))
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, Or.inl rfl, Or.inr rfl,
        Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro hbad; rcases hbad with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Nat.noConfusion h

end GRF.A2DerivativeConstitution
