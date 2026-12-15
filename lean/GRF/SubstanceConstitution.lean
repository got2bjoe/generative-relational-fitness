/-
  GRF/SubstanceConstitution.lean

  Phase C2 (Corrected) — The Constitution of Substance Through Unified Compositional
  Participation (`C2.1–C2.3`, `CE121–CE123`).

  Replaces the prior two-relation carrier classification model (`fit`/`art` over an
  assumed fixed carrier) with ONE unified structure of compositional participation:
  Typed Port-Contraction (`PortProfile k`, `FitsAt`, `contract`, and inductive
  derivations `RawTerm`/`ValidTerm` over a base repertoire), grounded in Lewis/Pauling
  donor-acceptor chemical valence and Baez-Pollard open reaction composition.

  From this single compositional structure:
    - Relational fitting (`FitsAt` / `Fits`) emerges as modal donor-acceptor
      compatibility across unrealized AND realized possibilities (not equated with
      actual articulation under linear resource conservation);
    - Processual articulation (`ValidTerm.comp`, `contract`) emerges as actual
      channel contraction consuming one donor and one acceptor port;
    - Derivative substantial manifestation (`IsDerivedSubstance`) is derived strictly
      through composition producing a novel multi-step interface profile absent from
      the elementary base repertoire, WITHOUT `hasForm : Bool` and WITHOUT assuming
      persistence, recurrence, or subsequent activity;
    - Strict invariance of `IsDerivedSubstance` under full contextual
      indistinguishability `CtxIndist` and its canonical lift to `SubstanceQuot`
      are machine-verified with zero `Classical.choice`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.SubstanceConstitution

/-- Single interface signature over `k` selective port types (`donor` and `acceptor`
    multiplicities, modeling chemical donor-acceptor / valence bonding sites). -/
structure PortProfile (k : Nat) where
  donor : Fin k → Nat
  acceptor : Fin k → Nat

/-- Relational fitting at channel `c`: modal compatibility requiring an available
    donor on `p` and an available acceptor on `q`. -/
def FitsAt {k : Nat} (p q : PortProfile k) (c : Fin k) : Prop :=
  0 < p.donor c ∧ 0 < q.acceptor c

/-- Relational fitting across any shared port type. -/
def Fits {k : Nat} (p q : PortProfile k) : Prop :=
  ∃ c : Fin k, FitsAt p q c

/-- Processual articulation law (single channel contraction): bonding one donor on `p`
    with one acceptor on `q` at channel `c` produces a new external interface whose
    residual bond counts follow conservation minus the consumed bond pair. -/
def contract {k : Nat} (p q : PortProfile k) (c : Fin k) : PortProfile k where
  donor := fun u => if u.val = c.val then p.donor c + q.donor c - 1 else p.donor u + q.donor u
  acceptor := fun u => if u.val = c.val then p.acceptor c + q.acceptor c - 1 else p.acceptor u + q.acceptor u

/-- Inductive compositional derivation trees over an elementary base repertoire `Base`. -/
inductive RawTerm (k : Nat) (Base : Type u) where
  | atom : Base → RawTerm k Base
  | comp : RawTerm k Base → RawTerm k Base → Fin k → RawTerm k Base
  deriving DecidableEq, Repr

/-- External interface profile realized by a derivation tree `t`. -/
def evalIface {k : Nat} {Base : Type u}
    (baseIface : Base → PortProfile k) : RawTerm k Base → PortProfile k
  | .atom b => baseIface b
  | .comp t₁ t₂ c => contract (evalIface baseIface t₁) (evalIface baseIface t₂) c

/-- Compositional admissibility (`ValidTerm`): elementary items are given, and a composite
    step `.comp t₁ t₂ c` is valid iff both parts are valid and relationally fit at `c`. -/
inductive ValidTerm {k : Nat} {Base : Type u}
    (baseIface : Base → PortProfile k) : RawTerm k Base → Prop where
  | atom (b : Base) : ValidTerm baseIface (.atom b)
  | comp {t₁ t₂ : RawTerm k Base} {c : Fin k} :
      ValidTerm baseIface t₁ →
      ValidTerm baseIface t₂ →
      FitsAt (evalIface baseIface t₁) (evalIface baseIface t₂) c →
      ValidTerm baseIface (.comp t₁ t₂ c)

/-- Multi-step behavioral test: can interface `p` donate at least `m` times on channel `c`? -/
def CanBindDonors {k : Nat} (p : PortProfile k) (c : Fin k) (m : Nat) : Prop :=
  m ≤ p.donor c

/-- Multi-step behavioral test: can interface `p` accept at least `m` times on channel `c`? -/
def CanBindAcceptors {k : Nat} (p : PortProfile k) (c : Fin k) (m : Nat) : Prop :=
  m ≤ p.acceptor c

/-- Behavioral contextual indistinguishability across all multi-step channel capacities. -/
def CtxIndist {k : Nat} (p q : PortProfile k) : Prop :=
  ∀ (c : Fin k) (m : Nat),
    (CanBindDonors p c m ↔ CanBindDonors q c m) ∧
    (CanBindAcceptors p c m ↔ CanBindAcceptors q c m)

/-- Constructive behavioral apartness witness between two interface profiles. -/
def CtxApart {k : Nat} (p q : PortProfile k) : Prop :=
  ∃ (c : Fin k) (m : Nat),
    ¬ ((CanBindDonors p c m ↔ CanBindDonors q c m) ∧
       (CanBindAcceptors p c m ↔ CanBindAcceptors q c m))

theorem ctxIndist_refl {k : Nat} (p : PortProfile k) : CtxIndist p p :=
  fun _ _ => ⟨Iff.rfl, Iff.rfl⟩

theorem ctxIndist_symm {k : Nat} {p q : PortProfile k}
    (h : CtxIndist p q) : CtxIndist q p :=
  fun c m => ⟨(h c m).1.symm, (h c m).2.symm⟩

theorem ctxIndist_trans {k : Nat} {p q r : PortProfile k}
    (hpq : CtxIndist p q) (hqr : CtxIndist q r) : CtxIndist p r :=
  fun c m => ⟨(hpq c m).1.trans (hqr c m).1, (hpq c m).2.trans (hqr c m).2⟩

theorem ctxApart_of_ctxIndist_left {k : Nat} {p q r : PortProfile k}
    (hpq : CtxIndist p q) (hpr : CtxApart p r) : CtxApart q r := by
  rcases hpr with ⟨c, m, hnot⟩
  refine ⟨c, m, fun ⟨hd, ha⟩ => hnot ⟨(hpq c m).1.trans hd, (hpq c m).2.trans ha⟩⟩

/-- Contextual indistinguishability agrees exactly with extensional port multiplicity equality. -/
theorem ctxIndist_iff_counts {k : Nat} (p q : PortProfile k) :
    CtxIndist p q ↔ (∀ c : Fin k, p.donor c = q.donor c ∧ p.acceptor c = q.acceptor c) := by
  constructor
  · intro h c
    refine ⟨Nat.le_antisymm ?_ ?_, Nat.le_antisymm ?_ ?_⟩
    · exact (h c (p.donor c)).1.mp (Nat.le_refl _)
    · exact (h c (q.donor c)).1.mpr (Nat.le_refl _)
    · exact (h c (p.acceptor c)).2.mp (Nat.le_refl _)
    · exact (h c (q.acceptor c)).2.mpr (Nat.le_refl _)
  · intro h c m
    rcases h c with ⟨hd, ha⟩
    simp [CanBindDonors, CanBindAcceptors, hd, ha]

theorem fitsAt_congr {k : Nat} {p₁ p₂ q₁ q₂ : PortProfile k} {c : Fin k}
    (hp : CtxIndist p₁ p₂) (hq : CtxIndist q₁ q₂) :
    FitsAt p₁ q₁ c ↔ FitsAt p₂ q₂ c := by
  have hp' := ((ctxIndist_iff_counts p₁ p₂).mp hp c).1
  have hq' := ((ctxIndist_iff_counts q₁ q₂).mp hq c).2
  simp [FitsAt, hp', hq']

theorem contract_congr {k : Nat} {p₁ p₂ q₁ q₂ : PortProfile k} (c : Fin k)
    (hp : CtxIndist p₁ p₂) (hq : CtxIndist q₁ q₂) :
    CtxIndist (contract p₁ q₁ c) (contract p₂ q₂ c) := by
  rw [ctxIndist_iff_counts]
  intro u
  have hp' := (ctxIndist_iff_counts p₁ p₂).mp hp
  have hq' := (ctxIndist_iff_counts q₁ q₂).mp hq
  dsimp [contract]
  split
  · refine ⟨?_, ?_⟩
    · rw [(hp' c).1, (hq' c).1]
    · rw [(hp' c).2, (hq' c).2]
  · refine ⟨?_, ?_⟩
    · rw [(hp' u).1, (hq' u).1]
    · rw [(hp' u).2, (hq' u).2]

/-- Canonical quotient of valid compositional terms modulo full contextual indistinguishability. -/
def SubstanceQuot {k : Nat} {Base : Type u} (baseIface : Base → PortProfile k) : Type u :=
  Quot (fun x y : { t : RawTerm k Base // ValidTerm baseIface t } =>
    CtxIndist (evalIface baseIface x.1) (evalIface baseIface y.1))

/-- Constituted derivative substance predicate:
    1. Valid compositional realization;
    2. Realized by at least one fitted compositional step `.comp t₁ t₂ c`;
    3. Distinct across behavioral testing from EVERY elementary base constituent `b : Base`. -/
def IsDerivedSubstance {k : Nat} {Base : Type u}
    (baseIface : Base → PortProfile k) (t : RawTerm k Base) : Prop :=
  ValidTerm baseIface t ∧
  (∃ t₁ t₂ c, ValidTerm baseIface t₁ ∧ ValidTerm baseIface t₂ ∧
    FitsAt (evalIface baseIface t₁) (evalIface baseIface t₂) c ∧
    CtxIndist (evalIface baseIface t) (evalIface baseIface (.comp t₁ t₂ c))) ∧
  (∀ b : Base, CtxApart (evalIface baseIface t) (baseIface b))

/-- Strict invariance of `IsDerivedSubstance` under `CtxIndist`. -/
theorem isDerivedSubstance_congr {k : Nat} {Base : Type u}
    (baseIface : Base → PortProfile k) {t₁ t₂ : RawTerm k Base}
    (hv₁ : ValidTerm baseIface t₁) (hv₂ : ValidTerm baseIface t₂)
    (hind : CtxIndist (evalIface baseIface t₁) (evalIface baseIface t₂)) :
    IsDerivedSubstance baseIface t₁ ↔ IsDerivedSubstance baseIface t₂ := by
  constructor
  · rintro ⟨_, ⟨s₁, s₂, c, hs₁, hs₂, hfit, heq⟩, hap⟩
    refine ⟨hv₂, ⟨s₁, s₂, c, hs₁, hs₂, hfit, ctxIndist_trans (ctxIndist_symm hind) heq⟩, ?_⟩
    intro b
    exact ctxApart_of_ctxIndist_left hind (hap b)
  · rintro ⟨_, ⟨s₁, s₂, c, hs₁, hs₂, hfit, heq⟩, hap⟩
    refine ⟨hv₁, ⟨s₁, s₂, c, hs₁, hs₂, hfit, ctxIndist_trans hind heq⟩, ?_⟩
    intro b
    exact ctxApart_of_ctxIndist_left (ctxIndist_symm hind) (hap b)

/-- Canonical lift of `IsDerivedSubstance` onto `SubstanceQuot`. -/
def liftDerivedSubstance {k : Nat} {Base : Type u} (baseIface : Base → PortProfile k) :
    SubstanceQuot baseIface → Prop :=
  Quot.lift
    (fun x => IsDerivedSubstance baseIface x.1)
    (fun x y hxy => propext (isDerivedSubstance_congr baseIface x.2 y.2 hxy))

/-- C2.1 (Strict Quotient Invariance & Congruence, `['propext']`, `0` `Classical.choice`):
    In any typed port-contraction system:
      1. `CtxIndist` is an exact congruence on both relational fitting `FitsAt` and
         processual articulation `contract`;
      2. `IsDerivedSubstance` is strictly invariant across all `CtxIndist`-equivalent
         valid terms and lifts canonically onto `SubstanceQuot`. -/
theorem c2_constituted_substance_quotient_invariance {k : Nat} {Base : Type u}
    (baseIface : Base → PortProfile k) :
    (∀ {p₁ p₂ q₁ q₂ : PortProfile k} (c : Fin k),
      CtxIndist p₁ p₂ → CtxIndist q₁ q₂ →
      (FitsAt p₁ q₁ c ↔ FitsAt p₂ q₂ c) ∧
      CtxIndist (contract p₁ q₁ c) (contract p₂ q₂ c)) ∧
    (∀ (t₁ t₂ : RawTerm k Base),
      ValidTerm baseIface t₁ → ValidTerm baseIface t₂ →
      CtxIndist (evalIface baseIface t₁) (evalIface baseIface t₂) →
      (IsDerivedSubstance baseIface t₁ ↔ IsDerivedSubstance baseIface t₂)) ∧
    (∀ (t : RawTerm k Base) (hv : ValidTerm baseIface t),
      liftDerivedSubstance baseIface (Quot.mk _ ⟨t, hv⟩) ↔ IsDerivedSubstance baseIface t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ p₂ q₁ q₂ c hp hq
    exact ⟨fitsAt_congr hp hq, contract_congr c hp hq⟩
  · intro t₁ t₂ hv₁ hv₂ hind
    exact isDerivedSubstance_congr baseIface hv₁ hv₂ hind
  · intro t hv
    exact Iff.rfl

/-! ### 1. Natural Grounding & CE121 — Lewis Acid-Base Adduct Without Persistence or Activity -/

/-- Elementary chemical Lewis donor-acceptor repertoire (`NH₃` donor `(1,0)`, `BF₃` acceptor `(0,1)`). -/
inductive LewisBase where
  | nh3
  | bf3
  deriving DecidableEq, Repr

/-- Exact single-channel (`k = 1`) valence profile for `NH₃` and `BF₃`. -/
def lewisIface : LewisBase → PortProfile 1
  | .nh3 => ⟨fun _ => 1, fun _ => 0⟩
  | .bf3 => ⟨fun _ => 0, fun _ => 1⟩

/-- The composed Lewis acid-base adduct `H₃N–BF₃`. -/
def lewisAdduct : RawTerm 1 LewisBase :=
  .comp (.atom .nh3) (.atom .bf3) ⟨0, by decide⟩

private theorem lewis_valid_profile {t : RawTerm 1 LewisBase} (hv : ValidTerm lewisIface t) :
    ((evalIface lewisIface t).donor 0 = 1 ∧
     (evalIface lewisIface t).acceptor 0 = 0) ∨
    ((evalIface lewisIface t).donor 0 = 0 ∧
     (evalIface lewisIface t).acceptor 0 = 1) ∨
    ((evalIface lewisIface t).donor 0 = 0 ∧
     (evalIface lewisIface t).acceptor 0 = 0) := by
  induction hv with
  | atom b =>
    cases b
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | @comp t₁ t₂ c h₁ h₂ hfit ih₁ ih₂ =>
    have hc : c = 0 := Fin.ext (Nat.lt_one_iff.mp c.isLt)
    rcases hfit with ⟨hfit1, hfit2⟩
    rw [hc] at hfit1 hfit2 ⊢
    rcases ih₁ with ⟨hd₁, ha₁⟩ | ⟨hd₁, ha₁⟩ | ⟨hd₁, ha₁⟩
    · rcases ih₂ with ⟨hd₂, ha₂⟩ | ⟨hd₂, ha₂⟩ | ⟨hd₂, ha₂⟩
      · rw [ha₂] at hfit2; exact False.elim (Nat.not_lt_zero 0 hfit2)
      · right; right
        dsimp [evalIface, contract]
        rw [hd₁, hd₂, ha₁, ha₂]
        exact ⟨rfl, rfl⟩
      · rw [ha₂] at hfit2; exact False.elim (Nat.not_lt_zero 0 hfit2)
    · rw [hd₁] at hfit1; exact False.elim (Nat.not_lt_zero 0 hfit1)
    · rw [hd₁] at hfit1; exact False.elim (Nat.not_lt_zero 0 hfit1)

private theorem lewis_comp_zero {t₁ t₂ : RawTerm 1 LewisBase} {c : Fin 1}
    (h₁ : ValidTerm lewisIface t₁) (h₂ : ValidTerm lewisIface t₂)
    (hfit : FitsAt (evalIface lewisIface t₁) (evalIface lewisIface t₂) c) :
    (evalIface lewisIface (.comp t₁ t₂ c)).donor 0 = 0 ∧
    (evalIface lewisIface (.comp t₁ t₂ c)).acceptor 0 = 0 := by
  have hc : c = 0 := Fin.ext (Nat.lt_one_iff.mp c.isLt)
  rcases hfit with ⟨hfit1, hfit2⟩
  rw [hc] at hfit1 hfit2 ⊢
  rcases lewis_valid_profile h₁ with ⟨hd₁, ha₁⟩ | ⟨hd₁, _⟩ | ⟨hd₁, _⟩
  · rcases lewis_valid_profile h₂ with ⟨_, ha₂⟩ | ⟨hd₂, ha₂⟩ | ⟨_, ha₂⟩
    · rw [ha₂] at hfit2; exact False.elim (Nat.not_lt_zero 0 hfit2)
    · dsimp [evalIface, contract]
      rw [hd₁, hd₂, ha₁, ha₂]
      exact ⟨rfl, rfl⟩
    · rw [ha₂] at hfit2; exact False.elim (Nat.not_lt_zero 0 hfit2)
  · rw [hd₁] at hfit1; exact False.elim (Nat.not_lt_zero 0 hfit1)
  · rw [hd₁] at hfit1; exact False.elim (Nat.not_lt_zero 0 hfit1)

/-- Counterexample CE121 (`['propext']`, `0` `Classical.choice` — Constituted Adduct
    Without Persistence, Recurrence, or Subsequent Activity):
    In Lewis acid-base coordination `NH₃ + BF₃ → H₃N–BF₃`, the composite `lewisAdduct`:
      1. Satisfies `IsDerivedSubstance lewisIface lewisAdduct` (its `(0,0)` profile
         emerges from composition and is strictly apart from both `nh3` and `bf3`);
      2. Fails self-idempotence / persistence (`¬ Fits adduct adduct`);
      3. Has ZERO subsequent interactive fitness (`∀ u : PortProfile 1, ¬ Fits adduct u ∧ ¬ Fits u adduct`). -/
theorem c2_ce121_adduct_substance_without_persistence_recurrence_or_activity :
    IsDerivedSubstance lewisIface lewisAdduct ∧
    ¬ Fits (evalIface lewisIface lewisAdduct) (evalIface lewisIface lewisAdduct) ∧
    (∀ u : PortProfile 1,
      ¬ Fits (evalIface lewisIface lewisAdduct) u ∧
      ¬ Fits u (evalIface lewisIface lewisAdduct)) := by
  have hvAdduct : ValidTerm lewisIface lewisAdduct :=
    ValidTerm.comp (ValidTerm.atom LewisBase.nh3) (ValidTerm.atom LewisBase.bf3)
      ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
  refine ⟨⟨hvAdduct, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨RawTerm.atom LewisBase.nh3, RawTerm.atom LewisBase.bf3, ⟨0, by decide⟩,
      ValidTerm.atom LewisBase.nh3, ValidTerm.atom LewisBase.bf3,
      ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, ctxIndist_refl _⟩
  · intro b
    cases b
    · refine ⟨⟨0, by decide⟩, 1, ?_⟩
      rintro ⟨hd, _⟩
      have h1 : CanBindDonors (lewisIface .nh3) ⟨0, by decide⟩ 1 := Nat.le_refl 1
      have h0 : CanBindDonors (evalIface lewisIface lewisAdduct) ⟨0, by decide⟩ 1 := hd.mpr h1
      exact Nat.not_le_of_gt Nat.zero_lt_one h0
    · refine ⟨⟨0, by decide⟩, 1, ?_⟩
      rintro ⟨_, ha⟩
      have h1 : CanBindAcceptors (lewisIface .bf3) ⟨0, by decide⟩ 1 := Nat.le_refl 1
      have h0 : CanBindAcceptors (evalIface lewisIface lewisAdduct) ⟨0, by decide⟩ 1 := ha.mpr h1
      exact Nat.not_le_of_gt Nat.zero_lt_one h0
  · rintro ⟨c, hc, _⟩
    have hcz : c = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
    rw [hcz] at hc
    exact Nat.not_lt_zero 0 hc
  · intro u
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc, _⟩
      have hcz : c = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
      rw [hcz] at hc
      exact Nat.not_lt_zero 0 hc
    · rintro ⟨c, _, hc⟩
      have hcz : c = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
      rw [hcz] at hc
      exact Nat.not_lt_zero 0 hc

/-! ### 2. Counterexample CE122 — Fitting ≠ Articulation & Elimination of Selectivity Loophole -/

/-- Competing linear pool `{NH₃, BF₃, BCl₃}` where both `BF₃` and `BCl₃` can coordinate
    with the single available `NH₃` lone-pair donor. -/
inductive CompeteSpecies where
  | nh3
  | bf3
  | bcl3
  deriving DecidableEq, Repr

def competeIface : CompeteSpecies → PortProfile 1
  | .nh3  => ⟨fun _ => 1, fun _ => 0⟩
  | .bf3  => ⟨fun _ => 0, fun _ => 1⟩
  | .bcl3 => ⟨fun _ => 0, fun _ => 1⟩

/-- Residual linear pool after realizing `.nh3 ⋆ .bf3`: `[adduct(0,0), bcl3(0,1)]`. -/
def postReactionPool : Bool → PortProfile 1
  | false => contract (competeIface .nh3) (competeIface .bf3) ⟨0, by decide⟩
  | true  => competeIface .bcl3

/-- Counterexample CE122 (`['propext']`, `0` `Classical.choice`):
    1. **Fitting ≠ Actual Articulation:** In the initial pool `{nh3, bf3, bcl3}`, BOTH
       `(nh3, bf3)` AND `(nh3, bcl3)` satisfy `Fits`, yet once linear articulation
       consumes `(nh3, bf3)` into `adduct(0,0)`, the remaining post-reaction pool
       has ZERO fitted pairs—establishing unrealized fitted possibilities;
    2. **Unselective Collapse (No Separate `art` Loophole):** When `k = 0` (no selective
       port types), ALL profiles are `CtxIndist` and ZERO derived substances exist over
       ANY base repertoire;
    3. **Selective Fitting Without Articulation:** Uncomposed base constituents `nh3` and `bf3`
       are fitted and contextually apart (`CtxApart`), yet neither is a derived substance. -/
theorem c2_ce122_fitting_vs_articulation_and_joint_necessity :
    (Fits (competeIface .nh3) (competeIface .bf3) ∧
     Fits (competeIface .nh3) (competeIface .bcl3) ∧
     (∀ x y : Bool, ¬ Fits (postReactionPool x) (postReactionPool y))) ∧
    ((∀ p q : PortProfile 0, CtxIndist p q) ∧
     (∀ (Base : Type) (f : Base → PortProfile 0) (t : RawTerm 0 Base),
       ¬ IsDerivedSubstance f t)) ∧
    (Fits (lewisIface .nh3) (lewisIface .bf3) ∧
     CtxApart (lewisIface .nh3) (lewisIface .bf3) ∧
     ¬ IsDerivedSubstance lewisIface (.atom .nh3) ∧
     ¬ IsDerivedSubstance lewisIface (.atom .bf3)) := by
  refine ⟨⟨⟨⟨0, by decide⟩, Nat.zero_lt_one, Nat.zero_lt_one⟩,
           ⟨⟨0, by decide⟩, Nat.zero_lt_one, Nat.zero_lt_one⟩, ?_⟩,
         ⟨?_, ?_⟩,
         ⟨⟨⟨0, by decide⟩, Nat.zero_lt_one, Nat.zero_lt_one⟩, ?_, ?_, ?_⟩⟩
  · intro x y ⟨c, hc1, hc2⟩
    have hcz : c = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
    rw [hcz] at hc1 hc2
    cases x <;> exact Nat.not_lt_zero 0 hc1
  · intro p q c _
    exact Fin.elim0 c
  · intro Base f t ⟨_, ⟨_, _, c, _, _⟩, _⟩
    exact Fin.elim0 c
  · refine ⟨⟨0, by decide⟩, 1, ?_⟩
    rintro ⟨hd, _⟩
    have h1 : CanBindDonors (lewisIface .nh3) ⟨0, by decide⟩ 1 := Nat.le_refl 1
    have h0 : CanBindDonors (lewisIface .bf3) ⟨0, by decide⟩ 1 := hd.mp h1
    exact Nat.not_le_of_gt Nat.zero_lt_one h0
  · rintro ⟨_, ⟨t₁, t₂, c, h₁, h₂, hfit, heq⟩, _⟩
    have hzero := (lewis_comp_zero h₁ h₂ hfit).1
    have hcnt := ((ctxIndist_iff_counts _ _).mp heq 0).1
    rw [hzero] at hcnt
    exact Nat.noConfusion hcnt
  · rintro ⟨_, ⟨t₁, t₂, c, h₁, h₂, hfit, heq⟩, _⟩
    have hzero := (lewis_comp_zero h₁ h₂ hfit).2
    have hcnt := ((ctxIndist_iff_counts _ _).mp heq 0).2
    rw [hzero] at hcnt
    exact Nat.noConfusion hcnt

/-! ### 3. Counterexample CE123 — Multi-Step Derivative Participation Without `hasForm` -/

/-- Two-channel sequential synthesis repertoire:
    - `donorA` has channel-0 donor `(d=[1,0], a=[0,0])`
    - `bridgeAB` bridges channel-0 acceptor and channel-1 donor `(d=[0,1], a=[1,0])`
    - `acceptorB` has channel-1 acceptor `(d=[0,0], a=[0,1])`. -/
inductive StepSpecies where
  | donorA
  | bridgeAB
  | acceptorB
  deriving DecidableEq, Repr

def stepIface : StepSpecies → PortProfile 2
  | .donorA =>
      ⟨fun u => if u.val = 0 then 1 else 0, fun _ => 0⟩
  | .bridgeAB =>
      ⟨fun u => if u.val = 0 then 0 else 1, fun u => if u.val = 0 then 1 else 0⟩
  | .acceptorB =>
      ⟨fun _ => 0, fun u => if u.val = 0 then 0 else 1⟩

def stepMidTerm : RawTerm 2 StepSpecies :=
  .comp (.atom .donorA) (.atom .bridgeAB) ⟨0, by decide⟩

def stepFinalTerm : RawTerm 2 StepSpecies :=
  .comp stepMidTerm (.atom .acceptorB) ⟨1, by decide⟩

/-- Counterexample CE123 (`['propext']`, `0` `Classical.choice` — Non-Circular
    Multi-Step Derivative Participation Without `hasForm : Bool`):
    1. `donorA` and `acceptorB` CANNOT fit directly (`¬ Fits (stepIface .donorA) (stepIface .acceptorB)`);
    2. Step 1 derives non-idempotent intermediate `stepMidTerm` (`IsDerivedSubstance` ∧ `¬ Fits mid mid`);
    3. Step 2 derives closed product `stepFinalTerm` (`IsDerivedSubstance`) strictly through
       `stepMidTerm`'s participation, with ZERO stipulated `hasForm : Bool` token. -/
theorem c2_ce123_multi_step_derivative_participation_without_hasForm :
    ¬ Fits (stepIface .donorA) (stepIface .acceptorB) ∧
    IsDerivedSubstance stepIface stepMidTerm ∧
    ¬ Fits (evalIface stepIface stepMidTerm) (evalIface stepIface stepMidTerm) ∧
    IsDerivedSubstance stepIface stepFinalTerm := by
  have hvMid : ValidTerm stepIface stepMidTerm :=
    ValidTerm.comp (ValidTerm.atom StepSpecies.donorA) (ValidTerm.atom StepSpecies.bridgeAB)
      ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
  have hvFinal : ValidTerm stepIface stepFinalTerm :=
    ValidTerm.comp hvMid (ValidTerm.atom StepSpecies.acceptorB)
      ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
  refine ⟨?_, ⟨hvMid, ?_, ?_⟩, ?_, ⟨hvFinal, ?_, ?_⟩⟩
  · rintro ⟨⟨c, hc⟩, hd, ha⟩
    cases c with
    | zero => exact Nat.not_lt_zero 0 ha
    | succ m =>
      cases m with
      | zero => exact Nat.not_lt_zero 0 hd
      | succ k => exact Nat.not_le_of_gt hc (Nat.le_add_left 2 k)
  · refine ⟨RawTerm.atom StepSpecies.donorA, RawTerm.atom StepSpecies.bridgeAB, ⟨0, by decide⟩,
      ValidTerm.atom StepSpecies.donorA, ValidTerm.atom StepSpecies.bridgeAB,
      ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, ctxIndist_refl _⟩
  · intro b
    cases b
    · refine ⟨⟨0, by decide⟩, 1, ?_⟩
      rintro ⟨hd, _⟩
      have h1 : CanBindDonors (stepIface .donorA) ⟨0, by decide⟩ 1 := Nat.le_refl 1
      exact Nat.not_le_of_gt Nat.zero_lt_one (hd.mpr h1)
    · refine ⟨⟨0, by decide⟩, 1, ?_⟩
      rintro ⟨_, ha⟩
      have h1 : CanBindAcceptors (stepIface .bridgeAB) ⟨0, by decide⟩ 1 := Nat.le_refl 1
      exact Nat.not_le_of_gt Nat.zero_lt_one (ha.mpr h1)
    · refine ⟨⟨1, by decide⟩, 1, ?_⟩
      rintro ⟨_, ha⟩
      have h1 : CanBindAcceptors (stepIface .acceptorB) ⟨1, by decide⟩ 1 := Nat.le_refl 1
      exact Nat.not_le_of_gt Nat.zero_lt_one (ha.mpr h1)
  · rintro ⟨⟨c, hc⟩, hd, ha⟩
    cases c with
    | zero => exact Nat.not_lt_zero 0 hd
    | succ m =>
      cases m with
      | zero => exact Nat.not_lt_zero 0 ha
      | succ k => exact Nat.not_le_of_gt hc (Nat.le_add_left 2 k)
  · refine ⟨stepMidTerm, RawTerm.atom StepSpecies.acceptorB, ⟨1, by decide⟩,
      hvMid, ValidTerm.atom StepSpecies.acceptorB, ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩,
      ctxIndist_refl _⟩
  · intro b
    cases b
    · refine ⟨⟨0, by decide⟩, 1, ?_⟩
      rintro ⟨hd, _⟩
      have h1 : CanBindDonors (stepIface .donorA) ⟨0, by decide⟩ 1 := Nat.le_refl 1
      exact Nat.not_le_of_gt Nat.zero_lt_one (hd.mpr h1)
    · refine ⟨⟨0, by decide⟩, 1, ?_⟩
      rintro ⟨_, ha⟩
      have h1 : CanBindAcceptors (stepIface .bridgeAB) ⟨0, by decide⟩ 1 := Nat.le_refl 1
      exact Nat.not_le_of_gt Nat.zero_lt_one (ha.mpr h1)
    · refine ⟨⟨1, by decide⟩, 1, ?_⟩
      rintro ⟨_, ha⟩
      have h1 : CanBindAcceptors (stepIface .acceptorB) ⟨1, by decide⟩ 1 := Nat.le_refl 1
      exact Nat.not_le_of_gt Nat.zero_lt_one (ha.mpr h1)

end GRF.SubstanceConstitution
