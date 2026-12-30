/-
  GRF/CrossScaleFitnessAndConservation.lean

  Unified Participatory Core (Pass 4) — Cross-Scale Relational Fitness Preservation,
  Constitutive-History Irreducibility, Qualitative–Quantitative Conservation Boundaries,
  and Universal Invariants Across Ontological Regimes.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - David Park (1981), *LNCS* 104, 167–183 & Robin Milner (1989), *Communication and Concurrency*
      (relational bisimulation and quotient collapse)
    - John C. Baez & Blake S. Pollard (2017), *Rev. Math. Phys.* 29:1750028
      (open reaction networks and interior perturbation divergence)
    - Wim Hordijk, Mike Steel & Peter Dittrich (2018), *New J. Phys.* 20:015011
      (autocatalytic sets and bootstrap barriers)
    - GRF Phases O, P, W, Z, C2, `UnifiedParticipatoryCore`, `UnifiedCoreTheory`,
      and `RecursiveConstitutionAndInvariance`

  Scope:
    1. Bridges relational `StepBisim` to `IsSIW_Strong`: proves bare `StepBisim` can collapse
       viability into a 1-state loop, isolates the exact non-collapse and fiber-contrast
       conditions preserving `IsSIW_Strong` universally, and instantiates them on the
       non-bijective `cyc4Core ↔ cyc2Core` bisimulation.
    2. Sharpens `C2_NON_EXTENSIONAL_COMPOSITION` (still OPEN): gives an exact choice-free
       iff for when a higher-order core over derivation histories factors through surface
       endpoints alone, and shows disjoint histories of the same target diverge under cuts.
    3. Connects qualitative `ParticipatoryCore` to quantitative conservation without conflating
       them: additive conservation induces universal divisibility bootstrap barriers, and
       bounded strictly increasing valuations forbid `IsSIW_Strong`.
    4. Confirms that the four universal core laws hold uniformly across asymmetric hierarchy,
       symmetric non-hierarchical reciprocity, and context-reversing relative fundamentality.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.UnifiedParticipatoryCore
import GRF.UnifiedCoreTheory
import GRF.RecursiveConstitutionAndInvariance

namespace GRF.CrossScaleFitnessAndConservation

open GRF.FormalHardening
open GRF.UnifiedParticipatoryCore
open GRF.UnifiedCoreTheory
open GRF.RecursiveConstitutionAndInvariance

/-! ### Section 1: Bridging Relational `StepBisim` to `IsSIW_Strong` (Theorems 1–3) -/

/-- Degenerate single-state self-loop core on `Unit`. -/
def unitLoopCore : ParticipatoryCore Unit where
  comp _ _ _ := True

/-- Theorem 1 (Bare `StepBisim` Can Collapse `IsSIW_Strong`):
    Standard Park–Milner bisimulation alone is too coarse to preserve `IsSIW_Strong`:
    the total relation links the viable 2-cycle `cyc2Core` to the collapsed 1-state loop
    `unitLoopCore`, which fails both contrast and non-triviality. -/
theorem stepBisim_alone_can_collapse_siw_strong :
    let Env2 : Fin 2 → Prop := fun x => x.val = 0
    let EnvU : Unit → Prop := fun _ => True
    StepBisim (Step cyc2Core Env2) (Step unitLoopCore EnvU) (fun _ _ => True) ∧
    IsSIW_Strong (Step cyc2Core Env2) ∧
    ¬ IsSIW_Strong (Step unitLoopCore EnvU) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro _ _ _ _ _
    exact ⟨(), ⟨(), trivial, trivial⟩, trivial⟩
  · intro _ _ x1 _ _
    cases x1 with
    | mk xv hxv =>
      match xv with
      | 0 =>
        exact ⟨⟨1, by decide⟩,
          ⟨⟨0, by decide⟩, rfl, rfl, fun h => by cases congrArg Fin.val h⟩, trivial⟩
      | 1 =>
        exact ⟨⟨0, by decide⟩,
          ⟨⟨0, by decide⟩, rfl, rfl, fun h => by cases congrArg Fin.val h⟩, trivial⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro x _
      cases x with
      | mk xv hxv =>
        match xv with
        | 0 =>
          exact ⟨⟨1, by decide⟩,
            ⟨⟨0, by decide⟩, rfl, rfl, fun h => by cases congrArg Fin.val h⟩, trivial⟩
        | 1 =>
          exact ⟨⟨0, by decide⟩,
            ⟨⟨0, by decide⟩, rfl, rfl, fun h => by cases congrArg Fin.val h⟩, trivial⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, trivial, trivial,
        ⟨⟨0, by decide⟩, rfl, rfl, fun h => by cases congrArg Fin.val h⟩, ?_⟩
      rintro ⟨_, _, _, hNe⟩; exact hNe rfl
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, ?_,
        ⟨⟨0, by decide⟩, rfl, rfl, ?_⟩⟩
      · intro h; cases congrArg Fin.val h
      · intro h; cases congrArg Fin.val h
  · rintro ⟨_, _, _, ⟨x, y, _, _, hNe, _⟩⟩
    cases x; cases y; exact hNe rfl

/-- Fiber-level contrast condition ensuring a relational bisimulation preserves
    consequential differentiation in the target transition system. -/
def HasFiberContrast {P1 P2 : Type}
    (R1 : P1 → P1 → Prop) (B : P1 → P2 → Prop) (Core1 : P1 → Prop) : Prop :=
  ∃ x1 x1' y1 y2,
    Core1 x1 ∧ Core1 x1' ∧
    B y1 y2 ∧ (∀ y2', B y1 y2' → y2' = y2) ∧
    R1 x1 y1 ∧ (∀ y1', B y1' y2 → ¬ R1 x1' y1')

/-- Theorem 2 (Universal `FitBisim` Preservation of `IsSIW_Strong`, Arbitrary `{P1 P2 : Type}`):
    Any `StepBisim` that is left-total on a viable `Core1`, satisfies `HasFiberContrast`,
    and preserves at least one non-collapsed active transition transfers `IsSIW_Strong`
    without requiring a bijection or functional map. -/
theorem fitBisim_universally_preserves_siw_strong {P1 P2 : Type}
    (R1 : P1 → P1 → Prop) (R2 : P2 → P2 → Prop)
    (B : P1 → P2 → Prop) (Core1 : P1 → Prop)
    (hBisim : StepBisim R1 R2 B)
    (hViable : ∀ x, Core1 x → ∃ y, R1 x y ∧ Core1 y)
    (hTotal : ∀ x1, Core1 x1 → ∃ x2, B x1 x2)
    (hContrast : HasFiberContrast R1 B Core1)
    (hNonCol : ∃ x1 y1, Core1 x1 ∧ Core1 y1 ∧ R1 x1 y1 ∧ ∀ x2, B x1 x2 → ¬ B y1 x2) :
    IsSIW_Strong R2 := by
  let Core2 : P2 → Prop := fun x2 => ∃ x1, Core1 x1 ∧ B x1 x2
  refine ⟨Core2, ?_, ?_, ?_⟩
  · rintro x2 ⟨x1, hx1, hB1⟩
    obtain ⟨y1, hR1, hy1⟩ := hViable x1 hx1
    obtain ⟨y2, hR2, hB2⟩ := hBisim.fwd x1 y1 x2 hB1 hR1
    exact ⟨y2, hR2, y1, hy1, hB2⟩
  · rcases hContrast with ⟨x1, x1', y1, y2, hx1, hx1', _, hUniq, hR1, hNo⟩
    obtain ⟨x2, hBx1⟩ := hTotal x1 hx1
    obtain ⟨x2', hBx1'⟩ := hTotal x1' hx1'
    obtain ⟨y2', hR2, hBy2'⟩ := hBisim.fwd x1 y1 x2 hBx1 hR1
    have hyEq : y2' = y2 := hUniq y2' hBy2'
    subst hyEq
    refine ⟨x2, x2', y2', ⟨x1, hx1, hBx1⟩, ⟨x1', hx1', hBx1'⟩, hR2, ?_⟩
    intro hR2'
    obtain ⟨y1', hR1', hBy1'⟩ := hBisim.bwd x2' y2' x1' hBx1' hR2'
    exact hNo y1' hBy1' hR1'
  · rcases hNonCol with ⟨x1, y1, hx1, hy1, hR1, hNC⟩
    obtain ⟨x2, hBx1⟩ := hTotal x1 hx1
    obtain ⟨y2, hR2, hBy1⟩ := hBisim.fwd x1 y1 x2 hBx1 hR1
    have hNe : x2 ≠ y2 := fun hEq => hNC x2 hBx1 (hEq ▸ hBy1)
    exact ⟨x2, y2, ⟨x1, hx1, hBx1⟩, ⟨y1, hy1, hBy1⟩, hNe, hR2⟩

/-- Choice-free finite pigeonhole: `Fin 4` cannot inject into `Fin 2`. -/
private theorem no_inj_fin4_to_fin2_csf : ¬ ∃ f : Fin 4 → Fin 2, ∀ x y, f x = f y → x = y := by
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

/-- Theorem 3 (Non-Bijective `cyc4Core ↔ cyc2Core` Realizes `FitBisim`):
    Instantiates Theorem 2 directly on the parity bisimulation between `cyc4Core` (`Fin 4`)
    and `cyc2Core` (`Fin 2`), verifying `HasFiberContrast`, non-collapse on active steps,
    and `IsSIW_Strong` transfer across non-injective scales (`Fin 4 ↛ Fin 2`). -/
theorem cyc4_to_cyc2_realizes_nonbijective_fitBisim :
    let Env4 : Fin 4 → Prop := fun x => x.val = 0
    let Env2 : Fin 2 → Prop := fun x => x.val = 0
    let B : Fin 4 → Fin 2 → Prop := fun x y =>
      ((x.val = 0 ∨ x.val = 2) ∧ y.val = 0) ∨ ((x.val = 1 ∨ x.val = 3) ∧ y.val = 1)
    HasFiberContrast (Step cyc4Core Env4) B (fun _ => True) ∧
    (∃ x1 y1 : Fin 4, Step cyc4Core Env4 x1 y1 ∧ ∀ x2 : Fin 2, B x1 x2 → ¬ B y1 x2) ∧
    IsSIW_Strong (Step cyc2Core Env2) ∧
    ¬ ∃ f : Fin 4 → Fin 2, ∀ x y, f x = f y → x = y := by
  let B : Fin 4 → Fin 2 → Prop := fun x y =>
    ((x.val = 0 ∨ x.val = 2) ∧ y.val = 0) ∨ ((x.val = 1 ∨ x.val = 3) ∧ y.val = 1)
  have hDisc := (accidental_local_similarity_refuted_and_nonbijective_bisim_discovered).2
  have hBisim : StepBisim (Step cyc4Core (fun x => x.val = 0))
      (Step cyc2Core (fun x => x.val = 0)) B := hDisc.1
  have hTotal : ∀ x1 : Fin 4, True → ∃ x2 : Fin 2, B x1 x2 := fun x1 _ => hDisc.2.1 x1
  have hViable : ∀ x : Fin 4, True → ∃ y : Fin 4, Step cyc4Core (fun u => u.val = 0) x y ∧ True := by
    intro x _
    cases x with
    | mk xv hxv =>
      match xv with
      | 0 => exact ⟨⟨1, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, trivial⟩
      | 1 => exact ⟨⟨2, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, trivial⟩
      | 2 => exact ⟨⟨3, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, trivial⟩
      | 3 => exact ⟨⟨0, by decide⟩, ⟨⟨0, by decide⟩, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩, trivial⟩
  have hContrast : HasFiberContrast (Step cyc4Core (fun u => u.val = 0)) B (fun _ => True) := by
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩,
            trivial, trivial, Or.inr ⟨Or.inl rfl, rfl⟩, ?_,
            ⟨⟨0, by decide⟩, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    · rintro y2' (⟨h10 | h12, _⟩ | ⟨_, hy1⟩)
      · exact absurd h10 (by decide)
      · exact absurd h12 (by decide)
      · exact Fin.ext hy1
    · rintro y1' (⟨_, h01⟩ | ⟨hyOdd, _⟩) ⟨_, _, _, hStep⟩
      · exact absurd h01 (by decide)
      · rcases hStep with ⟨h10, _⟩ | ⟨_, hy2⟩ | ⟨h12, _⟩ | ⟨h13, _⟩
        · exact absurd h10 (by decide)
        · rcases hyOdd with h1 | h3
          · rw [hy2] at h1; exact absurd h1 (by decide)
          · rw [hy2] at h3; exact absurd h3 (by decide)
        · exact absurd h12 (by decide)
        · exact absurd h13 (by decide)
  have hNC : ∃ x1 y1 : Fin 4, Step cyc4Core (fun u => u.val = 0) x1 y1 ∧
      ∀ x2 : Fin 2, B x1 x2 → ¬ B y1 x2 := by
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩,
            ⟨⟨0, by decide⟩, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rintro x2 (⟨_, hx0⟩ | ⟨h01 | h03, _⟩) hB1
    · rcases hB1 with ⟨h10 | h12, _⟩ | ⟨_, hx1⟩
      · exact absurd h10 (by decide)
      · exact absurd h12 (by decide)
      · rw [hx0] at hx1; exact absurd hx1 (by decide)
    · exact absurd h01 (by decide)
    · exact absurd h03 (by decide)
  have hSIW := fitBisim_universally_preserves_siw_strong
    (Step cyc4Core (fun u => u.val = 0))
    (Step cyc2Core (fun u => u.val = 0))
    B (fun _ => True) hBisim hViable hTotal hContrast
    (by
      rcases hNC with ⟨x1, y1, hStep, hnc⟩
      exact ⟨x1, y1, trivial, trivial, hStep, hnc⟩)
  exact ⟨hContrast, hNC, hSIW, no_inj_fin4_to_fin2_csf⟩

/-! ### Section 2: Non-Extensional Constitutive History & Interior Cuts (Theorems 4–5) -/

/-- Element paired with its proof-relevant derivation history (`GenTree`). -/
abbrev HistElem {P : Type} (C : ParticipatoryCore P) (Base : P → Prop) : Type :=
  Σ x : P, GenTree C Base x

/-- Whether a higher-order core over derivation histories depends solely on endpoints. -/
def FactorsThroughEndpoints {P : Type} {C : ParticipatoryCore P} {Base : P → Prop}
    (H : ParticipatoryCore (HistElem C Base)) : Prop :=
  ∃ F : P → P → P → Prop, ∀ a b c : HistElem C Base, H.comp a b c ↔ F a.1 b.1 c.1

/-- Theorem 4 (Exact History-Irreducibility Characterization, Arbitrary `{P : Type}`):
    A higher-order core over derivation histories factors through surface endpoints **iff**
    it treats all derivations sharing the same endpoints identically — choice-free using a
    relational endpoint witness (`C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN). -/
theorem history_irreducibility_iff_ctxEq_on_derivations {P : Type}
    (C : ParticipatoryCore P) (Base : P → Prop)
    (H : ParticipatoryCore (HistElem C Base)) :
    FactorsThroughEndpoints H ↔
      ∀ (a1 a2 b1 b2 c1 c2 : HistElem C Base),
        a1.1 = a2.1 → b1.1 = b2.1 → c1.1 = c2.1 →
        (H.comp a1 b1 c1 ↔ H.comp a2 b2 c2) := by
  constructor
  · rintro ⟨F, hF⟩ a1 a2 b1 b2 c1 c2 ha hb hc
    refine (hF a1 b1 c1).trans ?_
    rw [ha, hb, hc]
    exact (hF a2 b2 c2).symm
  · intro hInv
    let F : P → P → P → Prop := fun x y z =>
      ∃ a b c : HistElem C Base, a.1 = x ∧ b.1 = y ∧ c.1 = z ∧ H.comp a b c
    refine ⟨F, fun a b c => ?_⟩
    constructor
    · intro h
      exact ⟨a, b, c, rfl, rfl, rfl, h⟩
    · rintro ⟨a', b', c', ha', hb', hc', h'⟩
      exact (hInv a' a b' b c' c ha' hb' hc').mp h'

/-- Theorem 5 (Disjoint Derivation Histories Diverge Under Interior Cut):
    Universally, if a cut hits derivation `t1` of target `t` while missing derivation `t2`
    of the exact same target `t`, then `t1 ≠ t2` and their survival under the cut diverges.
    Witnessed explicitly on `coreRedundant` (`0+1⇝2⇝4` vs `0+1⇝3⇝4`, cutting `2`). -/
theorem disjoint_derivation_histories_diverge_under_interior_cut :
    (∀ {P : Type} (C : ParticipatoryCore P) (Base : P → Prop) (Cut : P → Prop)
       (t : P) (t1 t2 : GenTree C Base t),
      (∃ u, UsesNode t1 u ∧ Cut u) →
      (∀ u, UsesNode t2 u → ¬ Cut u) →
      t1 ≠ t2 ∧
      ¬ (∀ u, UsesNode t1 u → ¬ Cut u) ∧
      (∀ u, UsesNode t2 u → ¬ Cut u)) ∧
    (let Base : Fin 5 → Prop := fun x => x.val < 2
     let Cut2 : Fin 5 → Prop := fun x => x.val = 2
     ∃ t1 t2 : GenTree coreRedundant Base ⟨4, by decide⟩,
       t1 ≠ t2 ∧
       (∃ u, UsesNode t1 u ∧ Cut2 u) ∧
       (∀ u, UsesNode t2 u → ¬ Cut2 u)) := by
  have hUniv : ∀ {P : Type} (C : ParticipatoryCore P) (Base : P → Prop) (Cut : P → Prop)
      (t : P) (t1 t2 : GenTree C Base t),
      (∃ u, UsesNode t1 u ∧ Cut u) →
      (∀ u, UsesNode t2 u → ¬ Cut u) →
      t1 ≠ t2 ∧
      ¬ (∀ u, UsesNode t1 u → ¬ Cut u) ∧
      (∀ u, UsesNode t2 u → ¬ Cut u) := by
    intro _ _ _ _ _ t1 t2 ⟨u, hu1, hcu⟩ h2
    refine ⟨?_, fun h1 => h1 u hu1 hcu, h2⟩
    intro hEq
    subst hEq
    exact h2 u hu1 hcu
  refine ⟨hUniv, ?_⟩
  let b0 : GenTree coreRedundant (fun x => x.val < 2) ⟨0, by decide⟩ :=
    GenTree.base (Nat.zero_lt_succ 1)
  let b1 : GenTree coreRedundant (fun x => x.val < 2) ⟨1, by decide⟩ :=
    GenTree.base (Nat.lt_succ_self 1)
  let d2 : GenTree coreRedundant (fun x => x.val < 2) ⟨2, by decide⟩ :=
    GenTree.step b0 b1 (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))
  let d3 : GenTree coreRedundant (fun x => x.val < 2) ⟨3, by decide⟩ :=
    GenTree.step b0 b1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  let t1 : GenTree coreRedundant (fun x => x.val < 2) ⟨4, by decide⟩ :=
    GenTree.step d2 b1 (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩))
  let t2 : GenTree coreRedundant (fun x => x.val < 2) ⟨4, by decide⟩ :=
    GenTree.step d3 b1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have hHit : ∃ u, UsesNode t1 u ∧ u.val = 2 :=
    ⟨⟨2, by decide⟩, Or.inr (Or.inl (Or.inl rfl)), rfl⟩
  have hMiss : ∀ u, UsesNode t2 u → u.val ≠ 2 := by
    intro u hu
    rcases hu with h4 | hD3 | hB1
    · rw [h4]; decide
    · rcases hD3 with h3 | hB0 | hB1'
      · rw [h3]; decide
      · rw [hB0]; decide
      · rw [hB1']; decide
    · rw [hB1]; decide
  have hRes := hUniv coreRedundant (fun x => x.val < 2) (fun x => x.val = 2)
    ⟨4, by decide⟩ t1 t2 hHit hMiss
  exact ⟨t1, t2, hRes.1, hHit, hMiss⟩

/-! ### Section 3: Qualitative–Quantitative Conservation Boundaries (Theorems 6–7) -/

/-- Additive quantitative conservation law attached externally to a `ParticipatoryCore`. -/
def AddConserved {P : Type} (C : ParticipatoryCore P) (val : P → Nat) : Prop :=
  ∀ a b c : P, C.comp a b c → val a + val b = val c

/-- Theorem 6 (Additive Conservation Induces Universal Divisibility Bootstrap Barriers):
    Whenever an additive valuation `val : P → Nat` is conserved by `comp` and every `Base`
    element is divisible by `d`, the divisible subset is compositionally closed — sealing
    every non-divisible element behind a universal bootstrap barrier. -/
theorem additive_conservation_induces_bootstrap_barrier {P : Type}
    (C : ParticipatoryCore P) (Base : P → Prop) (val : P → Nat) (d : Nat)
    (hCons : AddConserved C val)
    (hBase : ∀ b : P, Base b → ∃ k : Nat, val b = d * k) :
    IsCompClosed C Base (fun x => ∃ k : Nat, val x = d * k) ∧
    (∀ x : P, Gen C Base x → ∃ k : Nat, val x = d * k) ∧
    (∀ x : P, (¬ ∃ k : Nat, val x = d * k) → ¬ Gen C Base x) := by
  have hClosed : IsCompClosed C Base (fun x => ∃ k : Nat, val x = d * k) := by
    refine ⟨hBase, ?_⟩
    rintro a b c ⟨ka, hka⟩ ⟨kb, hkb⟩ hab
    refine ⟨ka + kb, ?_⟩
    rw [← hCons a b c hab, hka, hkb, ← Nat.mul_add]
  have hAll : ∀ x : P, Gen C Base x → ∃ k : Nat, val x = d * k := by
    intro x hx
    induction hx with
    | base hb => exact hBase _ hb
    | step _ _ hab iha ihb => exact hClosed.2 _ _ _ iha ihb hab
  refine ⟨hClosed, hAll, ?_⟩
  intro x hNot
  exact (comp_bootstrap_barrier_iff C Base x).mpr
    ⟨fun u => ∃ k : Nat, val u = d * k, hClosed, hNot⟩

/-- Theorem 7 (Bounded Strictly Increasing Conservation Forbids `IsSIW_Strong`):
    Universally on any `{P : Type}` (`0` axioms): if every transition strictly increases a
    `Nat`-valued quantity `val`, then NO nonempty viable `Core` can stay bounded above by
    any ceiling `M`; consequently, any globally bounded strictly increasing system fails
    `IsSIW_Strong`. -/
theorem bounded_strict_conservation_forbids_siw_strong {P : Type}
    (R : P → P → Prop) (val : P → Nat) (M : Nat)
    (hStrict : ∀ x y : P, R x y → val x < val y) :
    (¬ ∃ Core : P → Prop,
      (∀ x, Core x → val x ≤ M) ∧
      (∀ x, Core x → ∃ y, R x y ∧ Core y) ∧
      (∃ x, Core x)) ∧
    ((∀ x : P, val x ≤ M) → ¬ IsSIW_Strong R) := by
  have hNoCore : ¬ ∃ Core : P → Prop,
      (∀ x, Core x → val x ≤ M) ∧
      (∀ x, Core x → ∃ y, R x y ∧ Core y) ∧
      (∃ x, Core x) := by
    rintro ⟨Core, hBound, hCont, ⟨x0, hx0⟩⟩
    have hNo : ∀ (k : Nat) (x : P), Core x → M - val x ≤ k → False := by
      intro k
      induction k with
      | zero =>
        intro x hx hle
        obtain ⟨y, hxy, hy⟩ := hCont x hx
        have hlt : val x < val y := hStrict x y hxy
        have hyM : val y ≤ M := hBound y hy
        have hMle : M ≤ val x := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hle)
        exact Nat.not_lt_of_ge (Nat.le_trans hyM hMle) hlt
      | succ k ih =>
        intro x hx hle
        obtain ⟨y, hxy, hy⟩ := hCont x hx
        have hlt : val x < val y := hStrict x y hxy
        have hsub : M - val y ≤ k := by
          have h1 : M - val y ≤ M - (val x + 1) := Nat.sub_le_sub_left hlt M
          have h2 : M - (val x + 1) = M - val x - 1 := (Nat.sub_sub M (val x) 1).symm
          rw [h2] at h1
          exact Nat.le_trans h1 (Nat.sub_le_sub_right hle 1)
        exact ih y hy hsub
    exact hNo (M - val x0) x0 hx0 (Nat.le_refl _)
  refine ⟨hNoCore, ?_⟩
  rintro hAll ⟨Core, hCont, _, ⟨x, _, hx, _, _, _⟩⟩
  exact hNoCore ⟨Core, fun u _ => hAll u, hCont, ⟨x, hx⟩⟩

/-! ### Section 4: Universal Invariants Across Ontological Regimes (Theorem 8) -/

/-- Bundle of the four regime-neutral universal invariants holding on every `ParticipatoryCore`. -/
def SatisfiesCoreInvariants {P : Type} (C : ParticipatoryCore P) : Prop :=
  ((∀ x, CtxEq C x x) ∧
   (∀ x y, CtxEq C x y → CtxEq C y x) ∧
   (∀ x y z, CtxEq C x y → CtxEq C y z → CtxEq C x z) ∧
   (∀ a a' b b' c, CtxEq C a a' → CtxEq C b b' → (C.comp a b c ↔ C.comp a' b' c))) ∧
  (∀ (Base : P → Prop) (x : P),
    ¬ Gen C Base x ↔ ∃ A : P → Prop, IsCompClosed C Base A ∧ ¬ A x) ∧
  (HasExtensionalInterfaceLaw C ↔
    ∀ a b c1 c2 : P, C.comp a b c1 → C.comp a b c2 → ∀ e z : P, C.comp c1 e z ↔ C.comp c2 e z) ∧
  (∀ (Base : P → Prop) (t : P) (Cut : P → Prop),
    (∀ tr : GenTree C Base t, ∃ u, UsesNode tr u ∧ Cut u) →
    ¬ ∃ tr : GenTree C Base t, ∀ u, UsesNode tr u → ¬ Cut u)

/-- Theorem 8 (Universal Invariants Hold Uniformly Across All Ontological Regimes):
    The four core laws hold for every `ParticipatoryCore P` and instantiate identically on
    strict asymmetric hierarchy (`hierCore`), symmetric non-hierarchical reciprocity
    (`recipCore`), and context-reversing relative fundamentality (`relFundCore`) —
    privileging none of them. -/
theorem universal_invariants_hold_across_all_ontological_regimes :
    (∀ {P : Type} (C : ParticipatoryCore P), SatisfiesCoreInvariants C) ∧
    SatisfiesCoreInvariants hierCore ∧
    SatisfiesCoreInvariants recipCore ∧
    SatisfiesCoreInvariants relFundCore := by
  have hUniv : ∀ {P : Type} (C : ParticipatoryCore P), SatisfiesCoreInvariants C := by
    intro P C
    have hEq := ctxEq_equiv_and_unselective_collapse C
    refine ⟨⟨hEq.1, hEq.2.1, hEq.2.2.1, ctxEq_input_congruence_universal C⟩,
            comp_bootstrap_barrier_iff C,
            extensional_interface_algebra_iff_unique_outcome_mod_ctxEq C,
            hitting_cut_eliminates_all_derivation_trees C⟩
  exact ⟨hUniv, hUniv hierCore, hUniv recipCore, hUniv relFundCore⟩

end GRF.CrossScaleFitnessAndConservation
