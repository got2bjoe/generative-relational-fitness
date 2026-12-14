/-
  GRF/ThreeOntologiesAndAsymmetry.lean

  Phase Z — Stage 2 (`Z1–Z4`, `Z10`, `CE77–CE78`): The Three Ontological Orientations,
  Inseparable Explanatory Asymmetry, & Competing Metaphysical Rivals (`0` `Classical.choice`).

  Implements the Dec 7–8 `Final Ontological Clarification`:
    - Does NOT presume strict relation-over-process dominance (`ConstPrior Rel Proc` is shown
      impossible when Relation and Process are mutually constitutive `MutConst`).
    - Formalizes `InseparableAsymPair`: two roles that coexist symmetrically (`MutConst`) yet carry
      strictly asymmetric explanatory signatures (symmetric compatibility vs directed transition step),
      while jointly enjoying strict `ConstPrior` over derivative stabilized form (`HasForm`).
    - Tests strongest competing accounts from `.21` PDFs: Esfeld–Deckert–Oldofredi structural atomism
      (`Z-F2`), Rovelli observer-relative quantum mechanics (`Z-F3`), and Tegmark static timeless block
      (`Z-F6`), proving both Esfeld atomism and Rovelli relationalism satisfy `IsSIW_Strong` whereas
      pure static identity (`x = y` without becoming) fails `IsSIW_Strong`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.GRFWorldCore
import GRF.RelativeFundamentality
import GRF.FormalHardening

namespace GRF.ThreeOntologiesAndAsymmetry

open GRF.GRFWorldCore
open GRF.RelativeFundamentality
open GRF.FormalHardening

/-! ### 1. Modes of Constitution & Inseparable Explanatory Asymmetry (`Z3`, `Z4`) -/

/-- Three organizational loci in a unified occurrence space (`Fin 3`-independent inductive type):
    - `primordial`: relation + process without stabilized material remainder;
    - `embodied`: relation + process + stabilized derivative form;
    - `residue`: inert trace / remainder without living relation-process regeneration. -/
inductive OntoLocus where
  | primordial
  | embodied
  | residue
  deriving DecidableEq, Repr

/-- Living relational fitting holds at primordial and embodied loci. -/
def RelRole : OntoLocus → Prop
  | .primordial => True
  | .embodied   => True
  | .residue    => False

/-- Living generative process articulation holds at primordial and embodied loci. -/
def ProcRole : OntoLocus → Prop
  | .primordial => True
  | .embodied   => True
  | .residue    => False

/-- Stabilized living manifestation (`HasForm` / `Zōē` locus) requires BOTH `RelRole` and `ProcRole`,
    occurring only at `.embodied` while absent from `.primordial`. -/
def HasLiveForm : OntoLocus → Prop
  | .embodied => True
  | _         => False

/-- Structural signature of an explanatory role within a unified occurrence:
    `RelSig` checks symmetric mutual admissibility; `ProcSig` tracks directed step transition. -/
def RelCompat : Bool → Bool → Prop := fun b1 b2 => b1 = b2 ∨ b1 ≠ b2 -- bidirectional admissibility
def DirectedProc : Bool → Bool → Prop := fun b1 b2 => b1 = false ∧ b2 = true -- asymmetric directional step

/-- Two roles form an `InseparableAsymPair` over `M` when they are mutually constitutive (`MutConst A B`),
    jointly strictly precede a derivative `D`, and carry distinct symmetric vs directed operational signatures. -/
structure InseparableAsymPair (RelSig ProcSig : Bool → Bool → Prop) : Prop where
  mutualExtent : MutConst RelRole ProcRole
  primordialOverForm : ConstPrior RelRole HasLiveForm
  relIsSymmetric : ∀ x y, RelSig x y → RelSig y x
  procIsAsymmetric : ∃ x y, ProcSig x y ∧ ¬ ProcSig y x

/-- Counterexample CE77 (`Z3` + Final Clarification, `0` axioms `[]`):
    1. Strict `ConstPrior RelRole ProcRole` is IMPOSSIBLE when Relation and Process are mutually
       constitutive (`MutConst RelRole ProcRole`), honoring the Final Ontological Clarification;
    2. Nevertheless `InseparableAsymPair RelCompat DirectedProc` holds (`0` contradiction): Relation
       and Process coexist inseparably with distinct symmetric-admissibility vs directed-becoming roles,
       while jointly holding strict `ConstPrior` over derivative `HasLiveForm`. -/
theorem z3_ce77_strict_constprior_fails_on_inseparable_pair_resolved_by_asym_unity :
    (MutConst RelRole ProcRole ∧ ¬ ConstPrior RelRole ProcRole ∧ ¬ ConstPrior ProcRole RelRole) ∧
    InseparableAsymPair RelCompat DirectedProc ∧
    (ConstPrior RelRole HasLiveForm ∧ ConstPrior ProcRole HasLiveForm) := by
  have hMut : MutConst RelRole ProcRole := by
    intro m; cases m <;> exact Iff.rfl
  have hNoConst := w1_seven_way_fundamentality_separation.2.2.1 RelRole ProcRole hMut
  have hFormRel : ConstPrior RelRole HasLiveForm := by
    refine ⟨?_, .primordial, trivial, fun h => False.elim h⟩
    intro m hm; cases m <;> trivial
  have hFormProc : ConstPrior ProcRole HasLiveForm := by
    refine ⟨?_, .primordial, trivial, fun h => False.elim h⟩
    intro m hm; cases m <;> trivial
  refine ⟨⟨hMut, hNoConst.2.2.1, hNoConst.2.2.2⟩,
    ⟨hMut, hFormRel, ?_, ⟨false, true, ⟨rfl, rfl⟩, fun h => Bool.noConfusion h.1⟩⟩,
    ⟨hFormRel, hFormProc⟩⟩
  intro x y _
  cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr Bool.noConfusion

/-! ### 2. Competing Ontologies at Full Strength: Esfeld (`Z-F2`), Rovelli (`Z-F3`), Tegmark (`Z-F6`) (`Z2`, `Z10`) -/

/-- Strongest Esfeld–Deckert–Oldofredi (`Z-F2`) structural atomism step over 3 matter-point
    configurations (`Fin 3`): ZERO intrinsic monadic properties; pure spatial-distance permutation step. -/
def esfeldStep (u v : Fin 3) : Prop :=
  v.val = (u.val + 1) % 3

/-- Strongest Rovelli (`Z-F3`) Relational Quantum Mechanics interaction step: state indexed strictly
    by `(observer × system)` (`Bool × Fin 3`), where interactions couple distinct observer perspectives. -/
def rovelliRelStep (p1 p2 : Bool × Fin 3) : Prop :=
  p1.1 ≠ p2.1 ∧ p2.2.val = (p1.2.val + 1) % 3

/-- Pure static timeless mathematical identity (`Z-F6` static reading without becoming): only `x = y`. -/
def tegmarkStaticStep (u v : Fin 3) : Prop :=
  u = v

/-- Counterexample CE78 (`Z2` / `Z10`, `0` axioms `[]` — Full-Strength Substance & RQM Rivals vs Timeless Block):
    1. Esfeld's relational matter-point atomism (`Z-F2`) genuinely achieves `IsSIW_Strong` (`¬` strawman);
    2. Rovelli's observer-relative interaction (`Z-F3`) genuinely achieves `IsSIW_Strong` without a global state;
    3. Pure static identity (`tegmarkStaticStep`, `u = v` without becoming) fails `IsSIW_Strong`. -/
theorem z2_ce78_esfeld_structural_atomism_and_floridi_isr_rivals_vs_timeless_block :
    IsSIW_Strong esfeldStep ∧
    IsSIW_Strong rovelliRelStep ∧
    ¬ IsSIW_Strong tegmarkStaticStep := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro u _
      exact ⟨⟨(u.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, rfl, trivial⟩
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩,
        trivial, trivial, rfl, ?_⟩
      intro hbad
      change (1 : Nat) = 2 at hbad
      cases hbad
    · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, trivial, trivial, by decide, rfl⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro p _
      exact ⟨(!p.1, ⟨(p.2.val + 1) % 3, Nat.mod_lt _ (by decide)⟩),
        ⟨by cases p.1 <;> exact Bool.noConfusion, rfl⟩, trivial⟩
    · refine ⟨(false, ⟨0, by decide⟩), (true, ⟨0, by decide⟩), (true, ⟨1, by decide⟩),
        trivial, trivial, ⟨Bool.noConfusion, rfl⟩, ?_⟩
      intro hbad
      exact hbad.1 rfl
    · refine ⟨(false, ⟨0, by decide⟩), (true, ⟨1, by decide⟩), trivial, trivial,
        by decide, ⟨Bool.noConfusion, rfl⟩⟩
  · rintro ⟨_, _, _, ⟨x, y, _, _, hne, hEq⟩⟩
    exact hne hEq

end GRF.ThreeOntologiesAndAsymmetry
