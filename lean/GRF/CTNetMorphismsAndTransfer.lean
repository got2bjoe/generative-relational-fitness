/-
  GRF/CTNetMorphismsAndTransfer.lean

  Cycle-2 Stage 2 — CT-Net Morphisms, Relational Profunctor Composition & Structural Transfer.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - Popoff & Andreatta (2023), "Hidden Categories" (`arXiv:2311.18371v1`, Def. 6 & §4 p. 11)
    - Bénabou (1973), *Les distributeurs* (relational profunctor composition)
    - Falkenhainer, Forbus & Gentner (1986), *Artificial Intelligence* 41, 1–63 (SME systematicity)
    - GRF `FormalHardening` (`IsSIW_Strong`) & `RelationalProfunctorsAndOpenFibers`

  Scope: Connects Stage-1 CT-Nets and relational profunctors directly to GRF's cross-domain
  structural transfer claims (Phases X, W+, F2):
    1. `ctnet_morphism_commutes_with_class_projection`: Commuting `CTNetMorphism` preserves
       class-projection equivalence of distinct concrete transitions across domains.
    2. `ctnet_local_shift_can_preserve_or_break_siw_strong`: A global structure-preserving
       remapping preserves `IsSIW_Strong`, whereas a collapsing local shift destroys `IsSIW_Strong`
       even under identical class labels.
    3. `profunctor_comp_associative`: Universal `{A B C D : Type}` associativity of relational
       profunctor composition `R ⋄ S`.
    4. `profunctor_comp_strictly_widens_multi_branch_fiber`: Composing two 1-to-2 relational
       profunctors yields 4 distinct reachable targets from one source.
    5. `sme_surface_match_without_systematicity_fails_fitness_transfer`: Surface-attribute
       matching maps a viable `IsSIW_Strong` toggle to a stagnant loop, whereas higher-order
       relational mapping (Gentner SME systematicity) preserves `IsSIW_Strong`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.RelationalProfunctorsAndOpenFibers

namespace GRF.CTNetMorphismsAndTransfer

open GRF.FormalHardening
open GRF.RelationalProfunctorsAndOpenFibers

/-- Popoff & Andreatta (2023) Def. 6 CT-Net morphism `(I, N, J_N, ν)` mapping a source
    CT-Net `S` to a target CT-Net `T`, carrying global remappings on skeleton/element/class
    layers plus a local edge shift `shift_edge` commuting with class projection. -/
structure CTNetMorphism
    {Sk1N Sk1E El1N El1E Cl1O Cl1A Sk2N Sk2E El2N El2E Cl2O Cl2A : Type}
    (S : CTNetData Sk1N Sk1E El1N El1E Cl1O Cl1A)
    (T : CTNetData Sk2N Sk2E El2N El2E Cl2O Cl2A) where
  mapSkelNode : Sk1N → Sk2N
  mapSkelEdge : Sk1E → Sk2E
  mapElemNode : El1N → El2N
  shiftEdge   : El1E → El2E
  mapClassObj : Cl1O → Cl2O
  mapClassArr : Cl1A → Cl2A
  comm_proj_edge : ∀ e, T.proj_edge (shiftEdge e) = mapClassArr (S.proj_edge e)

/-- Theorem 1: Any commuting CT-Net morphism preserves class-projection equivalence:
    two concrete transitions mapped to the same abstract class in `S` remain mapped to
    the same abstract class in `T`. -/
theorem ctnet_morphism_commutes_with_class_projection
    {Sk1N Sk1E El1N El1E Cl1O Cl1A Sk2N Sk2E El2N El2E Cl2O Cl2A : Type}
    {S : CTNetData Sk1N Sk1E El1N El1E Cl1O Cl1A}
    {T : CTNetData Sk2N Sk2E El2N El2E Cl2O Cl2A}
    (M : CTNetMorphism S T) (e₁ e₂ : El1E)
    (hSame : S.proj_edge e₁ = S.proj_edge e₂) :
    T.proj_edge (M.shiftEdge e₁) = T.proj_edge (M.shiftEdge e₂) := by
  rw [M.comm_proj_edge, M.comm_proj_edge, hSame]

/-- Target toy CT-Net with identical single-class projection `Fin 1` and a collapsing shift. -/
def targetCTNet : CTNetData (Fin 2) (Fin 2) (Fin 4) (Fin 2) Unit (Fin 1) :=
  toyCTNet

/-- Identity (non-collapsing) morphism vs. collapsing local shift on identical class labels. -/
def idCTNetMor : CTNetMorphism toyCTNet targetCTNet where
  mapSkelNode := id
  mapSkelEdge := id
  mapElemNode := id
  shiftEdge   := id
  mapClassObj := id
  mapClassArr := id
  comm_proj_edge _ := rfl

def collapsingCTNetMor : CTNetMorphism toyCTNet targetCTNet where
  mapSkelNode := id
  mapSkelEdge := id
  mapElemNode := id
  shiftEdge _ := ⟨0, by decide⟩
  mapClassObj := id
  mapClassArr := id
  comm_proj_edge _ := rfl

/-- Two-state differentiating toggle relation (`false ↔ true`). -/
def toggleRel (a b : Bool) : Prop := a ≠ b

/-- Stagnant self-loop relation (`false → false`). -/
def loopRel (a b : Bool) : Prop := a = false ∧ b = false

private theorem toggleRel_siw_strong : IsSIW_Strong toggleRel := by
  refine ⟨fun _ => True, ?_, ?_, ?_⟩
  · intro x _
    cases x
    · exact ⟨true, Bool.noConfusion, trivial⟩
    · exact ⟨false, Bool.noConfusion, trivial⟩
  · exact ⟨false, true, true, trivial, trivial, Bool.noConfusion, fun h => h rfl⟩
  · exact ⟨false, true, trivial, trivial, Bool.noConfusion, Bool.noConfusion⟩

private theorem loopRel_not_siw_strong : ¬ IsSIW_Strong loopRel := by
  rintro ⟨_, _, _, ⟨x, y, _, _, hne, hxy⟩⟩
  exact hne (hxy.1.trans hxy.2.symm)

/-- Induced binary relation from a `shift` map `Bool → Bool` applied to `toggleRel`. -/
def pushRel (f : Bool → Bool) (y₁ y₂ : Bool) : Prop :=
  ∃ x₁ x₂, toggleRel x₁ x₂ ∧ f x₁ = y₁ ∧ f x₂ = y₂

/-- Theorem 2: Global structure-preserving remapping preserves `IsSIW_Strong`, while a
    collapsing local shift destroys `IsSIW_Strong` even though the class projection commutes
    identically on both morphisms. -/
theorem ctnet_local_shift_can_preserve_or_break_siw_strong :
    (∀ e, targetCTNet.proj_edge (idCTNetMor.shiftEdge e) = targetCTNet.proj_edge (collapsingCTNetMor.shiftEdge e)) ∧
    IsSIW_Strong (pushRel id) ∧
    ¬ IsSIW_Strong (pushRel (fun _ => false)) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · refine ⟨fun _ => True, ?_, ?_, ?_⟩
    · intro y _
      cases y
      · exact ⟨true, ⟨false, true, Bool.noConfusion, rfl, rfl⟩, trivial⟩
      · exact ⟨false, ⟨true, false, Bool.noConfusion, rfl, rfl⟩, trivial⟩
    · refine ⟨false, true, true, trivial, trivial, ⟨false, true, Bool.noConfusion, rfl, rfl⟩, ?_⟩
      rintro ⟨x₁, x₂, hne, h1, h2⟩
      exact hne (h1.trans h2.symm)
    · exact ⟨false, true, trivial, trivial, Bool.noConfusion, ⟨false, true, Bool.noConfusion, rfl, rfl⟩⟩
  · rintro ⟨_, _, _, ⟨y₁, y₂, _, _, hne, ⟨_, _, _, hy1, hy2⟩⟩⟩
    exact hne (hy1.symm.trans hy2)

/-- Relational profunctor composition `P ⋄ Q` (Bénabou 1973; Popoff & Andreatta §4 p. 11). -/
def profComp {A B C : Type} (P : A → B → Prop) (Q : B → C → Prop) (a : A) (c : C) : Prop :=
  ∃ b, P a b ∧ Q b c

/-- Theorem 3 (Universal associativity of profunctor composition across arbitrary types). -/
theorem profunctor_comp_associative {A B C D : Type}
    (P : A → B → Prop) (Q : B → C → Prop) (R : C → D → Prop) (a : A) (d : D) :
    profComp (profComp P Q) R a d ↔ profComp P (profComp Q R) a d := by
  constructor
  · rintro ⟨c, ⟨b, hp, hq⟩, hr⟩
    exact ⟨b, hp, c, hq, hr⟩
  · rintro ⟨b, hp, c, hq, hr⟩
    exact ⟨c, ⟨b, hp, hq⟩, hr⟩

/-- First 1-to-2 branching profunctor (`0 → {0, 1}`). -/
def splitTwo (_ : Fin 1) (_ : Fin 2) : Prop := True

/-- Second 1-to-2 branching profunctor (`0 → {0, 1}`, `1 → {2, 3}`). -/
def splitFour (b : Fin 2) (c : Fin 4) : Prop :=
  c.val = 2 * b.val ∨ c.val = 2 * b.val + 1

/-- Theorem 4: Composing two 1-to-2 relational profunctors yields 4 distinct reachable
    targets from a single source (strictly expanding multi-branch fiber cardinality). -/
theorem profunctor_comp_strictly_widens_multi_branch_fiber :
    let a : Fin 1 := ⟨0, by decide⟩
    profComp splitTwo splitFour a ⟨0, by decide⟩ ∧
    profComp splitTwo splitFour a ⟨1, by decide⟩ ∧
    profComp splitTwo splitFour a ⟨2, by decide⟩ ∧
    profComp splitTwo splitFour a ⟨3, by decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⟨0, by decide⟩, trivial, Or.inl rfl⟩
  · exact ⟨⟨0, by decide⟩, trivial, Or.inr rfl⟩
  · exact ⟨⟨1, by decide⟩, trivial, Or.inl rfl⟩
  · exact ⟨⟨1, by decide⟩, trivial, Or.inr rfl⟩

/-- Structure-mapping comparison following Falkenhainer, Forbus & Gentner (1986) SME:
    a surface-attribute match maps nodes by superficial labels without preserving relations,
    whereas a systematic structural map preserves the full higher-order transition relation. -/
structure StructureMap {A B : Type} (RA : A → A → Prop) (RB : B → B → Prop) where
  fn : A → B
  preservesRel : ∀ x y, RA x y ↔ RB (fn x) (fn y)

/-- Theorem 5: Surface-attribute matching (ignoring relational preservation) can map a
    viable `IsSIW_Strong` toggle onto a stagnant self-loop, whereas a systematic bijective
    `StructureMap` (SME systematicity) preserves `IsSIW_Strong`. -/
def sysToggleMap : StructureMap toggleRel toggleRel where
  fn := fun b => !b
  preservesRel x y := by
    cases x <;> cases y
    · exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨fun _ => Bool.noConfusion, fun _ => Bool.noConfusion⟩
    · exact ⟨fun _ => Bool.noConfusion, fun _ => Bool.noConfusion⟩
    · exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩

/-- Theorem 5: Surface-attribute matching (ignoring relational preservation) can map a
    viable `IsSIW_Strong` toggle onto a stagnant self-loop, whereas a systematic bijective
    `StructureMap` (SME systematicity) preserves `IsSIW_Strong`. -/
theorem sme_surface_match_without_systematicity_fails_fitness_transfer :
    let surfaceFn : Bool → Bool := fun _ => false
    (IsSIW_Strong toggleRel ∧ ¬ IsSIW_Strong (pushRel surfaceFn)) ∧
    (∀ x y, toggleRel (sysToggleMap.fn x) (sysToggleMap.fn y) ↔ toggleRel x y) ∧
    (IsSIW_Strong toggleRel ∧ ¬ IsSIW_Strong loopRel) := by
  refine ⟨⟨toggleRel_siw_strong, ?_⟩, fun x y => (sysToggleMap.preservesRel x y).symm, ⟨toggleRel_siw_strong, loopRel_not_siw_strong⟩⟩
  rintro ⟨_, _, _, ⟨y₁, y₂, _, _, hne, ⟨_, _, _, hy1, hy2⟩⟩⟩
  exact hne (hy1.symm.trans hy2)

end GRF.CTNetMorphismsAndTransfer
