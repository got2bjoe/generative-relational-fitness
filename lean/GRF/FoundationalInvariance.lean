/-
  GRF/FoundationalInvariance.lean

  Phase M4 — Foundational Invariance vs. Representational Equivalence.

  Establishes exact boundaries separating invariant structural laws from
  formal/ontological commitments:
    1. Pure-Transport Invariance (zero `Classical.choice`): across ANY lossless
       relational isomorphism `RelIso G₁ G₂` between distinct substrates, all
       four provisional relational predicates (`Adm`, `FitProj`,
       `ArticDistinguishes` & `HasArticulation`, and `OrgCompatible`) are
       strictly preserved — with ZERO metrics, ZERO probability, ZERO clocks,
       and ZERO Classical.choice.
    2. Counterexample CE9 (0 axioms): formal bi-interpretability / isomorphism
       cannot distinguish ontologically distinct interpretations (timeless
       static incidence vs. temporal state-transition dynamics).
    3. Lossy Coarse-Graining Contrast (0 axioms): unlike lossless isomorphisms,
       collapsing context distinctions to a single `Unit` point destroys 1-step
       context discrimination (`¬ HasArticulation`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.WisdomLogosPolarity

namespace GRF.FoundationalInvariance

open GRF.WisdomLogosPolarity

/-- Lossless substrate/representation isomorphism between two generative occurrences
    `G₁ : GenRel C₁ E₁` and `G₂ : GenRel C₂ E₂` (extends K4.1 to occurrence relations). -/
structure RelIso {C₁ : Type u} {E₁ : Type v} {C₂ : Type w} {E₂ : Type x}
    (G₁ : GenRel C₁ E₁) (G₂ : GenRel C₂ E₂) where
  fC : C₁ → C₂
  gC : C₂ → C₁
  fE : E₁ → E₂
  gE : E₂ → E₁
  leftC : ∀ c₁ : C₁, gC (fC c₁) = c₁
  rightC : ∀ c₂ : C₂, fC (gC c₂) = c₂
  leftE : ∀ e₁ : E₁, gE (fE e₁) = e₁
  rightE : ∀ e₂ : E₂, fE (gE e₂) = e₂
  preserves : ∀ c e c', G₁ c e c' ↔ G₂ (fC c) (fE e) (fC c')

/-- Transport a partial organizing operation across an isomorphism `RelIso G₁ G₂`. -/
def transportOp {C₁ : Type u} {E₁ : Type v} {C₂ : Type w} {E₂ : Type x}
    {G₁ : GenRel C₁ E₁} {G₂ : GenRel C₂ E₂}
    (iso : RelIso G₁ G₂) (op₁ : E₁ → E₁ → Option E₁) : E₂ → E₂ → Option E₂ :=
  fun e₁ e₂ => Option.map iso.fE (op₁ (iso.gE e₁) (iso.gE e₂))

private theorem relIso_preserves_rev {G₁ : GenRel C₁ E₁} {G₂ : GenRel C₂ E₂}
    (iso : RelIso G₁ G₂) (c₂ : C₂) (e₂ : E₂) (c₂' : C₂) :
    G₂ c₂ e₂ c₂' ↔ G₁ (iso.gC c₂) (iso.gE e₂) (iso.gC c₂') := by
  have h := (iso.preserves (iso.gC c₂) (iso.gE e₂) (iso.gC c₂')).symm
  rw [iso.rightC c₂, iso.rightE e₂, iso.rightC c₂'] at h
  exact h

private theorem relIso_adm_iff {G₁ : GenRel C₁ E₁} {G₂ : GenRel C₂ E₂}
    (iso : RelIso G₁ G₂) (c : C₁) (e : E₁) :
    Adm G₁ c e ↔ Adm G₂ (iso.fC c) (iso.fE e) := by
  constructor
  · rintro ⟨c', hc'⟩
    exact ⟨iso.fC c', (iso.preserves c e c').mp hc'⟩
  · rintro ⟨c₂', hc₂'⟩
    refine ⟨iso.gC c₂', (iso.preserves c e (iso.gC c₂')).mpr ?_⟩
    rw [iso.rightC c₂']
    exact hc₂'

private theorem relIso_adm_rev_iff {G₁ : GenRel C₁ E₁} {G₂ : GenRel C₂ E₂}
    (iso : RelIso G₁ G₂) (c₂ : C₂) (e₂ : E₂) :
    Adm G₂ c₂ e₂ ↔ Adm G₁ (iso.gC c₂) (iso.gE e₂) := by
  have h := (relIso_adm_iff iso (iso.gC c₂) (iso.gE e₂)).symm
  rw [iso.rightC c₂, iso.rightE e₂] at h
  exact h

/-- M4.1 (Substrate-Independent Predicate-Transport Invariance, `[propext]` only):
    Every lossless relational isomorphism preserves `Adm`, `FitProj`,
    `ArticDistinguishes` & `HasArticulation`, and `OrgCompatible`, without
    metrics, probability, clocks, or `Classical.choice`. -/
theorem m4_full_triad_transport_invariance {C₁ : Type u} {E₁ : Type v} {C₂ : Type w} {E₂ : Type x}
    {G₁ : GenRel C₁ E₁} {G₂ : GenRel C₂ E₂}
    (iso : RelIso G₁ G₂) (op₁ : E₁ → E₁ → Option E₁) :
    (∀ c e, Adm G₁ c e ↔ Adm G₂ (iso.fC c) (iso.fE e)) ∧
    (∀ c e, FitProj G₁ c e ↔ FitProj G₂ (iso.fC c) (iso.fE e)) ∧
    (∀ e c₁ c₁', ArticDistinguishes G₁ e c₁ c₁' ↔
      ArticDistinguishes G₂ (iso.fE e) (iso.fC c₁) (iso.fC c₁')) ∧
    (HasArticulation G₁ ↔ HasArticulation G₂) ∧
    (OrgCompatible G₁ op₁ ↔ OrgCompatible G₂ (transportOp iso op₁)) := by
  refine ⟨relIso_adm_iff iso, ?_, ?_, ?_, ?_⟩
  · intro c e
    constructor
    · rintro ⟨hadm, hcont⟩
      refine ⟨(relIso_adm_iff iso c e).mp hadm, ?_⟩
      intro c₂' hc₂'
      have hg : G₁ c e (iso.gC c₂') := by
        apply (iso.preserves c e (iso.gC c₂')).mpr
        rw [iso.rightC c₂']
        exact hc₂'
      rcases hcont (iso.gC c₂') hg with ⟨e', c'', hc''⟩
      refine ⟨iso.fE e', iso.fC c'', ?_⟩
      have h2 := (iso.preserves (iso.gC c₂') e' c'').mp hc''
      rw [iso.rightC c₂'] at h2
      exact h2
    · rintro ⟨hadm, hcont⟩
      refine ⟨(relIso_adm_iff iso c e).mpr hadm, ?_⟩
      intro c' hc'
      rcases hcont (iso.fC c') ((iso.preserves c e c').mp hc') with ⟨e₂', c₂'', hc₂''⟩
      refine ⟨iso.gE e₂', iso.gC c₂'', (iso.preserves c' (iso.gE e₂') (iso.gC c₂'')).mpr ?_⟩
      rw [iso.rightE e₂', iso.rightC c₂'']
      exact hc₂''
  · intro e c₁ c₁'
    unfold ArticDistinguishes
    rw [relIso_adm_iff iso c₁ e, relIso_adm_iff iso c₁' e]
  · constructor
    · rintro ⟨e, c₁, c₁', hdist⟩
      refine ⟨iso.fE e, iso.fC c₁, iso.fC c₁', ?_⟩
      unfold ArticDistinguishes at hdist ⊢
      rw [← relIso_adm_iff iso c₁ e, ← relIso_adm_iff iso c₁' e]
      exact hdist
    · rintro ⟨e₂, c₂, c₂', hdist⟩
      refine ⟨iso.gE e₂, iso.gC c₂, iso.gC c₂', ?_⟩
      unfold ArticDistinguishes at hdist ⊢
      rw [← relIso_adm_rev_iff iso c₂ e₂, ← relIso_adm_rev_iff iso c₂' e₂]
      exact hdist
  · constructor
    · intro hOrg₁ y₁ y₂ y₃ hyop c₂
      dsimp [transportOp] at hyop
      cases hcase : op₁ (iso.gE y₁) (iso.gE y₂) with
      | none =>
        rw [hcase] at hyop
        cases hyop
      | some e₃ =>
        rw [hcase, Option.map_some, Option.some.injEq] at hyop
        subst hyop
        rw [relIso_adm_rev_iff iso c₂ (iso.fE e₃), iso.leftE e₃]
        rw [hOrg₁ (iso.gE y₁) (iso.gE y₂) e₃ hcase (iso.gC c₂)]
        constructor
        · rintro ⟨c₁, hG₁, hadm₁⟩
          refine ⟨iso.fC c₁, (relIso_preserves_rev iso c₂ y₁ (iso.fC c₁)).mpr ?_, ?_⟩
          · rw [iso.leftC c₁]
            exact hG₁
          · rw [relIso_adm_rev_iff iso (iso.fC c₁) y₂, iso.leftC c₁]
            exact hadm₁
        · rintro ⟨c₂', hG₂, hadm₂⟩
          refine ⟨iso.gC c₂', (relIso_preserves_rev iso c₂ y₁ c₂').mp hG₂, ?_⟩
          exact (relIso_adm_rev_iff iso c₂' y₂).mp hadm₂
    · intro hOrg₂ e₁ e₂ e₃ hop₁ c₁
      have htrans : transportOp iso op₁ (iso.fE e₁) (iso.fE e₂) = some (iso.fE e₃) := by
        dsimp [transportOp]
        rw [iso.leftE e₁, iso.leftE e₂, hop₁]
        rfl
      rw [relIso_adm_iff iso c₁ e₃]
      rw [hOrg₂ (iso.fE e₁) (iso.fE e₂) (iso.fE e₃) htrans (iso.fC c₁)]
      constructor
      · rintro ⟨c₂', hG₂, hadm₂⟩
        refine ⟨iso.gC c₂', (iso.preserves c₁ e₁ (iso.gC c₂')).mpr ?_, ?_⟩
        · rw [iso.rightC c₂']
          exact hG₂
        · rw [relIso_adm_iff iso (iso.gC c₂') e₂, iso.rightC c₂']
          exact hadm₂
      · rintro ⟨c', hG₁, hadm₁⟩
        exact ⟨iso.fC c', (iso.preserves c₁ e₁ c').mp hG₁, (relIso_adm_iff iso c' e₂).mp hadm₁⟩

/-! ## Counterexample CE9: Representational Equivalence ≠ Ontological Identity -/

/-- Ontology A: A timeless, non-temporal incidence structure over contexts & constraints. -/
structure StaticIncidence (C : Type u) (E : Type v) where
  inc : GenRel C E

/-- Ontology B: A temporal state-transition dynamics over clock states & actions. -/
structure DynamicTransition (S : Type u) (A : Type v) where
  step : GenRel S A

def staticToDynamic {C : Type u} {E : Type v} (S : StaticIncidence C E) :
    DynamicTransition C E :=
  ⟨S.inc⟩

def dynamicToStatic {C : Type u} {E : Type v} (D : DynamicTransition C E) :
    StaticIncidence C E :=
  ⟨D.step⟩

/-- Counterexample CE9 (0 axioms — Refutes the conflation of representational
    isomorphism with ontological uniqueness):
    Any timeless `StaticIncidence` admits an exact, zero-loss `RelIso` AND
    exact definitional round-trip bijection (`rfl`) with a temporal
    `DynamicTransition`. Formal isomorphism preserves invariant roles across
    both, yet cannot determine on mathematical grounds alone whether the
    underlying reality is static incidence or temporal transition. -/
theorem m4_ce9_representational_equiv_not_ontological_uniqueness {C E : Type u}
    (S : StaticIncidence C E) :
    (dynamicToStatic (staticToDynamic S) = S) ∧
    (∀ D : DynamicTransition C E, staticToDynamic (dynamicToStatic D) = D) ∧
    Nonempty (RelIso S.inc (staticToDynamic S).step) := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  exact ⟨{
    fC := id
    gC := id
    fE := id
    gE := id
    leftC := fun _ => rfl
    rightC := fun _ => rfl
    leftE := fun _ => rfl
    rightE := fun _ => rfl
    preserves := fun _ _ _ => Iff.rfl
  }⟩

/-- Lossy coarse-graining of `G_id` onto a single `Unit` context preserves
    existence of participation (`Adm`) while destroying 1-step discrimination (`¬ HasArticulation`). -/
def G_unit_collapsed : GenRel Unit (Fin 2) :=
  fun _ e _ => ∃ c c' : Fin 2, G_id c e c'

/-- M4.2 (Lossy Coarse-Graining Contrast, 0 axioms):
    Unlike lossless `RelIso`, collapsing contexts into `Unit` erases all
    1-step context discrimination (`¬ HasArticulation`). -/
theorem m4_lossy_coarse_graining_breaks_articulation :
    Adm G_unit_collapsed () ⟨0, by decide⟩ ∧
    ¬ HasArticulation G_unit_collapsed := by
  refine ⟨⟨(), ⟨0, by decide⟩, ⟨0, by decide⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨_, ⟨⟩, ⟨⟩, hdist⟩
  exact hdist Iff.rfl

end GRF.FoundationalInvariance
