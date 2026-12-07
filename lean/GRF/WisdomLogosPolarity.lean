/-
  GRF/WisdomLogosPolarity.lean

  Phase M3 — Single-Occurrence Relational Projections & Formal Predicate Separations.

  Continuity Note:
    The historical module/namespace name `GRF.WisdomLogosPolarity` is preserved
    without deleting files or breaking downstream dependencies. Per the repository
    Publication Boundary and Corrective Audit (`docs/CORRECTIVE_AUDIT_AND_BOUNDARY_REVIEW.md`),
    all active mathematical definitions and interpretations below are strictly secular
    and distinguish provisional formal predicates from the broader philosophical
    concepts they provisionally model.

  Formal Setup:
    Start from ONE primitive ternary transition/compatibility relation
    `G : C → E → C → Prop` and define three distinct mathematical projections:
      1. `FitProj G c e`: provisional 1-step admissibility + continuation predicate
         (a partial formal analogue of relational fitness — NOT an exhaustive
         definition of Wisdom).
      2. `ArticDistinguishes G e c₁ c₂`: provisional 1-step context-discrimination
         predicate (a partial formal analogue of consequential articulation —
         NOT synonymous with Intelligence, Wisdom, or philosophical Logos).
      3. `OrgCompatible G op`: provisional sequential composition-compatibility
         predicate on `E` (a restricted formal analogue of informational
         organization — NOT exhausting Intelligence).

  Key Formal Theorems & Separations (`0` `Classical.choice` throughout):
    - Empty (`False`) OR unconstrained total (`True`) `G` yields zero 1-step
      context discrimination (`¬ HasArticulation`), proving discrimination
      requires selective admissibility boundaries.
    - Counterexample CE8 (Formal Predicate Separation): `G_id` and `G_swap`
      share identical `Adm`, identical 1-step discrimination `ArticDistinguishes`,
      and identical 1-step continuation `FitProj`, yet differ relationally
      (`G_id ≠ G_swap`) and invert `OrgCompatible · opId`. Thus the 1-step
      pair `(FitProj, ArticDistinguishes)` neither reconstructs `G` nor
      determines sequential composition compatibility `OrgCompatible`.
      (Note: this tests a purely mathematical sufficiency question; neither
      `ArticDistinguishes` nor intelligence was equated with Logos by Joseph,
      and CE8 does not assert ontological irreducibility.)
    - 1-step discrimination alone does not imply continuation (`FitProj`).
    - Selective `G_id` jointly satisfies `FitProj`, `HasArticulation`, and
      `OrgCompatible` without chronological ordering.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.WisdomLogosPolarity

/-- A single primitive generative occurrence relation `G ⊆ C × E × C`:
    `(c, e, c') ∈ G` means enabling context `c` coherently supports
    participation `e` transitioning into resulting context `c'`. -/
abbrev GenRel (C : Type u) (E : Type v) := C → E → C → Prop

/-- Coherent admissibility under `G`: context `c` can undergo `e`. -/
def Adm (G : GenRel C E) (c : C) (e : E) : Prop :=
  ∃ c' : C, G c e c'

/-- Provisional continuation-fitness projection (`F_G`): `e` is coherently
    admissible from `c` AND keeps every realized outcome `c'` open to at least
    one further transition in `G`. Represents a minimal formal analogue only. -/
def FitProj (G : GenRel C E) (c : C) (e : E) : Prop :=
  Adm G c e ∧ ∀ c' : C, G c e c' → ∃ (e' : E) (c'' : C), G c' e' c''

/-- Provisional 1-step context-discrimination projection (`D_G`): participation
    `e` distinguishes admissibility between contexts `c₁` and `c₂` within `G`. -/
def ArticDistinguishes (G : GenRel C E) (e : E) (c₁ c₂ : C) : Prop :=
  ¬ (Adm G c₁ e ↔ Adm G c₂ e)

/-- `G` possesses non-trivial 1-step context discrimination (`D_G ≠ ∅`). -/
def HasArticulation (G : GenRel C E) : Prop :=
  ∃ (e : E) (c₁ c₂ : C), ArticDistinguishes G e c₁ c₂

/-- Provisional sequential organization compatibility (`O_G`): a partial binary
    operation `op` on `E` whose defined compositions match 2-step transitions in `G`. -/
def OrgCompatible (G : GenRel C E) (op : E → E → Option E) : Prop :=
  ∀ e₁ e₂ e₃ : E, op e₁ e₂ = some e₃ →
    ∀ c : C, Adm G c e₃ ↔ ∃ c₁ : C, G c e₁ c₁ ∧ Adm G c₁ e₂

/-- M3.1a (Empty Occurrence Collapse, 0 axioms):
    Zero admissibility yields zero fitness and zero consequential articulation. -/
theorem m3_empty_G_collapses_both_poles (C : Type u) (E : Type v) :
    let G0 : GenRel C E := fun _ _ _ => False
    (∀ c e, ¬ FitProj G0 c e) ∧ ¬ HasArticulation G0 := by
  refine ⟨?_, ?_⟩
  · intro c e ⟨⟨_, hc'⟩, _⟩
    exact hc'
  · rintro ⟨e, c₁, c₂, hdist⟩
    apply hdist
    constructor <;> rintro ⟨_, hc'⟩ <;> exact False.elim hc'

/-- M3.1b (Unconstrained Chaos Collapses 1-Step Discrimination, 0 axioms):
    A totally permissive occurrence `G := True` satisfies `FitProj` everywhere
    yet annihilates ALL 1-step context discrimination (`¬ HasArticulation`). -/
theorem m3_total_G_collapses_articulation {C : Type u} {E : Type v} (c₀ : C) (e₀ : E) :
    let Gtot : GenRel C E := fun _ _ _ => True
    (∀ c e, FitProj Gtot c e) ∧ ¬ HasArticulation Gtot := by
  refine ⟨?_, ?_⟩
  · intro _ _
    exact ⟨⟨c₀, trivial⟩, fun _ _ => ⟨e₀, c₀, trivial⟩⟩
  · rintro ⟨e, c₁, c₂, hdist⟩
    apply hdist
    constructor <;> intro _ <;> exact ⟨c₀, trivial⟩

/-- M3.1c (Selective Compatibility Necessity, 0 axioms):
    Any non-trivial consequential articulation strictly requires `G` to be
    neither everywhere-false nor everywhere-true (constructively, without Choice). -/
theorem m3_articulation_requires_selective_G {C : Type u} {E : Type v} (G : GenRel C E) :
    HasArticulation G →
    (¬ ∀ c e c', ¬ G c e c') ∧ (¬ ∀ c e c', G c e c') := by
  rintro ⟨e, c₁, c₂, hdist⟩
  refine ⟨?_, ?_⟩
  · intro hallFalse
    apply hdist
    constructor
    · rintro ⟨c', hc'⟩
      exact False.elim (hallFalse c₁ e c' hc')
    · rintro ⟨c', hc'⟩
      exact False.elim (hallFalse c₂ e c' hc')
  · intro hallTrue
    apply hdist
    constructor
    · intro _
      exact ⟨c₂, hallTrue c₂ e c₂⟩
    · intro _
      exact ⟨c₁, hallTrue c₁ e c₁⟩

/-- First witness over `Fin 2 × Fin 2 × Fin 2`: diagonal stabilizing transitions. -/
def G_id : GenRel (Fin 2) (Fin 2) :=
  fun c e c' => (c.val = 0 ∧ e.val = 0 ∧ c'.val = 0) ∨ (c.val = 1 ∧ e.val = 1 ∧ c'.val = 1)

/-- Second witness over `Fin 2 × Fin 2 × Fin 2`: context-swapping transitions. -/
def G_swap : GenRel (Fin 2) (Fin 2) :=
  fun c e c' => (c.val = 0 ∧ e.val = 0 ∧ c'.val = 1) ∨ (c.val = 1 ∧ e.val = 1 ∧ c'.val = 0)

/-- Organizing partial binary operation matching identical participations. -/
def opId : Fin 2 → Fin 2 → Option (Fin 2) :=
  fun e₁ e₂ => if e₁.val == e₂.val then some e₁ else none

private theorem g_id_adm_iff_g_swap_adm (c e : Fin 2) :
    Adm G_id c e ↔ Adm G_swap c e := by
  constructor
  · rintro ⟨c', ⟨hc, he, _⟩ | ⟨hc, he, _⟩⟩
    · exact ⟨⟨1, by decide⟩, Or.inl ⟨hc, he, rfl⟩⟩
    · exact ⟨⟨0, by decide⟩, Or.inr ⟨hc, he, rfl⟩⟩
  · rintro ⟨c', ⟨hc, he, _⟩ | ⟨hc, he, _⟩⟩
    · exact ⟨⟨0, by decide⟩, Or.inl ⟨hc, he, rfl⟩⟩
    · exact ⟨⟨1, by decide⟩, Or.inr ⟨hc, he, rfl⟩⟩

private theorem g_id_fit_iff_g_swap_fit (c e : Fin 2) :
    FitProj G_id c e ↔ FitProj G_swap c e := by
  constructor
  · rintro ⟨hadm, _⟩
    refine ⟨(g_id_adm_iff_g_swap_adm c e).mp hadm, ?_⟩
    rintro c' (⟨_, _, hc'⟩ | ⟨_, _, hc'⟩)
    · exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, Or.inr ⟨hc', rfl, rfl⟩⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl ⟨hc', rfl, rfl⟩⟩
  · rintro ⟨hadm, _⟩
    refine ⟨(g_id_adm_iff_g_swap_adm c e).mpr hadm, ?_⟩
    rintro c' (⟨_, _, hc'⟩ | ⟨_, _, hc'⟩)
    · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, Or.inl ⟨hc', rfl, rfl⟩⟩
    · exact ⟨⟨1, by decide⟩, ⟨1, by decide⟩, Or.inr ⟨hc', rfl, rfl⟩⟩

/-- Counterexample CE8 (Formal Predicate Separation — Refutes the candidate claim
    that 1-step discrimination `ArticDistinguishes` and continuation `FitProj`
    uniquely determine `G` or determine sequential composition compatibility
    `OrgCompatible`):
    `G_id` and `G_swap` share IDENTICAL `Adm`, IDENTICAL `ArticDistinguishes`
    (`D_G`), and IDENTICAL `FitProj` (`F_G`), yet:
      (a) `G_id ≠ G_swap` relationally (1-step projections underdetermine `G`);
      (b) `opId` satisfies `OrgCompatible G_id opId` while failing
          `OrgCompatible G_swap opId` (1-step discrimination does not determine
          multi-step compositional compatibility).
    Note: This is strictly a mathematical separation among provisional ternary-
    relation predicates, not a conflation of intelligence with wisdom/Logos or
    an ontological claim of irreducible substances. -/
theorem m3_ce8_articulation_not_equivalent_to_organization :
    (∀ c e, Adm G_id c e ↔ Adm G_swap c e) ∧
    (∀ e c₁ c₂, ArticDistinguishes G_id e c₁ c₂ ↔ ArticDistinguishes G_swap e c₁ c₂) ∧
    (∀ c e, FitProj G_id c e ↔ FitProj G_swap c e) ∧
    (¬ ∀ c e c', G_id c e c' ↔ G_swap c e c') ∧
    OrgCompatible G_id opId ∧
    ¬ OrgCompatible G_swap opId := by
  refine ⟨g_id_adm_iff_g_swap_adm, ?_, g_id_fit_iff_g_swap_fit, ?_, ?_, ?_⟩
  · intro e c₁ c₂
    unfold ArticDistinguishes
    rw [g_id_adm_iff_g_swap_adm c₁ e, g_id_adm_iff_g_swap_adm c₂ e]
  · intro hEq
    have h0 : G_id ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ :=
      Or.inl ⟨rfl, rfl, rfl⟩
    have hswap := (hEq ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩).mp h0
    rcases hswap with ⟨_, _, hcontra⟩ | ⟨hcontra, _, _⟩ <;> exact absurd hcontra (by decide)
  · intro e₁ e₂ e₃ hop c
    rcases e₁ with ⟨n1, hn1⟩
    rcases e₂ with ⟨n2, hn2⟩
    match n1, n2 with
    | 0, 0 =>
      have hop0 : some (⟨0, hn1⟩ : Fin 2) = some e₃ := hop
      have he3 : e₃ = ⟨0, hn1⟩ := (Option.some.inj hop0).symm
      rw [he3]
      constructor
      · rintro ⟨_, ⟨hc, _, _⟩ | ⟨hc, he1, _⟩⟩
        · exact ⟨⟨0, by decide⟩, Or.inl ⟨hc, rfl, rfl⟩, ⟨⟨0, by decide⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
        · cases he1
      · rintro ⟨c₁, hG, _⟩
        exact ⟨c₁, hG⟩
    | 1, 1 =>
      have hop1 : some (⟨1, hn1⟩ : Fin 2) = some e₃ := hop
      have he3 : e₃ = ⟨1, hn1⟩ := (Option.some.inj hop1).symm
      rw [he3]
      constructor
      · rintro ⟨_, ⟨_, he0, _⟩ | ⟨hc, _, _⟩⟩
        · cases he0
        · exact ⟨⟨1, by decide⟩, Or.inr ⟨hc, rfl, rfl⟩, ⟨⟨1, by decide⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩
      · rintro ⟨c₁, hG, _⟩
        exact ⟨c₁, hG⟩
    | 0, 1 => cases hop
    | 1, 0 => cases hop
    | k + 2, _ => exact False.elim (Nat.not_le_of_gt hn1 (Nat.le_add_left 2 k))
    | _, m + 2 => exact False.elim (Nat.not_le_of_gt hn2 (Nat.le_add_left 2 m))
  · intro hOrg
    have hop0 : opId ⟨0, by decide⟩ ⟨0, by decide⟩ = some ⟨0, by decide⟩ := rfl
    have hadm0 : Adm G_swap ⟨0, by decide⟩ ⟨0, by decide⟩ :=
      ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
    rcases (hOrg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ hop0 ⟨0, by decide⟩).mp hadm0 with
      ⟨c₁, hswap0, ⟨c₂, hswap1⟩⟩
    rcases hswap0 with ⟨_, _, hc1⟩ | ⟨hcontra, _, _⟩
    · rcases hswap1 with ⟨hc1', _, _⟩ | ⟨_, he0, _⟩
      · exact absurd (hc1 ▸ hc1') (by decide)
      · exact absurd he0 (by decide)
    · exact absurd hcontra (by decide)

/-- Continuing vs. terminating generative occurrence on `C = Fin 3, E = Fin 2`. -/
def G_cont : GenRel (Fin 3) (Fin 2) :=
  fun c e c' => c.val = 0 ∧ e.val = 0 ∧ c'.val = 0

def G_term : GenRel (Fin 3) (Fin 2) :=
  fun c e c' => c.val = 0 ∧ e.val = 0 ∧ c'.val = 2

/-- M3.2 (Articulation Does Not Imply Further Becoming, 0 axioms):
    Both `G_cont` and `G_term` support identical 1-step consequential
    articulation between contexts `0` and `1` at `e = 0`, yet `G_cont` satisfies
    full relational fitness (`FitProj`) while `G_term` collapses into a terminal
    dead end (`¬ FitProj`). -/
theorem m3_articulation_does_not_imply_further_becoming :
    ArticDistinguishes G_cont ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    ArticDistinguishes G_term ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    FitProj G_cont ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
    ¬ FitProj G_term ⟨0, by decide⟩ ⟨0, by decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hiff
    have h0 : Adm G_cont ⟨0, by decide⟩ ⟨0, by decide⟩ := ⟨⟨0, by decide⟩, rfl, rfl, rfl⟩
    rcases hiff.mp h0 with ⟨_, hc, _⟩
    exact absurd hc (by decide)
  · intro hiff
    have h0 : Adm G_term ⟨0, by decide⟩ ⟨0, by decide⟩ := ⟨⟨2, by decide⟩, rfl, rfl, rfl⟩
    rcases hiff.mp h0 with ⟨_, hc, _⟩
    exact absurd hc (by decide)
  · refine ⟨⟨⟨0, by decide⟩, rfl, rfl, rfl⟩, ?_⟩
    rintro c' ⟨_, _, hc'⟩
    exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, hc', rfl, rfl⟩
  · rintro ⟨_, hnext⟩
    rcases hnext ⟨2, by decide⟩ ⟨rfl, rfl, rfl⟩ with ⟨_, _, hc2, _⟩
    exact absurd hc2 (by decide)

/-- M3.3 (Simultaneous Co-Instantiation Without Hierarchy, 0 axioms / `propext`):
    One single relation `G_id` simultaneously instantiates `FitProj`,
    `HasArticulation`, and `OrgCompatible` without chronological succession or
    separate coupled domains (provisional formal predicates only). -/
theorem m3_triad_co_instantiated_without_hierarchy :
    FitProj G_id ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
    HasArticulation G_id ∧
    OrgCompatible G_id opId := by
  refine ⟨?_, ?_, m3_ce8_articulation_not_equivalent_to_organization.2.2.2.2.1⟩
  · refine ⟨⟨⟨0, by decide⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    rintro c' (⟨_, _, hc'⟩ | ⟨_, he, _⟩)
    · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, Or.inl ⟨hc', rfl, rfl⟩⟩
    · exact absurd he (by decide)
  · refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
    intro hiff
    have h0 : Adm G_id ⟨0, by decide⟩ ⟨0, by decide⟩ :=
      ⟨⟨0, by decide⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
    rcases hiff.mp h0 with ⟨_, ⟨h1, _, _⟩ | ⟨_, h2, _⟩⟩
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)

end GRF.WisdomLogosPolarity
