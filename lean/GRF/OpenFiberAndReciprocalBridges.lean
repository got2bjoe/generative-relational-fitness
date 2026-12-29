/-
  GRF/OpenFiberAndReciprocalBridges.lean

  Cycle-2 Stage 2 — Bridging Open Fibers & Reciprocal Bipartite Induction into GRF Core Phases.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - Meyer & Dickinson (2016), *SIGMORPHON 2016*, pp. 131–140 (bipartite multiple-cause open fibers)
    - Khaliq & Carroll (2013), *IJCNLP 2013*, pp. 1012–1016 (reciprocal bipartite induction)
    - Kleinberg (1999), *J. ACM* 46(5), pp. 604–632 (local hubs-and-authorities)
    - GRF Phases B2 (distributed organization), C2 (composite constitution),
      E2 (contextual polarity), F2 (`f2_t10` asymmetric disclosure), and W+ (`IsSIW_Strong`)

  Scope: Connects Stage-1 `RelationalProfunctorsAndOpenFibers` and `ReciprocalInductionAndCadence`
  directly to existing GRF phases:
    1. `open_fiber_single_cause_dual_contextual_role` (E2 bridge): One unmutated latent cause
       enables realization in one fiber context and obstructs in another.
    2. `open_fiber_composite_realization_without_single_carrier` (C2 bridge): Two orthogonal
       causes jointly realize a composite surface configuration neither realizes alone,
       while preserving multiple-cause underdetermination.
    3. `reciprocal_bipartite_stabilizes_without_central_controller` (B2 bridge): Local neighbor
       averaging (`avgRefR`) demotes an idiosyncratic hub below shared structure with zero
       global blacklist or central controller.
    4. `reciprocal_disclosure_asymmetry_in_bipartite_graph` (F2 bridge): Left-to-right incidence
       uniquely determines a partner while right-to-left remains multi-valued.
    5. `reciprocal_fixed_point_insufficient_for_siw_strong` (honest W+ boundary): An exact
       reciprocal fixed point can still induce a stagnant self-loop failing `IsSIW_Strong`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.RelationalProfunctorsAndOpenFibers
import GRF.ReciprocalInductionAndCadence

namespace GRF.OpenFiberAndReciprocalBridges

open GRF.FormalHardening
open GRF.RelationalProfunctorsAndOpenFibers
open GRF.ReciprocalInductionAndCadence

/-- Theorem 1 (E2 Bridge — Dual Contextual Role of a Single Unmutated Latent Cause):
    Activating cause `1` succeeds on an unobstructed fiber context and is blocked on an
    obstructed fiber context, without mutating the operator itself. -/
theorem open_fiber_single_cause_dual_contextual_role :
    let pat : Fin 2 := ⟨1, by decide⟩
    let openCtx : OpenFiberState 2 := { active := coreCause, obstructed := false }
    let blockedCtx : OpenFiberState 2 := { active := coreCause, obstructed := true }
    (activateCause pat openCtx).isSome ∧ (activateCause pat blockedCtx).isNone := by
  exact ⟨rfl, rfl⟩

/-- Theorem 2 (C2 Bridge — Composite Realization Without Single Carrier):
    In `interleavedWeights`, neither `coreCause` nor `frameCause` realizes all 5 surface
    slots alone, yet their composition realizes every slot simultaneously — alongside
    `multiple_cause_underdetermination` on redundant weights. -/
theorem open_fiber_composite_realization_without_single_carrier :
    (¬ ∀ j : Fin 5, realize interleavedWeights coreCause j = true) ∧
    (¬ ∀ j : Fin 5, realize interleavedWeights frameCause j = true) ∧
    (∀ j : Fin 5, realize interleavedWeights (composeMask coreCause frameCause) j = true) ∧
    (∃ m₁ m₂ : CauseMask 2,
      m₁ ≠ m₂ ∧ realize redundantWeights m₁ = realize redundantWeights m₂) := by
  refine ⟨?_, ?_, by decide, multiple_cause_underdetermination⟩
  · intro h
    have h0 := h ⟨0, by decide⟩
    cases h0
  · intro h
    have h1 := h ⟨1, by decide⟩
    cases h1

/-- Theorem 3 (B2 Bridge — Distributed Demotion Without Central Controller):
    Pure local neighbor averaging on `falseFriendCorpus` strictly demotes the higher-degree
    idiosyncratic hub (`rFalse`, `degR = 4`) below the shared-structure node (`rTrue`, `degR = 3`)
    with zero blacklist, lexicon, or central controller. -/
theorem reciprocal_bipartite_stabilizes_without_central_controller :
    let rFalse : Fin 4 := ⟨0, by decide⟩
    let rTrue  : Fin 4 := ⟨1, by decide⟩
    degR falseFriendCorpus rTrue < degR falseFriendCorpus rFalse ∧
    avgRefR falseFriendCorpus (baseScoreP falseFriendCorpus) rFalse <
      avgRefR falseFriendCorpus (baseScoreP falseFriendCorpus) rTrue := by
  have ⟨hDeg, _, hAvg⟩ := false_friend_demoted_without_blacklist
  exact ⟨hDeg, hAvg⟩

/-- Asymmetric `3 × 2` bipartite graph: every left node links to exactly one right node,
    while right node `0` hosts two distinct left nodes (`0` and `1`). -/
def asymDisclosureGraph : BipartiteCorpus 3 2 where
  adj r p :=
    match r.val, p.val with
    | 0, 0 => true
    | 1, 0 => true
    | 2, 1 => true
    | _, _ => false

/-- Theorem 4 (F2 Bridge — Asymmetric Reciprocal Disclosure in a Bipartite Graph):
    Left-to-right lookup uniquely determines a single right partner for every left node,
    whereas right-to-left lookup at node `0` yields two distinct left partners (non-injective). -/
theorem reciprocal_disclosure_asymmetry_in_bipartite_graph :
    (∀ r : Fin 3, degR asymDisclosureGraph r = 1) ∧
    degP asymDisclosureGraph ⟨0, by decide⟩ = 2 ∧
    (asymDisclosureGraph.adj ⟨0, by decide⟩ ⟨0, by decide⟩ = true ∧
     asymDisclosureGraph.adj ⟨1, by decide⟩ ⟨0, by decide⟩ = true ∧
     (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩) := by
  refine ⟨by decide, by decide, rfl, rfl, by decide⟩

/-- Complete `1 × 1` bipartite graph: exact fixed point of reciprocal average refinement. -/
def unitBipartite : BipartiteCorpus 1 1 where
  adj _ _ := true

/-- Stagnant self-loop on `Fin 1`. -/
def unitLoop (_ _ : Fin 1) : Prop := True

/-- Theorem 5 (Honest W+ Boundary — Fixed Point Insufficient for `IsSIW_Strong`):
    `unitBipartite` is an exact fixed point of both `avgRefR` and `avgRefP` (`1 ↦ 1`),
    yet its induced single-state dynamics cannot satisfy `IsSIW_Strong`. -/
theorem reciprocal_fixed_point_insufficient_for_siw_strong :
    (∀ r : Fin 1, avgRefR unitBipartite (baseScoreP unitBipartite) r = baseScoreR unitBipartite r) ∧
    (∀ p : Fin 1, avgRefP unitBipartite (baseScoreR unitBipartite) p = baseScoreP unitBipartite p) ∧
    ¬ IsSIW_Strong unitLoop := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨_, _, _, ⟨x, y, _, _, hne, _⟩⟩
  exact hne (Subsingleton.elim x y)

end GRF.OpenFiberAndReciprocalBridges
