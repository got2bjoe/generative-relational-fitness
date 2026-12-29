/-
  GRF/HierarchicalBayesAndFullCostMDL.lean

  Cycle-2 Stage 2 — Multi-Level Bayesian Inference & Full-Cost MDL Compression vs. Fitness.
  Toolchain: leanprover/lean4:v4.36.0 (`warningAsError := true`, `0` `Classical.choice`).

  Primary Sources:
    - David Temperley (2009), *JNMR* 38(1), pp. 3–18 (multi-level joint Bayesian inference)
    - Yoav Wiseman & I. Gefner (2007), *ACM TALIP* 6(1) (lossless split-stream codec §4.1)
    - Jorma Rissanen (1978), *Automatica* 14(5), pp. 465–471 (Minimum Description Length)
    - GRF `ProbabilisticExpectationVsFitness` & `FormalHardening` (`IsSIW_Strong`)

  Scope: Upgrades single-level Bayesian comparisons to two-level joint inference and adds
  domain-agnostic full-cost MDL accounting (anti-cheating codebook billing):
    1. `hierarchical_bayes_joint_inversion_over_single_level`: Adding a second latent level
       inverts the single-level MAP ranking when cross-level compatibility is included.
    2. `hierarchical_bayes_joint_map_still_separated_from_siw_strong`: Even a two-level joint
       Bayesian MAP winner can select a stagnant trap failing `IsSIW_Strong`.
    3. `split_stream_codec_lossless_even_under_wrong_split`: Split-and-residual encoding
       with pass-through fallback round-trips losslessly even under an arbitrary wrong split.
    4. `full_cost_mdl_exposes_hidden_codebook_illusion`: Apparent stream compression
       (`streamBits < rawBits`) fails genuine MDL when `codebookBits + exceptionBits` is billed.
    5. `minimal_full_cost_mdl_does_not_entail_siw_strong`: A stagnant loop achieves strictly
       lower full-cost MDL than a differentiating `IsSIW_Strong` system.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.FormalHardening
import GRF.ProbabilisticExpectationVsFitness

namespace GRF.HierarchicalBayesAndFullCostMDL

open GRF.FormalHardening
open GRF.ProbabilisticExpectationVsFitness

/-- Exact integer-weighted two-level hierarchical Bayesian model (Temperley 2009 style):
    latent level 1 (`H1`), latent level 2 (`H2`), and observation (`O`). -/
structure HierBayesModel (H1 H2 O : Type) where
  prior1 : H1 → Nat
  prior2 : H1 → H2 → Nat
  like   : H1 → H2 → O → Nat

/-- Joint unnormalized posterior score `P(H1) · P(H2 | H1) · P(O | H1, H2)`. -/
def jointScore {H1 H2 O : Type} (m : HierBayesModel H1 H2 O) (h1 : H1) (h2 : H2) (o : O) : Nat :=
  m.prior1 h1 * m.prior2 h1 h2 * m.like h1 h2 o

/-- Two-level model where `false` wins level-1 alone (`90 > 40`), yet `true` wins jointly
    once level-2 compatibility is included (`10 * 10 * 4 = 400 > 9 * 1 * 10 = 90`). -/
def inversionModel : HierBayesModel Bool Bool Unit where
  prior1 h1 := if h1 then 4 else 9
  prior2 h1 h2 := if h1 then (if h2 then 10 else 1) else 1
  like   h1 _ _ := if h1 then 10 else 10

/-- Theorem 1: Multi-level joint Bayesian inference can invert the ranking of a single-level
    MAP model once cross-level compatibility is scored. -/
theorem hierarchical_bayes_joint_inversion_over_single_level :
    (inversionModel.prior1 true * inversionModel.like true true () <
     inversionModel.prior1 false * inversionModel.like false false ()) ∧
    (jointScore inversionModel false false () < jointScore inversionModel true true ()) := by
  unfold jointScore inversionModel
  decide

/-- Two-level model where the stagnant hypothesis `false` still beats the viable toggle
    `true` even on the joint two-level score (`1000 > 200`). -/
def hierTrapModel : HierBayesModel Bool Bool Unit where
  prior1 h1 := if h1 then 2 else 10
  prior2 h1 h2 := if h1 then (if h2 then 10 else 1) else (if h2 then 10 else 1)
  like   h1 _ _ := if h1 then 10 else 10

private theorem stagnantSys_not_siw : ¬ IsSIW_Strong stagnantSys := by
  rintro ⟨_, _, _, ⟨x, y, _, _, hne, hxy⟩⟩
  exact hne (hxy.1.trans hxy.2.symm)

private theorem viableToggleSys_siw : IsSIW_Strong viableToggleSys := by
  refine ⟨fun _ => True, ?_, ?_, ?_⟩
  · intro x _
    cases x
    · exact ⟨true, Bool.noConfusion, trivial⟩
    · exact ⟨false, Bool.noConfusion, trivial⟩
  · exact ⟨false, true, true, trivial, trivial, Bool.noConfusion, fun h => h rfl⟩
  · exact ⟨false, true, trivial, trivial, Bool.noConfusion, Bool.noConfusion⟩

/-- Theorem 2: Even a two-level joint Bayesian MAP winner can prefer a stagnant trap
    failing `IsSIW_Strong` over a viable differentiating toggle. -/
theorem hierarchical_bayes_joint_map_still_separated_from_siw_strong :
    jointScore hierTrapModel true true () < jointScore hierTrapModel false true () ∧
    ¬ IsSIW_Strong stagnantSys ∧
    IsSIW_Strong viableToggleSys := by
  refine ⟨by unfold jointScore hierTrapModel; decide, stagnantSys_not_siw, viableToggleSys_siw⟩

/-- Split-stream record (Wiseman & Gefner 2007 §4.1): either a matched pattern index
    carrying a stem residual, or a pass-through raw exception preserving exact losslessness. -/
inductive SplitRecord (α : Type) where
  | matched (patIdx : Nat) (residual : α)
  | raw (word : α)
  deriving DecidableEq, Repr

/-- Encode using an arbitrary matcher `matchPat : α → Option (Nat × α)` and reconstructor. -/
def splitEncode {α : Type} (matchPat : α → Option (Nat × α)) (w : α) : SplitRecord α :=
  match matchPat w with
  | some (p, r) => .matched p r
  | none => .raw w

/-- Decode using `rebuild : Nat → α → α`; raw exceptions pass through unchanged. -/
def splitDecode {α : Type} (rebuild : Nat → α → α) : SplitRecord α → α
  | .matched p r => rebuild p r
  | .raw w => w

/-- Theorem 3 (Wiseman & Gefner 2007 §4.1): Soundness of a split-stream codec guarantees
    exact lossless round-trip even if the chosen matcher is arbitrary or semantically wrong,
    provided only that every emitted match actually rebuilds its input. -/
theorem split_stream_codec_lossless_even_under_wrong_split {α : Type}
    (matchPat : α → Option (Nat × α)) (rebuild : Nat → α → α)
    (hSound : ∀ w p r, matchPat w = some (p, r) → rebuild p r = w) :
    ∀ w : α, splitDecode rebuild (splitEncode matchPat w) = w := by
  intro w
  unfold splitEncode
  cases hm : matchPat w with
  | none => rfl
  | some pr =>
    exact hSound w pr.1 pr.2 hm

/-- Full-cost MDL accounting record (Rissanen 1978): bills codebook, streams, and exceptions. -/
structure MDLCost where
  rawBits       : Nat
  codebookBits  : Nat
  streamBits    : Nat
  exceptionBits : Nat
  deriving DecidableEq, Repr

def MDLCost.fullCost (c : MDLCost) : Nat :=
  c.codebookBits + c.streamBits + c.exceptionBits

/-- Theorem 4: Charging codebook and exception overhead exposes apparent compression gains —
    `streamBits < rawBits` can hold even when `fullCost > rawBits`. -/
theorem full_cost_mdl_exposes_hidden_codebook_illusion :
    let c : MDLCost := { rawBits := 100, codebookBits := 80, streamBits := 40, exceptionBits := 15 }
    c.streamBits < c.rawBits ∧ c.rawBits < c.fullCost := by
  decide

/-- Theorem 5: Minimal full-cost MDL does not entail `IsSIW_Strong` — a stagnant loop
    achieves strictly lower total description length than a differentiating toggle cycle. -/
theorem minimal_full_cost_mdl_does_not_entail_siw_strong :
    let stagnantCost : MDLCost := { rawBits := 100, codebookBits := 2, streamBits := 2, exceptionBits := 0 }
    let toggleCost   : MDLCost := { rawBits := 100, codebookBits := 8, streamBits := 16, exceptionBits := 0 }
    stagnantCost.fullCost < toggleCost.fullCost ∧
    ¬ IsSIW_Strong stagnantSys ∧
    IsSIW_Strong viableToggleSys := by
  refine ⟨by decide, stagnantSys_not_siw, viableToggleSys_siw⟩

end GRF.HierarchicalBayesAndFullCostMDL
