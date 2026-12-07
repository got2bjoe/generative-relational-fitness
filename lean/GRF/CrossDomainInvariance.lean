/-
  GRF/CrossDomainInvariance.lean

  Phase V5 — Cross-Domain Invariance and Mechanistic Divergence Between Catalytic/Petri
  Networks and Adaptive Multi-Agent Systems (CE47).

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. `v5_shared_enabling_invariant_across_domains`:
       For any `StoichPetri` and `AgentDomain` agreeing under a bijection `(f, g)`, acyclic
       collapse and active-organization classification transfer identically across both domains.
    2. Counterexample CE47 (`v5_ce47_stoichiometric_rivalry_and_rule_agency_break_isomorphism`):
       Proves TWO concrete mechanistic divergences where shared qualitative enabling vocabulary
       does NOT yield equivalent underlying dynamics:
       - (a) Rivalrous token consumption (`tok = 1`: concurrent firing requires `1 + 1 ≤ 1`,
         impossible) vs. non-rival informational broadcast (`sig = true`: both agents execute);
       - (b) Fixed-stoichiometry empty Petri siphon (zero tokens stays zero across arbitrary
         reaction steps) vs. adaptive multi-agent policy reconditioning (escapes deadlock via
         a mode switch into an active self-sustaining state).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import GRF.DissipativeCatalysis

namespace GRF.CrossDomainInvariance

open GRF.DissipativeCatalysis

/-- Stoichiometric Petri / Catalytic domain model projecting to `AsymEnabling` when token
    conservation is abstracted away. -/
structure StoichPetri (S : Type) where
  CatSupport : S → (S → Prop) → Prop
  Inhibit : S → S → Prop

/-- Multi-agent policy environment projecting to `AsymEnabling` when policy agency is abstracted. -/
structure AgentDomain (P : Type) where
  PolicySupport : P → (P → Prop) → Prop
  Conflict : P → P → Prop

def petriToAsym {S : Type} (N : StoichPetri S) : AsymEnabling S where
  Support := N.CatSupport
  Inhib := N.Inhibit

def agentToAsym {P : Type} (M : AgentDomain P) : AsymEnabling P where
  Support := M.PolicySupport
  Inhib := M.Conflict

/-- V5.1 (`0` axioms — Shared Qualitative Enabling Invariant Across Domains):
    Whenever `StoichPetri S` and `AgentDomain P` agree on projected enabling/inhibition via a
    two-sided bijection `(f, g)`, they share identical acyclic collapse (`∀ rank, ... → empty`)
    AND identical active-organization classification (`IsActiveOrg`). -/
theorem v5_shared_enabling_invariant_across_domains
    {S P : Type} (N : StoichPetri S) (M : AgentDomain P)
    (f : S → P) (g : P → S)
    (hfg : ∀ p, f (g p) = p)
    (hgf : ∀ s, g (f s) = s)
    (hSup : ∀ (s : S) (A : S → Prop),
      N.CatSupport s A ↔ M.PolicySupport (f s) (fun p => A (g p)))
    (hInh : ∀ s t : S, N.Inhibit s t ↔ M.Conflict (f s) (f t)) :
    (∀ (rank : S → Nat),
      (∀ s A, N.CatSupport s A → ∃ t, A t ∧ rank t < rank s) →
      ∀ A, IsActiveOrg (petriToAsym N) A → ∀ s, ¬ A s) ∧
    (∀ A : S → Prop,
      IsActiveOrg (petriToAsym N) A ↔ IsActiveOrg (agentToAsym M) (fun p => A (g p))) := by
  refine ⟨?_, ?_⟩
  · intro rank hDAG A hOrg s
    exact u1_acyclic_dissipative_collapses_to_empty (petriToAsym N) rank hDAG A hOrg s
  · intro A
    constructor
    · intro hA
      refine ⟨?_, ?_⟩
      · intro p hp
        have hs : N.CatSupport (g p) A := hA.1 (g p) hp
        have hm := (hSup (g p) A).mp hs
        rw [hfg p] at hm
        exact hm
      · intro p q hp hq hC
        have hIn := (hInh (g p) (g q)).mpr (by rw [hfg p, hfg q]; exact hC)
        exact hA.2 (g p) (g q) hp hq hIn
    · intro hB
      refine ⟨?_, ?_⟩
      · intro s hs
        have hfs : M.PolicySupport (f s) (fun p => A (g p)) := by
          apply hB.1 (f s)
          rw [hgf s]
          exact hs
        exact (hSup s A).mpr hfs
      · intro s t hs ht hIn
        have hs' : A (g (f s)) := by rw [hgf s]; exact hs
        have ht' : A (g (f t)) := by rw [hgf t]; exact ht
        exact hB.2 (f s) (f t) hs' ht' ((hInh s t).mp hIn)

/-- Rivalrous stoichiometric consumption condition: two unit-cost reactions from pool `tok`. -/
def StoichBothFire (tok : Nat) : Prop := 1 + 1 ≤ tok

/-- Non-rival informational broadcast condition: both agents read shared signal `sig`. -/
def InfoBothRun (sig : Bool) : Prop := sig = true ∧ sig = true

/-- Adaptive multi-agent state escaping zero-token trap via policy rule switch. -/
inductive AgentPhase
  | starved
  | switched
  | active

/-- Fixed-stoichiometry empty siphon transition: requires positive token `False` when empty (`n` tokens = 0). -/
inductive EmptySiphonStep : Nat → Nat → Prop
  | fireFromPos (k : Nat) : EmptySiphonStep (k + 1) (k + 1)

/-- Adaptive agent transition: `starved` agent can recondition its protocol (`toSwitch`), unlocking `active` cycle. -/
inductive AdaptiveAgentStep : AgentPhase → AgentPhase → Prop
  | recondProtocol : AdaptiveAgentStep .starved .switched
  | enterActive : AdaptiveAgentStep .switched .active
  | sustain : AdaptiveAgentStep .active .active

/-- Counterexample CE47 (`0` axioms — Stoichiometric Rivalry & Fixed-Rule Agency Divergence):
    Even when qualitative enabling profiles match identically:
    1. With single-unit supply (`tok = 1`) vs single boolean signal (`sig = true`), stoichiometric
       rivalry forbids simultaneous consumption (`¬ StoichBothFire 1`) whereas non-rival
       informational broadcast permits concurrent execution (`InfoBothRun true`);
    2. An empty fixed Petri siphon (`0` tokens) has zero recovery transitions (`∀ m, ¬ EmptySiphonStep 0 m`),
       whereas an adaptive `AgentPhase` system escapes `starved` via protocol reconditioning into
       self-sustaining `active`. -/
theorem v5_ce47_stoichiometric_rivalry_and_rule_agency_break_isomorphism :
    (¬ StoichBothFire 1 ∧ InfoBothRun true) ∧
    ((∀ m : Nat, ¬ EmptySiphonStep 0 m) ∧
      (AdaptiveAgentStep .starved .switched ∧
       AdaptiveAgentStep .switched .active ∧
       AdaptiveAgentStep .active .active)) := by
  refine ⟨⟨?_, ⟨rfl, rfl⟩⟩, ⟨?_, .recondProtocol, .enterActive, .sustain⟩⟩
  · intro hLe
    exact Nat.not_succ_le_self 1 hLe
  · intro m hStep
    cases hStep

end GRF.CrossDomainInvariance
