# Formal Proofs: Phase U — Asymmetric Compositional Catalysis, Transformative Renewal, and Endogenous Boundaries

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Governing Charter:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](../docs/FOUNDATIONAL_RESEARCH_CHARTER.md) (strictly secular scientific, mathematical, and philosophical terminology; all earlier manuscripts and dual-scope licenses remain untouched).  
**Machine-Checked Kernel Modules (`0` `Classical.choice` across all `10` theorems):** [`lean/GRF/DissipativeCatalysis.lean`](../lean/GRF/DissipativeCatalysis.lean), [`lean/GRF/TransformativeRenewal.lean`](../lean/GRF/TransformativeRenewal.lean), [`lean/GRF/EndogenousBoundaries.lean`](../lean/GRF/EndogenousBoundaries.lean).  
**Pure-Stdlib Scaling & Applied Suite:** [`experiments/phase_u_asymmetric_catalysis.py`](../experiments/phase_u_asymmetric_catalysis.py) → [`experiments/phase_u_results.json`](../experiments/phase_u_results.json).

---

## U1 & U4 — Support-Gated Dissipative Catalysis & COT/MAS Unification (`CE31`)

### Theorem U1.1 (`u1_acyclic_dissipative_collapses_to_empty`, `0` axioms)
For any `AsymEnabling R` (`Support : R → (R → Prop) → Prop`, `Inhib : R → R → Prop`) and well-founded rank `rank : R → Nat` satisfying strict upstream dependency (`∀ r A, E.Support r A → ∃ s, A s ∧ rank s < rank r`):
$$\forall A : R \to \mathrm{Prop},\quad \mathrm{IsActiveOrg}\,E\,A \implies \forall r,\, \neg A r.$$
Proof runs constructively by induction on `n ≥ rank r` using `Nat.not_lt_zero` and `Nat.le_of_lt_succ` (`0` axioms). Without cyclic self-maintaining closure, every dissipative configuration collapses to empty.

### Theorem U1.2 (`u1_closed_org_iff_dissipative_viable_singleton`, `0` axioms)
An active pool `A` is self-maintaining and inhibition-free under `E` if and only if `{A}` is a singleton viability kernel of `dissipativeGRF E`:
$$\mathrm{IsActiveOrg}\,E\,A \iff \mathrm{ViableKernel}\,(\mathrm{dissipativeGRF}\,E)\,(\lambda X.\, X = A).$$

### Counterexample CE31 (`u1_ce31_compositional_catalysis_vs_poisoning_duality`, `0` axioms)
Under `AsymEnabling` on `Fin 4` (split `{0, 1}` vs. `{2, 3}`):
1. In `synergySys`, neither `{0, 1}` nor `{2, 3}` admits any nonempty active organization (`∀ r, ¬ A r`), yet their coupled union `{0, 2}` is an active organization (`0 ↔ 2`).
2. In `poisonSys`, `{0}` and `{2}` are each active organizations individually, yet under mutual cross-inhibition (`0 ⊣ 2 ∧ 2 ⊣ 0`) their union `{0, 2}` collapses (`¬ IsActiveOrg poisonSys {0, 2}`).

### Theorem U4.1 (`u4_unified_cot_and_multiagent_isomorphism`, `0` axioms)
Chemical Organization / catalytic reaction pools (`ReactionPool S`) and shared-resource multi-agent interfaces (`MultiAgentInterface P`) embed identically into `AsymEnabling` (`toAsymFromCOT`, `toAsymFromMAS`), preserving active status (`Iff.rfl`), and any relabeling bijection `(f, g)` transporting catalysis/regeneration and toxicity/contention induces a two-way equivalence of active organizations (`IsActiveOrg`).

---

## U2 — Turnover-Based Transformative Renewal & Dissonance (`CE32`)

### Counterexample CE32 (`u2_ce32_static_viability_misses_turnover_renewal`, `['propext']`)
Let `turnoverSys : GRFSpace (Nat × Bool) Bool` satisfy `Fit w p w' := w'.1 = w.1 + 1 ∧ w'.2 = xor w.2 p`:
1. **Zero state revisitation:** Via `no_cycle_under_strict_turnover` (`reachN_strict_inc_token`), `∀ n w, ¬ ReachN turnoverSys (n + 1) w w`.
2. **Zero bounded static invariant kernels:** `∀ B : Nat, ¬ ViableKernel turnoverSys (fun w => w.1 ≤ B)`.
3. **Preserved higher-order relational roles & global viability:** `sameRoleBit u v := u.2 = v.2` is an exact `FullBisim turnoverSys sameRoleBit`, `ViableKernel turnoverSys (fun _ => True)` holds everywhere, and `∀ w, Differentiates turnoverSys w false true`.

### Theorem U2.1 (`u2_dissonant_dissolution_unlocks_wider_fitness`, `0` axioms)
In `dissonanceSys : GRFSpace (Fin 4) (Fin 3)`, smooth singleton `{0}` forms a stationary `ViableKernel` with zero internal differentiation (`p = q`), leaving `{0}` via dissonant step `0 --1--> 1` permanently dissolves `0` (`∀ w p w', w ∈ {1, 2} → Fit w p w' → w'.val ≠ 0`) while sustaining an indefinitely differentiating `ViableKernel` on `{1, 2}`, strictly separated from destructive dissolution into sink `3` (`¬ HasFuture`).

### Theorem U2.2 (`u2_four_way_renewal_separation`, `['propext']`)
Constructively separates four persistence/renewal regimes across `(HasTurnover, Differentiates, SustainsPartner)`:
`staticFrozen` `(F, F, T)`, `rigidHomeostasis` `(T, F, T)`, `parasiticTurnover` `(T, T, F)`, and `turnoverSys` `(T, T, T)`.

---

## U3 — Endogenous Mutual-Support Closure vs. Evaluative Horizon (`CE33–CE34`)

### Theorem U3.1 (`u3_endogenous_closure_detects_self_undermining_parasite`, `0` axioms)
Let `InDepClosure Enables A` denote the inductive least backward enabling closure of `A`. Every backward-closed support `K` containing `A` (`ClosedUnder Enables K`) contains `InDepClosure Enables A`; hence destroying any `h ∈ InDepClosure Enables A` destroys ALL closed supports sustaining `A` without stipulating an external horizon `S2`.

### Counterexample CE33 (`u3_ce33_local_viability_blind_to_asymmetric_extraction`, `0` axioms)
Over `Bool` (`false = A, true = B`), local 1-step survival (`LocalSafeA`) matches identically on both symmetric mutualism (`mutualEnables`, `A ↔ B`) and one-way extraction (`extractEnables`, `B → A` only), whereas `InDepClosure` distinguishes them cleanly (`mutualEnables` places each inside the other's closure, while `¬ InDepClosure extractEnables {B} A`).

### Counterexample CE34 (`u3_ce34_insulated_external_harm_proves_irreducible_evaluative_horizon`, `['propext']`)
On `Fin 3` (`0 = actor, 1 = host, 2 = insulated bystander`), `InDepClosure insulatedEnables {0}` catches coupled host `1` yet provably omits insulated victim `2` (`¬ InDepClosure insulatedEnables {0} 2`), fixing the exact boundary between structural dependency closure and situated evaluative discernment.
