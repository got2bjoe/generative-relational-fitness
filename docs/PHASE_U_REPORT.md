# Phase U Report — Asymmetric Compositional Catalysis, Transformative Renewal, and Endogenous Boundaries

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Canonical Research Report (Markdown — Integrated with Core Lean 4 `v4.36.0` + Pure-Stdlib Scaling & Applied Benchmark Suite).  
**Governing Charter & Formal Proofs:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](FOUNDATIONAL_RESEARCH_CHARTER.md), [`proofs/phase_u_asymmetric_catalysis.md`](../proofs/phase_u_asymmetric_catalysis.md).  
**Lean 4 Modules & Audit Outputs:** [`lean/GRF/DissipativeCatalysis.lean`](../lean/GRF/DissipativeCatalysis.lean), [`lean/GRF/TransformativeRenewal.lean`](../lean/GRF/TransformativeRenewal.lean), [`lean/GRF/EndogenousBoundaries.lean`](../lean/GRF/EndogenousBoundaries.lean), [`experiments/phase_u_asymmetric_catalysis.py`](../experiments/phase_u_asymmetric_catalysis.py), [`experiments/phase_u_results.json`](../experiments/phase_u_results.json), [`lean/axiom_audit.json`](../lean/axiom_audit.json), [`lean/dependency_registry.json`](../lean/dependency_registry.json).

---

## Executive Plain-English Answer to Phase U

Phase U directly confronted four limitations uncovered during our independent review of Phases A–S:
1. Reversible `GRF-Core` (`n = 3..6`) saturated toward `95.5% → 100%` differentiated viability (approaching Newman triviality);
2. Prior models equated "further becoming" with static state-set persistence (`ViableKernel`), ignoring real-world **turnover and productive dissonance**;
3. Separating mutualism from parasitism still relied on an external observer choosing horizon `S_2`; and
4. Most positive results lived on small `2–6` node toys without bridging to active empirical sciences.

Here is what **`10` new Core Lean 4 theorems (`0` `Classical.choice`, `CE31–CE34`)** and our pure-stdlib computational experiments establish:

1. **Escaping Newman Triviality Through Support-Gated Decay (`U1`, `CE31`):**
   - In plain English: When roles naturally decay unless actively sustained by partner roles—and incompatible roles inhibit each other (`AsymEnabling`)—any purely hierarchical/acyclic dependency chain collapses to zero (`u1_acyclic_dissipative_collapses_to_empty`, `0` axioms; `0 / 1,000` survivors across random DAGs up to `n = 10`).
   - Unlike reversible `GRF-Core` (`95.5%` active at `n = 6`), **bimolecular 2-catalyst networks under equal coupling ($p_{\mathrm{cat}} = p_{\mathrm{inh}} = p$) are strictly sparse and exhibit a non-monotonic Goldilocks ridge**: starving near `0%` when too disconnected, peaking cleanly at intermediate density (**`13.0%`** at $p=0.50$ for $n=8$; **`30.0%`** at $p=0.60$ for $n=10$), and crashing back down (**`3.0%`** / **`7.3%`** at $p=0.90$) under mutual cross-inhibition poisoning! Under single-catalyst quorum ($q=1$), isolated 2-node loops bypass inhibition, while 3+ role organizations still peak at intermediate density (`0.9267` vs `0.4633` for `n=8`).

2. **Transformative Renewal & Productive Dissonance (`U2`, `CE32`):**
   - Static persistence (`ViableKernel` over finite/revisited states) misses **transformative renewal** (**`CE32`**): in `turnoverSys`, **every single local configuration dissolves permanently** (zero cycles, zero bounded invariant subsets), yet higher-order operational roles (`FullBisim`) and consequential differentiation persist indefinitely.
   - `u2_dissonant_dissolution_unlocks_wider_fitness` (`0` axioms) captures **productive dissonance**: breaking out of a stagnant smooth loop (`0`) dissolves `0` permanently while unlocking an indefinitely active, differentiated regime `{1, 2}`—strictly distinct from destructive collapse (`3`) and cleanly separated across `4` persistence regimes (`staticFrozen`, `rigidHomeostasis`, `parasiticTurnover`, `turnoverSys`).

3. **How Much Parasitism Is Catchable Without an External Judge (`U3`, `CE33–CE34`):**
   - The least backward enabling closure `InDepClosure Enables A` catches any self-undermining parasite structurally (`u3_endogenous_closure_detects_self_undermining_parasite`, `0` axioms) AND exposes one-way extraction that looks identical to local 1-step survival (**`CE33`**).
   - **Irreducible Evaluative Boundary (`CE34`):** If an actor harms an **insulated bystander** (`2`) completely outside the actor's enabling loop `{0 ↔ 1}`, NO purely structural dependency closure can detect that harm (`u3_ce34_insulated_external_harm_proves_irreducible_evaluative_horizon`), fixing cleanly where structural science stops and situated ethical/evaluative discernment begins.

4. **Exact Unification Across Chemistry (COT/RAF) and Multi-Agent Systems (`U4`):**
   - `u4_unified_cot_and_multiagent_isomorphism` (`0` axioms) proves that Chemical Organization Theory (`ReactionPool`) and Shared-Resource Multi-Agent Coupling (`MultiAgentInterface`) are **mathematically isomorphic projections of `AsymEnabling`**, explaining `CE31` (`0 + 0 → 1` co-catalysis vs. `1 + 1 → 0` cross-inhibition deadlock) across `24` chemical pool tests and `16` multi-agent couplings using one identical solver.

---

## 1. U1 Scaling Table — Reversible `GRF-Core` vs. Dissipative Goldilocks Ridge (`experiments/phase_u_results.json`)

| Density / Coupling | Reversible `GRF-Core` (`n≤6`) | $q=1$ `size ≥ 3` ($n=8, p_{\text{inh}}=0.85p$) | Bimolecular $q=2$ ($n=8, p_{\text{cat}}=p_{\text{inh}}=p$) | Bimolecular $q=2$ ($n=10, p_{\text{cat}}=p_{\text{inh}}=p$) |
|---|---|---|---|---|
| `p = 0.10` *(low)* | `0/2 (0.000)` ($n=3$) | `0.0400` ($p=0.05$) | **`0.0000`** | **`0.0000`** |
| `p = 0.20` | `4/6 (0.667)` ($n=4$) | `0.4733` ($p=0.15$) | `0.0033` | `0.0167` |
| `p = 0.30` | `19/21 (0.905)` ($n=5$) | `0.7667` ($p=0.25$) | `0.0300` | `0.0600` |
| `p = 0.40` | `107/112 (0.955)` ($n=6$) | `0.8600` ($p=0.35$) | `0.0633` | `0.1833` |
| **`p = 0.50` / `0.60` *(ridge)*** | *(saturates → 1.0)* | **`0.9267`** (`p=0.45`) | **`0.1300`** *(peak at `p=0.50`)* | **`0.3000`** *(peak at `p=0.60`)* |
| `p = 0.75` | *(saturates → 1.0)* | `0.7400` | `0.1233` | `0.2400` |
| `p = 0.90` *(poisoned)* | *(saturates → 1.0)* | `0.4633` | **`0.0300`** *(poison crash)* | **`0.0733`** *(poison crash)* |

*(Acyclic check: `0/250` active organizations at every $n \in \{4, 6, 8, 10\}$ — `0 / 1,000` total, verifying Theorem `U1.1` across all cyclic-free networks.)*

---

## 2. U2–U4 Summary — Renewal, Endogenous Boundaries & Applied Benchmarks

| Benchmark / Theorem | Domain | Exact Verified Outcome (`experiments/phase_u_results.json`) | Lean Axiom Footprint |
|---|---|---|---|
| **`U2` / `CE32`** (`turnoverSys`) | Temporal turnover + role persistence | `20/20` generations distinct (`0` loops), `FullBisim` preserved, `0` static bounded `ViableKernel` | `['propext']` (`0` choice) |
| **`U2.1`** (`dissonanceSys`) | Stagnation vs. dissonant break vs. collapse | Smooth `{0}` breaks to differentiated `{1, 2}` without return, distinct from dead sink `3` | **`0` axioms (`[]`)** |
| **`U3`** (`endogenous_closure`) | `6` ecological/enabling archetypes | Catches mutualism (`A↔B`), `chain_parasite` (`S2→S1→A`), & one-way `direct_extractor` (`CE33`) structurally; isolates `insulated_bystander_victim` (`CE34`) | **`0` axioms (`[]`)** |
| **`U4` Domain 4A** (COT/RAF) | `24` paired chemical reaction pools | `6` synergistic co-catalysis, `6` mutualism, `6` poisoning (`CE31`), `6` asymmetric exclusion (`24/24`) | **`0` axioms (`[]`)** |
| **`U4` Domain 4B** (Multi-Agent) | `16` paired shared-resource agent interfaces | Exact isomorphic match to Domain 4A (`4/4/4/4 = 16/16`) via `u4_unified_cot_and_multiagent_isomorphism` | **`0` axioms (`[]`)** |

---

## 3. Literature Comparison & Honest Reductionist Critique

1. **Relationship to COT (Dittrich & Speroni di Fenizio 2007), RAF Theory (Hordijk–Steel), and Petri-Net Liveness:**
   - As anticipated in our reductionist audit, `IsActiveOrg (toAsymFromCOT pool)` matches the exact self-maintenance + conflict-freeness core of **Chemical Organization Theory** (with bimolecular quorum `q = 2` mirroring bilinear reactions) and **RAF autocatalytic closure**.
   - **What Phase U establishes honestly beyond standard COT/RAF:** (a) it unifies chemical organizations and multi-agent interface coupling under one single `0`-axiom equivalence theorem (`u4_unified_cot_and_multiagent_isomorphism`) directly connected to GRF `ViableKernel` (`u1_closed_org_iff_dissipative_viable_singleton`), and (b) it proves formally (`CE32–CE34`) where static set closure succeeds (escaping Newman triviality and catching asymmetric extraction) and where it hits hard limits (turnover renewal requiring role `FullBisim`, and insulated external victims requiring evaluative discernment).

---

## 4. Aggregate Formal Verification Totals (`Phases A–U`)

- **Core Lean 4 (`36` clean `.lean` files, `-DwarningAsError=true`, `0` `sorry`):** **`154` `#print axioms`-audited theorems** (`97` pure constructive `0`-axiom, `54` intuitionistic choice-free, `3` `Classical.choice`; **`0` `Classical.choice` across Phases L, M, N, O, P, Q, R, S, and U**).
- **Dependency Registry ([`lean/dependency_registry.json`](../lean/dependency_registry.json)):** **`578`** kernel declarations (**`246`** theorems), **`34`** formal counterexample refutations (**`CE1–CE34`**), and **`3`** cleanly isolated non-kernel Stage-2 / open entries (`E2.1–E2.2`, `C1`, `H3_open`).
