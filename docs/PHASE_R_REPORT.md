# Phase R Report — Compositional Viability and Emergent Physical Constraints in GRF World

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Canonical Research Report (Markdown — Integrated with Core Lean 4 `v4.36.0` + Pure-Stdlib Unified GRF World Verification).  
**Governing Charter & Formal Proofs:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](FOUNDATIONAL_RESEARCH_CHARTER.md), [`docs/PHASE_Q_REPORT.md`](PHASE_Q_REPORT.md), [`proofs/phase_r_compositional_viability.md`](../proofs/phase_r_compositional_viability.md).  
**Unified Verifier & Audit Outputs:** [`experiments/phase_r_unified_grf_world.py`](../experiments/phase_r_unified_grf_world.py), [`experiments/phase_r_results.json`](../experiments/phase_r_results.json), [`lean/axiom_audit.json`](../lean/axiom_audit.json), [`lean/dependency_registry.json`](../lean/dependency_registry.json).

---

## Executive Plain-English Answer to Phase R

Phase Q built **GRF World**—a minimal mathematical universe starting solely from relational fit `Fit(w, p, w')`. Phase R asked the sharper test question: **when you require relational participation to preserve the conditions of further becoming under composition, disturbances, and real graph probes, what mathematically distinctive constraints emerge?**

Here is what the machine-checked proofs (`11` new Lean 4 theorems, `0` `Classical.choice`) and exact computational experiments establish cleanly:

1. **Compositional Viability Splits Sharply Across Coupling & Robustness (`R1`, `CE24–CE25`):**
   - Two systems that stay alive forever *on their own* compose automatically **only when independent** (`r1_product_viability_iff`, `0` axioms). The instant they share a coupled interface constraint, they can **deadlock completely** (**`CE24`**, `r1_ce24_individually_viable_fails_coupled_composition`, `0` axioms) unless a joint compatible participation exists inside their coupled region (`r1_coupled_viability_iff_shared_witness`, `0` axioms).
   - Just "having one path that survives" (`WeakViable`, opportunistic persistence) is strictly weaker than **adapting safely to any external intervention** (`DiscrimViable`, the Aubin–Cardaliaguet discriminating kernel), which is strictly weaker than **unconditional safe invariance** (`RobustInv`, **`CE25`**, `0` axioms).
   - Requiring **differentiated viability** (`DiffViableKernel` — staying viable *while* maintaining `≥ 2` distinct operational roles and genuine consequential differences) forces nontrivial system structure (`|W| ≥ 2`, `|P| ≥ 2`) and strictly excludes trivial self-loops (`r1_diff_viability_strictly_stronger_and_min_cardinality`, `0` axioms).

2. **Unified Realization: Why 1-Step Equivalence Fails, Yet the 23-State Differentiated Core Holds (`R2`, `CE27`):**
   - Testing `GRF-Core` across `7` initial seeds and rule variations reveals a striking invariant: starting from **`P4_n5`, `C4_n5`, or `Star4_n5` yields the exact same `(38, 11, 27, 23)` sizes**, converging to the **exact same `23`-state permanently differentiated viability kernel** as `P3_n5` (`(41, 12, 29, 23)`).
   - Turning **off mediator spawning (`P3_n5_no_spawn`) collapses the differentiated kernel to `0`** (`(3, 1, 2, 0)`): **open carrier growth is strictly necessary here for lasting differentiated fitness**. Turning off cut-edge drains drops sinks to `0` while keeping the `23`-state core completely unchanged (`(29, 0, 29, 23)`).
   - **Coarse Quotient Limit (`CE27`):** Grouping configurations only by *what works right now* (`ObsEquiv` in `RoleQuot`) accidentally lumps a looping survivor (`0 → 0`) together with a one-step trap (`1 → 2` sink); full **relational bisimulation** (`r2_bisimulation_preserves_viability_kernel`, `0` axioms) is required to preserve viability across representations.

3. **Derived Graph Measurements Reproduce Both Classical Commuting Bounds & Emergent Signaling (`R2–R3`):**
   - Deriving party measurements directly from `GRF-Core` bridge-closure + triangle parity (`local_probe`, zero hand-written response tables):
     - **Disjoint commuting regions (`E_{AB} = ∅`):** Commute in every order (`A→B` = `B→A`) and strictly obey `|CHSH| ≤ 2` across arbitrary ensemble mixtures (`r3_commuting_local_grf_forces_classical_chsh_le_two`, choice-free; `CHSH = -1` on uniform test ensemble).
     - **Shared-bridge path (`P_6`, `E_{AB} = {(2,3)}`):** Naturally creates **order non-commutativity** (`(1, 1)` vs `(0, 1)`) and **genuine causal signaling** (`a_{BA}|y=0 = 1 != 0 = a_{BA}|y=1`).

4. **Wiring Distillation (`CE26`) & Where Quantum Bounds Enter (`R3–R4`):**
   - In non-signaling patch extensions on correlated noisy-PR boxes, parity wiring collapses intermediate cutoffs above Tsirelson in **one wiring step** (**`CE26`**).
   - **Phase S1 Attribution Erratum (2026-12-06):** Phase R's algebraic recurrence $\varepsilon \mapsto \varepsilon(2 - \varepsilon)$ (`414151/125000 = 3.313208`) is mathematically valid (and realized operationally on biased deterministic $P_{11}$ under flipped parity wiring; see [`docs/PHASE_S_REPORT.md`](PHASE_S_REPORT.md) §1), whereas Equations 5–6 of Brunner & Skrzypczyk (2009, *PRL* 102, 160403) on symmetric $P_C$ instead give $\varepsilon \mapsto \varepsilon(3 - \varepsilon)/2$ (`767651/250000 = 3.070604 > 2√2`). Phase S3 also upgrades Phase R's lexicographic `local_probe` (`CE28`) to permutation-invariant `AllClose` and `SymProbe`.
   - `r3_inner_product_forbids_positive_correlated_facet` proves in Lean 4 for **every** finite dimension `d` that Euclidean inner-product geometry (`‖u‖² = ‖v‖² = D`) blocks any nonzero weight `ε > 0` on that facet—showing cleanly why quantum correlations require independent inner-product / GPT structure rather than emerging from viability alone.

---

## 1. Unified 7-Case `GRF-Core` Sensitivity & Ablation Table (`experiments/phase_r_results.json`)

| Variant | Initial Seed | `spawn` / `drain` | Reachable | Sinks | Aubin Viable | Diff. Viable | Key Structural Takeaway |
|---|---|---|---|---|---|---|---|
| **`P3_n4`** | `P_3` (`n≤4`) | Yes / Yes | `12` | `4` | `8` | `4` | Smaller size ceiling yields `4/8` differentiated |
| **`P3_n5`** | `P_3` (`n≤5`) | Yes / Yes | `41` | `12` | `29` | **`23`** | Baseline Phase Q world (`36` non-commuting pairs) |
| **`P4_n5`** | `P_4` (`n≤5`) | Yes / Yes | `38` | `11` | `27` | **`23`** | Identical `23`-state differentiated attractor |
| **`C4_n5`** | `C_4` (`n≤5`) | Yes / Yes | `38` | `11` | `27` | **`23`** | Identical `23`-state differentiated attractor |
| **`Star4_n5`** | `Star_4` (`n≤5`) | Yes / Yes | `38` | `11` | `27` | **`23`** | Identical `23`-state differentiated attractor |
| **`P3_n5_no_spawn`** | `P_3` (`n≤5`) | **No** / Yes | `3` | `1` | `2` | **`0`** | **Mediator spawning is necessary for differentiated viability** |
| **`P3_n5_no_drain`** | `P_3` (`n≤5`) | Yes / **No** | `29` | **`0`** | `29` | **`23`** | Removing drains eliminates sinks, leaves core unchanged |

---

## 2. Four-Regime Correlation Taxonomy Across GRF World & Physics (`R3`)

| GRF World / Model Regime | Algebraic / Wiring Rule | Exact Verified Correlation Bound |
|---|---|---|
| **1. Disjoint Commuting Concrete Graphs (`E_{AB}=∅`)** | Local deterministic `local_probe` + finite mixtures | **Classical polytope $\mathcal{L}$ (`|CHSH| ≤ 2`**, Lean R3.1; `CHSH = -1` test) |
| **2. Shared-Bridge Reconditioning (`P_6`)** | Order-dependent bridge closing across `V_A, V_B` | **Outside static NS GPTs (`CE23`):** order asymmetry `(1,1)` vs `(0,1)` & signaling `[1, 0]` |
| **3. Non-Signaling Patch Gluing (`P_ε`, Fragile Bridge)** | Patch normalization without global fixed graph | Admits `PR = 4`; BS09 wiring amplifies `2.828 → 3.313208 → ~3.9722` (`CE26`); fragile-bridge viability caps `CHSH = 2` |
| **4. Euclidean Inner-Product / Quantum GPTs** | `‖u‖² = ‖v‖² = D` + Phase P `r = 2` + NRH/SSD/Purif | **Tsirelson & $\mathbb{C}$-QT:** excludes `ε > 0` correlated `PR` facet in ALL dimensions (`R3.2`) |

---

## 3. Originality Audit (`R4`) & Scientific Assessment (`R5`)

| Category | Phase R Items |
|---|---|
| **1. Established Mathematics** | Aubin–Cardaliaguet discriminating/robust viability hierarchy; bisimulation preservation of invariance; Bell–CHSH `|S| ≤ 2` mixture bound; Brunner–Skrzypczyk (2009) `ε(2-ε)` parity distillation; Tsirelson inner-product vertex rigidity. |
| **2. Novel Cross-Domain Synthesis** | Uniting discrete Aubin viability kernels, bisimulation vs. 1-step `ObsEquiv`, variable-carrier graph rewriting, and Bell wiring taxonomy inside one primitive ternary incidence formalism `Fit`. |
| **3. Genuine New GRF Results** | Choice-free Lean 4 theorems (`ProdGRF` iff, `CoupledGRF` criterion, `DiffViableKernel` cardinality bound, `CE24–CE27`, all-dimension `r3_inner_product_forbids_positive_correlated_facet`), `23`-state attractor invariance across `n=4` seeds, spawning necessity (`0` vs `23`), and non-tuned signaling on `P_6`. |
| **4. Open Conjectures** | Asymptotic growth of differentiated viability kernels for unbounded `n > 5`; complete multi-party patch-gluing classification beyond CHSH. |

### R5 Scientific Verdict on Wisdom as Relational Fitness
- **What GRF World strengthens:** *Wisdom as relational fitness* gains real, non-vacuous mathematical bite whenever participation must preserve **both** coupled interface viability (`CE24`), disturbance-robust adaptation (`CE25`), and nontrivial relational differentiation (`DiffViableKernel`, `CE22`).
- **What GRF World qualifies and challenges:** Bare 1-step admissibility (`RoleQuot`) does not guarantee long-run viability (`CE27`), closed meta-rules flatten (`CE20`), and relational fitness **does not uniquely derive quantum mechanics**—inner-product positivity (`R3.2`), NRH, local tomography (`r=2`), and purification remain independent physical assumptions.

---

## 4. Aggregate Formal Verification Totals (`Phases A–R`)

- **Core Lean 4 (`30` clean `.lean` files, `-DwarningAsError=true`, `0` `sorry`):** **`131` `#print axioms`-audited theorems** (`81` pure constructive `0`-axiom, `47` intuitionistic choice-free, `3` `Classical.choice`; **`0` `Classical.choice` across Phases L, M, N, O, P, and Q–R**).
- **Dependency Registry ([`lean/dependency_registry.json`](../lean/dependency_registry.json)):** **`481`** kernel declarations (**`213`** theorems), **`27`** formal counterexample refutations (**`CE1–CE27`**), and **`3`** cleanly isolated non-kernel Stage-2 / open entries (`E2.1–E2.2`, `C1`, `H3_open`).
