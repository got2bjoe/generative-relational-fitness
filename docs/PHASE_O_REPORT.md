# Phase O Report — Relational Fitness as a Physical Constraint

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Canonical Research Report (Markdown — Integrated with Core Lean 4 `v4.36.0` + Pure-Stdlib Python Verification).  
**Governing Charter & Context:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](FOUNDATIONAL_RESEARCH_CHARTER.md), [`docs/PHASE_G_REPORT.md`](PHASE_G_REPORT.md), [`docs/PHASE_H_REPORT.md`](PHASE_H_REPORT.md), [`docs/PHASE_N_REPORT.md`](PHASE_N_REPORT.md).  
**Formal Proof Suite & Audit Outputs:** [`proofs/phase_o_physical_constraint.md`](../proofs/phase_o_physical_constraint.md), [`experiments/phase_o_compositional_extension.py`](../experiments/phase_o_compositional_extension.py), [`experiments/phase_o_results.json`](../experiments/phase_o_results.json), [`lean/axiom_audit.json`](../lean/axiom_audit.json), [`lean/dependency_registry.json`](../lean/dependency_registry.json).

---

## Executive Plain-English Answer to Phase O

Phase O asked a direct test question: **Does "wisdom as relational fitness" produce genuine mathematical constraints on physically possible systems—or is it strictly philosophical commentary?**

Here is the honest, machine-checked answer:

1. **Where It Does Real Work — Atemporal Compositional Extension:** When relational fitness is tested not on an isolated measurement context, but on **whether compatible descriptions survive composition across wider interfaces and parallel copies** (O1, without assuming physical time), sharp obstructions eliminate prominent post-quantum and acausal toy models while admitting quantum mechanics:
   - **Interface-extension / No-Restriction (`P-O3`):** Eliminates **Almost-Quantum** (`P_{AQ-IC}` and tripartite NRH `-0.003043`), **Marginal `GW_1`** (`W = -1/10`), **Simultaneous-AB `GW_1`** (`W_{442} = -2/75`), and **post-$\mathcal{Q}_1$ `P*`** (`tr(Z_int G_1(P*)) = -18 < 0`) while admitting complex quantum theory.
   - **Cross-copy causal extension:** Proves in `0`-axiom Lean 4 (`o1_bfw_single_copy_consistent`, `o1_bfw_cross_copy_grandfather_paradox`, `o1_bfw_cross_copy_bootstrap_paradox`) that Baumeler–Feix–Wolf's `bfw` process passes single-copy checks `64/64` yet breaks (`0` and `2` fixed points) under parallel cross-copy extension, whereas acyclic causal DAGs pass unconditionally (`o1_fixed_dag_survives_all_cross_talk`).
   - **Observational blindness threshold:** Proves `m >= k + 2` (`o1_copy_extension_threshold_lower_bound`) cleanly explains why `3×3` observations on `P*` (`16/16` classical) and `k=2` simultaneous `GW_2^{sim,(4,4,2)}` (`1,024` vars, `0.0` violation) hide nonlocality until enough distinct settings are tested together.
2. **Where Over-Strong Extension Over-Excludes Quantum Theory (`CE13`):** Unrestricted `1 → 2` symmetric no-signaling copy extension (`P-O2`) forces `|CHSH| ≤ 2` (`o2_ce13_symmetric_bob_extension_forces_chsh_le_two`, zero `Classical.choice`), excluding quantum entanglement (`2828` at `D = 1000`) alongside PR boxes.
3. **What Relational Fitness Alone Does NOT Explain (`CE14–CE15`):**
   - Qualitative relational fitness (`FitProj` + `HasArticulation`) admits PR boxes (`CHSH = 4 > 2√2`, **`CE14`**, `0` axioms).
   - Boolean/possibilistic compatibility is structurally blind to quantitative NRH violations like `W = -1/10` (**`CE15`**, `0` axioms).
   - Therefore, relational fitness acts as an **organizing conceptual constraint (`O1`) identifying where compositional extension breaks**, while the quantitative exclusions themselves require **independent probabilistic, convex-positivity, and GPT postulates** (`RCA-1..5`). **No deviation from complex quantum mechanics ($\mathbb{C}$-QT) is predicted or claimed.**

---

## 1. O1–O2 Physical Discrimination Matrix (6 Models × 5 Principles)

Cross-verified solver-free by [`experiments/phase_o_compositional_extension.py`](../experiments/phase_o_compositional_extension.py) (`experiments/phase_o_results.json`):

| Candidate Compositional-Extension Principle | Classical ($\Delta_d$) | Complex QT ($\mathbb{C}$-QT) | Real QT ($\mathbb{R}$-QT) | Almost-Quantum ($\tilde{\mathcal{Q}}$) | 1-Ghostworld ($\mathrm{GW}_1$) | Boxworld ($C_\square$) | Equivalence to Existing GPT Literature |
|---|---|---|---|---|---|---|---|
| **`P-O1` — Local Context Admissibility** | Pass | Pass | Pass | Pass | Pass | Pass | Minimal sheaf/NS compatibility (Abramsky–Brandenburger 2011) |
| **`P-O2` — Unrestricted $1\to 2$ Symmetric Copy Extension (`CE13`)** | Pass | **Fail** | **Fail** | **Fail** | **Fail** | **Fail** | Equivalent to Bell monogamy (Terhal–Doherty–Spedalieri 2003; Toner 2009) — **over-excludes $\mathbb{C}$-QT** |
| **`P-O3` — Compositional NRH Interface Closure (`RCA-1`)** | Pass | **Pass** | Pass | **Fail** (`-0.003043` / `P_{AQ-IC}`) | **Fail** (`-1/10`, `-2/75`, `tr=-18`) | Pass | Operational No-Restriction closure (Sainz et al. 2018; Phase D/F/G) |
| **`P-O4` — Bilateral Coherent Continuation / Reversible Entangling (`RCA-2`)** | **Fail** | **Pass** | Pass | Undefined | Undefined | **Fail** (Gross et al. 2010) | Equivalent to continuous reversible entangling (Masanes–Müller 2011; Phase D) |
| **`P-O5` — Non-Holistic Joint Determination (`RCA-4`)** | Pass | **Pass** | **Fail** ($\dim 10 > 9$) | N/A | Pass (bipartite) | Pass | Equivalent to Local Tomography (Hardy 2001; Barnum–Müller–Ududec 2014) |

**Result:** Only **`P-O3` + `P-O4` + `P-O5`** jointly isolate **$\mathbb{C}$-QT (`['C-QT']`)** among the 6 tested model classes—and **`P-O3`..`P-O5` correspond cleanly to established GPT postulates (`RCA-1, RCA-2, RCA-4`)** rather than newly invented physical laws.

---

## 2. O3 Necessity & Independence Audit (Lean 4 `0` `Classical.choice`)

| Lean Theorem | Axioms | What It Proves About Necessity / Sufficiency |
|---|---|---|
| `o1_copy_extension_threshold_lower_bound` | `[]` (`0`) | Analytic proof that $m \le k + 1$ guarantees a single $(k+1)$-tuple covers all settings (`m_crit(k) ≥ k + 2`). |
| `o1_bfw_single_copy_consistent` vs. `o1_bfw_cross_copy_grandfather_paradox` / `bootstrap` vs. `o1_fixed_dag_survives_all_cross_talk` | `[]` (`0`) | Exact separation between single-copy consistency (`64/64`) and unrestricted parallel cross-copy extension (`0` and `2` fixed points on `bfw` vs. unique preservation on all DAGs). |
| `o2_sym_bob_ext_exact_identities`, `o2_ce13_symmetric_bob_extension_forces_chsh_le_two`, `o2_quantum_tsirelson_and_pr_exclude_sym_bob_ext` | `['propext', 'Quot.sound']` (`0` Choice) | Refutes `P-O2`: any integer-scaled `SymBobExt` forces `|CHSH| ≤ 2 * D`, blocking both quantum-attainable `2828` (`D = 1000`) and PR (`4 * D`). |
| `o3_ce14_qualitative_fitness_admits_pr_box` | `[]` (`0`) | Refutes qualitative sufficiency: `G_PR` passes universal coherence, `FitProj`, and `HasArticulation` while reaching `CHSH = 4`. |
| `o3_ce15_boolean_fitness_blind_to_nrh_obstruction` & `o3_qualitative_fitness_requires_independent_quantitative_premises` | `[]` / `['propext']` | Refutes Boolean sufficiency: idempotent OR/AND bilinear evaluation stays inside `{false, true}` while signed additive conservation on the identical support yields `(3+3+3)-10 = -1 < 0`. |

---

## 3. O4 Scientific Consequences & Concrete Phase G / H Benchmarks

All quantitative benchmarks match standard $\mathbb{C}$-QT and specify concrete structural boundaries (rather than claiming new physics beyond quantum mechanics):
1. **Monogamy Visibility Bound (`v > 1/2`):** Any Bell–CHSH violation above visibility $v = 1/2$ (`v^2 = 1/4 < 1/2 = v_Q^2 < 1`, certified exactly in `phase_o_compositional_extension.py`) strictly forbids unrestricted `1 → 2` symmetric no-signaling extension.
2. **Minimum Setting-Completeness for Observational Blindness (`m ≥ k + 2`):** Under `k`-copy symmetric overlap compatibility (`GW_k^sim`), any empirical family can simulate classical local distributions on every `m ≤ k + 1` setting subset—matching Theorem G2.1 (`16/16` `(3,3,2)` subtables classical for `P*`, `I_{4422} = 1/4`, `tr(Z_int G_1(P*)) = -18 < 0`), Theorem G2.2 (`GW_2^{sim,(4,4,2)}` bound `0`), and Theorem H3.1 (`P_5^*` attaining `I_{5522} = 1/2` with `0/100` `(3,3,2)` violations and `12/25` `(4,4,2)` violations). Testing candidate post-quantum shareability requires setting count $m \ge k + 2$.
3. **Cross-Copy Process Rigidity:** Single-copy consistency of deterministic indefinite-causal processes (`bfw`, `64/64`) breaks under unrestricted local cross-copy wiring (`339/1331` paradoxes) unless constrained to fixed acyclic causal order (`0/1331` paradoxes) or factorized non-cross-talk interfaces (`4096/4096`).

---

## 4. Aggregate Verification Totals (`Phases A–O`)

- **Core Lean 4 (`21` clean `.lean` files, `-DwarningAsError=true`, `0` `sorry`):** **`98` `#print axioms`-audited theorems** (`61` pure constructive `0`-axiom, `34` intuitionistic choice-free, `3` `Classical.choice`; **`0` `Classical.choice` across Phases L, M, N, and O**).
- **Dependency Registry ([`lean/dependency_registry.json`](../lean/dependency_registry.json)):** **`355`** kernel declarations (**`156`** theorems), **`15`** formal counterexample refutations (**`CE1–CE15`**), and **`3`** cleanly isolated non-kernel Stage-2 / open entries (`E2.1–E2.2`, `C1`, `H3_open`).
