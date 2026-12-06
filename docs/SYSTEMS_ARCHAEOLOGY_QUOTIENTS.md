# Phase G5 — Compositional Relational Identity for Systems Archaeology & Living Calculus

**Scope boundary:** This is an algorithmic and graph-theoretic study for Systems Archaeology and structural graph matching (unpointed ROM graphs, contextual RAM disambiguation layers, and Rust structural inference). It makes **zero claims** about quantum foundations, physical laws, or pre-established Hebrew metaphysics.

All three prototype experiments are implemented and verified in [`experiments/phase_g_systems_archaeology.py`](../experiments/phase_g_systems_archaeology.py) (`phase_g_systems_archaeology_results.json`).

---

## 1. Seven Equivalences Compared for Structural Graph Matching

| Equivalence Notion | Mathematical Basis | Behavior on Test Graphs | Best Architectural Fit |
|---|---|---|---|
| **1. Trace Equivalence ($\sim_{\text{tr}}$)** | Equal sets of finite action/label sequences | **Fails branching congruence:** merges `s0` & `t0` despite opposite deadlocks | Surface string matching / flat keyword indexing only |
| **2. Strong Bisimulation ($\approx_{\text{strong}}$)** | Park (1981) / Milner (1980) partition refinement | **Separates** `s0` vs `t0`, preserves parallel synchronization congruence | Exact **unpointed ROM** structural isomorphism matching |
| **3. Weak / $\tau$-Bisimulation ($\approx_{\text{weak}}$)** | Collapses silent mediation steps ($\tau$-closure) while keeping branching | Merges direct `op` (`p0`) with mediated `tau -> op` (`q0`) where strong bisimulation over-splits | Bridging **ROM $\leftrightarrow$ RAM mediation layers** without false structural mismatches |
| **4. Refusal / Testing ($\sim_{\text{fail}}$)** | De Nicola–Hennessy (1984) trace + enabled-refusal sets | Separates `s0` vs `t0` via refusal mismatch after `op` | Context-compatibility / deadlock safety checks |
| **5. Contextual Equivalence ($\equiv_{\text{ctx}}$)** | Synchronization behavior against external observer graphs | Direct operational witness (`deadlocks: False vs True`) | End-to-end validation of composed graph modules |
| **6. Probabilistic Bisimulation ($\approx_{\text{prob}}$)** | Larsen–Skou (1991) weighted block-mass equivalence | Exact on identical weights; brittle under `2%` corpus drift | Deterministic/exact probabilistic model checking |
| **7. Behavioral Pseudometric ($d_{\text{beh}}$)** | Desharnais et al. (2004) discounted Kantorovich fixed point | Smoothly ranks near-match (`0.0160`) vs distinct topology (`0.8000`) | **Weighted RAM** corpus inference & Rust approximate graph similarity search |

---

## 2. Three Reproducible Systems Archaeology Scenarios

1. **Scenario A (ROM Branching Operators):** Two root operators share the exact trace set `{"op", "op fit", "op div"}` (`trace_equivalent = True`), yet synchronizing with observer `op -> fit` produces zero deadlocks on `s0` (`False`) and immediate deadlock on `t0` (`True`). Strong bisimulation and refusal equivalence both detect the branching mismatch cleanly.
2. **Scenario B (RAM Mediation Steps):** Direct transition `p0 -op-> p1` and gloss-mediated transition `q0 -tau-> q_med -op-> q1` are falsely separated by strong bisimulation (`False`), yet properly unified by weak $\tau$-bisimulation (`True`).
3. **Scenario C (Corpus Frequency Drift):** Perturbing branch weights from `(0.50, 0.50)` (`u0`) to `(0.52, 0.48)` (`v0`) breaks exact Larsen–Skou equivalence (`False`), whereas the Desharnais–Gupta–Jagadeesan–Panangaden discounted Kantorovich metric ($\gamma = 0.8$) yields `d(u0, v0) = 0.0160` vs. `d(u0, w0) = 0.8000` against a structurally different operator `w0`—providing a drop-in quantitative scoring signal for Rust structural graph comparison without sacrificing branching sensitivity.
