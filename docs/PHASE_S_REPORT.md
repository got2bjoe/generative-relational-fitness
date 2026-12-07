# Phase S Report — Structural Closure, Intrinsic Measurement, and Compositional Fitness

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Canonical Research Report (Markdown — Integrated with Core Lean 4 `v4.36.0` + Pure-Stdlib Structural Closure Suite).  
**Governing Charter & Formal Proofs:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](FOUNDATIONAL_RESEARCH_CHARTER.md), [`docs/PHASE_R_REPORT.md`](PHASE_R_REPORT.md), [`proofs/phase_s_structural_closure.md`](../proofs/phase_s_structural_closure.md).  
**Lean 4 Modules & Audit Outputs:** [`lean/GRF/DistillationAndSymmetry.lean`](../lean/GRF/DistillationAndSymmetry.lean), [`lean/GRF/StructuralViabilityTheory.lean`](../lean/GRF/StructuralViabilityTheory.lean), [`lean/GRF/EmergentGenerativeCapacity.lean`](../lean/GRF/EmergentGenerativeCapacity.lean), [`experiments/phase_s_structural_closure.py`](../experiments/phase_s_structural_closure.py), [`experiments/phase_s_results.json`](../experiments/phase_s_results.json), [`lean/axiom_audit.json`](../lean/axiom_audit.json), [`lean/dependency_registry.json`](../lean/dependency_registry.json).

---

## Executive Plain-English Answer to Phase S

Phase S set out to audit and resolve every open mathematical discrepancy exposed in Phase R, eliminate representation-dependent quirks in how GRF World is measured, and uncover general structural laws explaining how relational fitness behaves across sizes, equivalences, and scales.

Here is what **`13` new machine-checked Lean 4 theorems (`0` `Classical.choice`)** and the pure-stdlib verification script establish cleanly:

1. **Exact Distillation Audit (`S1`):**
   - **BS09 Erratum & Independent Verification:** Phase R correctly proved the algebra $\varepsilon' = \varepsilon(2 - \varepsilon)$, **but** Equations 5–6 of Brunner & Skrzypczyk (2009, PRL **102**, 160403, arXiv:0901.4070) on symmetric correlated noise $P_{\mathrm{sym}} = \varepsilon\,\mathrm{PR} + (1 - \varepsilon)\,P_C$ actually yield **$\varepsilon' = \varepsilon(3 - \varepsilon)/2$**, taking `CHSH_0 = 2.828` to **`767651/250000 = 3.070604 > 2√2`** in Step 1 (proved optimal across all `256` 2-copy XOR-output wirings).
   - **Operational Home for `ε(2 - ε)`:** Phase R's algebraic map $\varepsilon' = \varepsilon(2 - \varepsilon)$ (`414151/125000 = 3.313208`) is **valid mathematics** and is realized entry-for-entry across all `16` probabilities by applying a **local bit-flipped BS09 parity wiring** to the **biased deterministic-local mix** $P_{\mathrm{det}} = \varepsilon\,\mathrm{PR} + (1 - \varepsilon)\,P_{11}$.

2. **All-`n` Graph Viability Formula (`S2`):**
   - The `4`, `23`, and `130` (out of `141` viable / `183` reachable up to `n = 6`) differentiated kernels in `GRF-Core` are **not empirical accidents**. Whenever transition rewrites have relational inverses reaching a hub (like `close_bridge` / `prune_chord` reaching $K_k$), **every fixed-size connected class $\mathrm{Conn}(k)$ ($k \ge 3$) forms one mutually reachable strongly connected component** (`s2_symmetric_inverse_hub_mutual_reachability`).
   - Since non-regular graphs always break single-orbit symmetry (`s2_non_regular_implies_multi_orbit`), `DiffViable` equals **all non-vertex-transitive connected graphs of size $k \ge 4$**: exact counts $0 + 4 + 19 + 107 = \mathbf{130}$. At $n \le 4$ starting from $P_4$ with spawning disabled (`P4_n4_no_spawn`), the system visits `9` states (`3` sinks, `6` viable, **`4` diff-viable**).

3. **Symmetry Obstruction & Intrinsic Measurements (`S3`, `CE28`):**
   - **Why `local_probe` broke symmetry (`CE28`):** On a free symmetry orbit, **no deterministic rule can stay invariant under relabeling** (`s3_symmetry_obstruction_no_equivariant_choice`, `0` axioms). On `orig = [(0,1),(0,2),(0,3),(0,4),(1,5),(3,5)]` vs. swapping `0 ↔ 2`, lexicographic selection flips `0 → 1`.
   - **Two Intrinsic Upgrades:** Measuring by simultaneous closure (**`AllClose`**, outcome `0`) or uniform distribution over all eligible bridges (**`SymProbe`**, exact `{0: 1/3, 1: 2/3}`, unreduced `(2, 4, 6)`) stays **100% invariant across all `36` (`3! × 3!`) region-preserving relabelings**.

4. **Differentiation Decay (`CE29`) & Weakest Congruence (`S4`):**
   - Having `≥ 2` distinct 1-step roles inside a viable region does **not** ensure future differentiation stays alive (**`CE29`**): two distinct roles in `ce29Graph` can merge forever into a differentiation-dead loop (`0` vs `1` → `2`).
   - Across `5` distinct levels (`HasFuture > ViableKernel > GuarViable > MultiRoleViable > DiffViableKernel`) and `4` operational equivalences (`ObsEquiv ⊊ ForwardSim ⊊ FullBisim ⊆ CompCong`), **`FullBisim`** is the exact minimal relation preserving guaranteed viability and composing cleanly under coupled interfaces (`s4_full_bisim_preserves_guar_viable_and_coupled_congruence`, `0` axioms).

5. **Intrinsic Probes Stay Classical When Disjoint (`S5`):**
   - Testing both `AllClose` and `SymProbe` shows that when measurement regions do not share bridges ($E_{AB} = \emptyset$), intrinsic probes factorize and satisfy **`|CHSH| ≤ 2`** unconditionally (`s5_factorized_intrinsic_symprobe_forces_classical_chsh_le_two`), whereas coupled paths like $P_6$ under `SymProbe` yield **relabeling-invariant causal signaling** (`1` vs `1/2`), confirming quantum Tsirelson violations do not arise from factorized concrete graph probes alone.

6. **Emergent Generative Capacity (`S6`, `CE30`):**
   - Relational fitness proves **constructively creative (`0` axioms)** across four pillars: (i) two dead constituents `IsoA, IsoB` produce endless mutual viability `MutualAB` (positive dual to `CE24`); (ii) single-role symmetric parts `SymPart` constitute genuine differentiation under pairing `RelComp`; (iii) $n_{\mathrm{crit}} = 4$ unlocks structural amplification (`0 → 4 → 23 → 130`) and unbounded `enablingLadder` novelty; and (iv) macro context reconditions micro admissibility reciprocally in `CrossScaleGRF`, strictly exceeding `OneWayAgg` (**`CE30`**).

---

## 1. S1 — BS09 Symmetric vs. Flipped Biased-`P_{11}` Trajectories (`experiments/phase_s_results.json`)

| Step $k$ | BS09 Eqs. 5–6 (`P_sym = ε PR + (1-ε) P_C`, $\varepsilon'=\varepsilon(3-\varepsilon)/2$) | Biased `P_{11}` Flipped (`ε' = ε(2 - ε)`) |
|---|---|---|
| `0` | $\varepsilon_0 = 414/1000$, $\mathrm{CHSH}_0 = 707/250 = \mathbf{2.828}$ (`< 2√2`) | `2.828` (`< 2√2`) |
| `1` | $\varepsilon_1 = 267651/500000$, $\mathrm{CHSH}_1 = \mathbf{767651/250000 = 3.070604}$ (`> 2√2`, opt/256) | **`414151/125000 = 3.313208`** (`> 2√2`) |
| `2` | $\mathrm{CHSH}_2 \approx \mathbf{3.319358}$ | `≈ 3.702472` |
| `3` | $\mathrm{CHSH}_3 \approx \mathbf{3.543860}$ | `≈ 3.9722` (Step 3 `~3.9722`) |
| `4` | $\mathrm{CHSH}_4 \approx \mathbf{3.719914}$ | `→ 4` |

---

## 2. S2 — Exact All-`n` Graph Counts & SCC Law in `GRF-Core`

| Order $k$ | Connected Graphs `|Conn(k)|` (OEIS `A001349`) | Vertex-Transitive `|VT(k)|` | Diff-Viable `|Conn(k)| - |VT(k)|` | Single SCC under `close_bridge`/`prune_chord`? | Cumulative (`n ≤ k`) Viable / Diff-Viable |
|---|---|---|---|---|---|
| `k = 3` | `2` (`P_3, K_3`) | `1` (`K_3`) | **`0`** (`P_3` drains/closes to `VT`!) | Yes | `2` / `0` |
| `k = 4` | `6` | `2` (`C_4, K_4`) | **`4`** | Yes | `8` / **`4`** *(also `P4_n4_no_spawn`: `9,3,6,4`)* |
| `k = 5` | `21` | `2` (`C_5, K_5`) | **`19`** | Yes | `29` / **`23`** |
| `k = 6` | `112` | `5` | **`107`** | Yes | `141` (`183` reach, `42` sinks) / **`130`** |

*(General threshold theorem: $n_{\mathrm{crit}} = 4$ is the exact onset where a connected graph space sustains non-vertex-transitive differentiated viability inside a closed size class, because for $k \le 3$ the only connected non-VT graph `P_3` exits solely to vertex-transitive `K_3` or `C_4`.)*

---

## 3. S3–S6 — Intrinsic Probes, Equivalence Separation & Emergent Capacity

| Section / Witness | Core Question | Verified Lean 4 / Python Result | Axiom Footprint |
|---|---|---|---|
| **S3 / `CE28`** | Does lexicographic tie-breaking stay label-invariant? | No (`0 ≠ 1` on `0 ↔ 2`); `AllClose = 0` & `SymProbe = {0: 1/3, 1: 2/3}` invariant over all `36` relabelings | **`0` axioms (`[]`)** |
| **S4 / `CE29`** | Does multi-role `ViableKernel` keep differentiating forever? | No (`ce29Graph` `0, 1` collapse into dead state `2`) | `['propext', 'Quot.sound']` |
| **S4.1** | Weakest compositional equivalence preserving safety + viability? | **`FullBisim`**: strictly beats `ForwardSim` (`fwdOnlyGraph`) and composes across `CoupledGRF` | **`0` axioms (`[]`)** |
| **S5.1** | Can factorized intrinsic graph probes violate CHSH? | No: **all** bounded disjoint intrinsic probes satisfy `\|CHSH\| ≤ 2`; coupled `P_6` yields invariant signaling `[1, 1/2]` | `['propext', 'Quot.sound']` |
| **S6.1–6.3** | Can relational fitness generate viability, roles, and novelty from non-viable/symmetric parts? | Yes: `IsoA/IsoB → MutualAB`, `SymPart → RelComp`, `n_crit = 4` (`0→4→23→130`), and unbounded `enablingLadder` | **`0` axioms (`[]`)** |
| **S6 / `CE30`** | Does reciprocal cross-scale constitution reduce to one-way aggregation? | No: macro `s.2` switches micro admissibility in `CrossScaleGRF`, impossible under any `microG` | **`0` axioms (`[]`)** |

---

## 4. Literature Audit & Open Problems

1. **Primary Literature Alignment:**
   - **Brunner & Skrzypczyk (2009), *PRL* 102, 160403 (`arXiv:0901.4070`):** Exact Eqs. 5–6 recurrence $\varepsilon' = \varepsilon(3 - \varepsilon)/2$ verified across all `16` matrix entries and certified optimal over `256` XOR wirings; Phase R's algebraic $\varepsilon(2 - \varepsilon)$ cleanly separated onto biased deterministic $P_{11}$ with local output bit flips.
   - **OEIS `A001349` & Vertex-Transitive Enumeration:** Connected unlabeled graphs (`2, 6, 21, 112`) and vertex-transitive counts (`1, 2, 2, 5`) match established graph enumeration identically.
   - **Aubin–Cardaliaguet Viability & Milner/Park Bisimulation:** Cleanly bridged with variable-carrier graph rewriting and Bell correlation geometry inside pure Core Lean 4 (`0` `Classical.choice`).
2. **Open Directions for Future Investigation:**
   - Does any **non-factorized** global graph probe over connected relational states escape the classical polytope *without* introducing directional signaling, or is contextual bridge-sharing inherently dual to signaling outside independent Hilbert/GPT postulates?
   - Asymptotic ratio $\bigl(|\mathrm{Conn}(k)| - |\mathrm{VT}(k)|\bigr) / |\mathrm{Conn}(k)| \to 1$ as $k \to \infty$ (almost all large connected graphs are asymmetric and non-regular, hence support nontrivial differentiated viability whenever reversible closure reaches $K_k$).

---

## 5. Aggregate Formal Verification Totals (`Phases A–S`)

- **Core Lean 4 (`33` clean `.lean` files, `-DwarningAsError=true`, `0` `sorry`):** **`144` `#print axioms`-audited theorems** (`90` pure constructive `0`-axiom, `51` intuitionistic choice-free, `3` `Classical.choice`; **`0` `Classical.choice` across Phases L, M, N, O, P, Q, R, and S**).
- **Dependency Registry ([`lean/dependency_registry.json`](../lean/dependency_registry.json)):** **`530`** kernel declarations (**`228`** theorems), **`30`** formal counterexample refutations (**`CE1–CE30`**), and **`3`** cleanly isolated non-kernel Stage-2 / open entries (`E2.1–E2.2`, `C1`, `H3_open`).
