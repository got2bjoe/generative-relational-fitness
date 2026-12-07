# Phase P Report — The Constitution of Physical Constraints

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Canonical Research Report (Markdown — Integrated with Core Lean 4 `v4.36.0` + Pure-Stdlib Python Verification).  
**Governing Charter & Context:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](FOUNDATIONAL_RESEARCH_CHARTER.md), [`docs/PHASE_O_REPORT.md`](PHASE_O_REPORT.md), [`proofs/phase_p_constitution_of_constraints.md`](../proofs/phase_p_constitution_of_constraints.md).  
**Executable Verification & Registries:** [`experiments/phase_p_constitution_audit.py`](../experiments/phase_p_constitution_audit.py), [`experiments/phase_p_results.json`](../experiments/phase_p_results.json), [`lean/axiom_audit.json`](../lean/axiom_audit.json), [`lean/dependency_registry.json`](../lean/dependency_registry.json).

---

## Executive Plain-English Answer to Phase P

Phase O showed that qualitative logic alone cannot force quantitative quantum bounds (`CE14`, `CE15`). Phase P investigated **whether quantitative structure and the quantum selection principles themselves have a deeper structural explanation**, testing four questions directly:

1. **P1 — Where Quantitative Counting Comes From (`CE16–CE17`):**
   - If combining relational possibilities only satisfies **weak monotonicity** ("more never makes things worse"), possibilities can **saturate** (`1 + 1 = 1` in Boolean logic, **`CE16`**) so numbers never build up and complements stay ambiguous.
   - The instant compositional aggregation satisfies **strict consequential difference** ("adding a genuine positive alternative strictly increases the combined weight", $x < y \implies x \oplus z < y \oplus z$), **non-idempotence ($a \oplus a \ne a$), unbounded counting ($1, 2, 3, \dots$ embedded injectively into the system), and unique context complements follow automatically** with **0 axioms** (`p1_strict_monotonicity_forces_non_idempotent_accumulation`).
   - However, **Archimedean comparability** (ruling out two-scale "infinitesimals" via **`CE17`** on lexicographic `Nat × Nat`) and real/Hilbert geometry remain **independent mathematical assumptions**—not free consequences of relational participation alone.

2. **P2 — Why the Quantum Principles Fit Together (`C-QT` as the Unique Balanced Defect `r = 2`):**
   - Across **all** finite composite dimensions $n_A, n_B \ge 2$ and all symmetric Jordan state-space degrees $r$ (`0` Classical, `1` Real QT, `2` Complex QT, `4` Quaternionic QT), Lean 4 proves one exact unifying identity (`p2_jordan_local_tomography_identity`, `0` `Classical.choice`):
     $$4\big(K_r(n_A)K_r(n_B) - K_r(n_A n_B)\big) = n_A n_B\,r(r-2)(n_A-1)(n_B-1).$$
   - In non-classical theories ($r \ge 1$), **local tomography holds across composite systems if and only if $r = 2$ (Complex Quantum Theory)**: Real QT ($r = 1$) always leaves holistic hidden parameters invisible to local measurements (`-1, -9, -36`), while Quaternionic QT ($r = 4$) always over-counts local parameters relative to joint dimension (`+8, +72, +288`).

3. **P3 — Adversarial Stress-Test Across 13 Physical Models & `CE18–CE19`:**
   - Expanding Phase O's 6 models to **13 GPT / nonstandard models × 7 principles** catches two hidden loopholes:
     - **`CE18` (`C-QT_super`):** Block-superselected complex quantum theory ($M_2(\mathbb{C})_+ \oplus M_2(\mathbb{C})_+$) passes **all five** Phase O / local-tomographic conditions (`P1 + NRH + SSD + LT + ContRevEntangling`, $8 \times 8 = 64$), yet fails **Purification** (`1/2 ⊕ 1/2` has zero pure purification) and **Connected Pure-State Transitivity**!
     - **`CE19` (`Spekkens` 1-ebit octahedron):** Passes **Local Tomography** ($4 \times 4 = 16$) and discrete reversible **CNOT entangling**, yet breaks **No-Restriction Closure** (`cubeCorner = (1,1,1,1)` lies outside the $6$-ray octahedron cone) and **Strong Self-Duality** ($6 \ne 8$ extremal rays).
   - **Exact Uniqueness Boundary:** Only irreducible **`['C-QT']`** survives `P1 + NRH + SSD + LT + ContRevEntangling` plus **either** `ConnectedPureTransitivity` **or** `Purification` (whereas Fermionic `F-QT` survives `P1 + NRH + SSD + ContRevEntangling + Purification` without `LT` alongside `R-QT`, confirming Purification does not imply Local Tomography).

4. **P4 — Scientific Consequences & Honest Separation of Roles:**
   - **What illuminates the wisdom proposition:** Relational fitness (coherence, consequentiality, and further continuation across open composition) directly explains **atemporal cross-copy process collapse (`Q0`, `bfw` `339/1331` vs DAG `0/1331`)**, **the $m_{\text{crit}}(k) \ge k + 2$ setting threshold**, and—once consequential addition is strictly monotone—**why non-idempotent counting arises without presupposing real probabilities**.
   - **What belongs independently to established physics & mathematics:** Archimedean real scaling (`CE17`), linear convex duality (`Q1`), positive-semidefinite/Born geometry (`Q2`), and sector-irreducibility + complex tensor structure (`Q3`). **No deviation from standard complex quantum mechanics ($\mathbb{C}$-QT) is predicted.**

---

## 1. P1 Theorems & Counterexamples (`QuantitativeConstitution.lean`)

| Theorem / Counterexample | Lean Axioms | Mathematical Finding |
|---|---|---|
| **`CE16` (`p1_ce16_weak_monotonicity_admits_idempotent_collapse`)** | `['propext']` | Weak right-monotonicity on `(Bool, ||)` satisfies distinguishability (`false < true`) while collapsing idempotently (`nsmul (n+1) true = true`) with non-unique complements. |
| **`p1_idempotent_blocks_cancellation` & `p1_cancellation_forces_unique_additive_complement`** | `[]` (`0`) | Cancellation strictly rules out nonzero idempotents ($a \oplus a = a \implies a = 0$) and enforces unique context complements. |
| **`p1_strict_monotonicity_forces_non_idempotent_accumulation`** | `[]` (`0`) | Strict right-monotonicity ($x < y \implies x \oplus z < y \oplus z$) on any $0 < a$ derives $a \oplus a \ne a$, strictly increasing multiples, and injective counting $\mathbb{N} \hookrightarrow \alpha$. |
| **`CE17` (`p1_ce17_strict_cancellative_admits_non_archimedean`)** | `['propext']` | Lexicographic $\mathbb{N} \times \mathbb{N}$ satisfies BOTH strict monotonicity AND full cancellation while violating Archimedeanity via `(0, n) < (1, 0)` for all $n$. |

---

## 2. P2–P3: 13-Model × 7-Principle Adversarial Matrix

Verified in pure stdlib Python ([`experiments/phase_p_constitution_audit.py`](../experiments/phase_p_constitution_audit.py) → [`experiments/phase_p_results.json`](../experiments/phase_p_results.json)):

| Model Class | `P1` Conserv. | `P2` NRH | `P3` SSD | `P4` Local Tom. | `P5` Cont. Rev. Ent. | `P6` Conn. Pure Trans. | `P7` Purif. | Exact Notes / Literature Witness |
|---|---|---|---|---|---|---|---|---|
| **Classical ($\Delta_d$)** | Pass | Pass | Pass | Pass | **Fail** | **Fail** | **Fail** | $r=0$, discrete extremal states (`0` entangling) |
| **Complex QT ($\mathbb{C}$-QT)** | **Pass** | **Pass** | **Pass** | **Pass** | **Pass** | **Pass** | **Pass** | Unique survivor when `P1–P5` + (`P6` or `P7`) hold |
| **`C-QT_super` (`CE18`)** | Pass | Pass | Pass | Pass | Pass | **Fail** | **Fail** | $M_2(\mathbb{C})_+ \oplus M_2(\mathbb{C})_+$ (`8×8 = 64`), no cross-sector purification of `(1/2, 1/2)` |
| **Real QT ($\mathbb{R}$-QT)** | Pass | Pass | Pass | **Fail** | Pass | Pass | Pass | $r=1$ holistic surplus (`-1, -9, -36` for $n=2,3,4$) |
| **Quaternionic QT ($\mathbb{H}$-QT)** | Pass | Pass | Pass | **Fail** | **Fail** | Pass | **Fail** | $r=4$ dimensional deficit (`+8, +72, +288`; Baez 2012) |
| **Fermionic QT (`F-QT`)** | Pass | Pass | Pass | **Fail** | Pass | **Fail** | Pass | D'Ariano et al. (2014): parity superselection keeps Purification, breaks LT & connectedness |
| **Spekkens 1-ebit (`CE19`)** | Pass | **Fail** | **Fail** | Pass | **Fail** | **Fail** | **Fail** | `K_1=4, K_2=16`, discrete CNOT involution; `cubeCorner ∉ C_oct` (`6 ≠ 8` rays) |
| **Restricted Bloch (`Bloch_rest`)** | Pass | **Fail** | **Fail** | Pass | **Fail** | **Fail** | **Fail** | Axis-restricted effect subcone $E \subsetneq L_3^*$ (Phase F3) |
| **Pentagon ($C_5$)** | Pass | Pass | Pass | Pass | **Fail** | **Fail** | **Fail** | Static entanglement (`-0.6180`), finite $D_5$ symmetry (Phase E) |
| **Spin factor `B^4` (`L_4 ⊂ ℝ^5`)** | Pass | Pass | Pass | **Fail** | **Fail** | Pass | **Fail** | Cone dim $K=5$, $S^3$ pure states (`SO(4)` transitive) |
| **Boxworld ($C_\square$)** | Pass | Pass | **Fail** | Pass | **Fail** | **Fail** | **Fail** | $r_0+r_2=r_1+r_3$ fails SSD; Gross et al. (2010) |
| **Bidisk / $L_2 \otimes_{\min} L_2$** | Pass | Pass | **Fail** | Pass | **Fail** | Pass | **Fail** | Exposed dual face mismatches (`2≠3` in $\mathbb{R}^5$, `6≠5` in $\mathbb{R}^9$; `E2.1–E2.2`) |
| **Almost-Quantum & `GW_1`** | Pass | **Fail** | **Fail** | **Fail** | **Fail** | **Fail** | **Fail** | Compositional NRH failures (`P_{AQ-IC}`, `W = -1/10`, `W_{442} = -2/75`) |

---

## 3. P4 Four-Tier Benchmark Taxonomy (`Q0–Q3`)

| Tier | Minimum Algebraic Assumptions | Benchmarks Explained |
|---|---|---|
| **`Q0` — Qualitative + DAG Ordering** | Coherent continuation + cross-talk composition (zero probabilities) | `bfw ⊗ bfw` paradoxes (`339/1331`) vs. DAGs (`0/1331`); setting blindness bound $m_{\text{crit}}(k) \ge k + 2$ |
| **`Q1` — `P1` Conservation + Linear NRH** | Strict consequential additivity + Archimedean $\mathbb{R}_{\ge 0}$ + $E = C^*$ | `GW_1^marg` `W = -1/10`; `sim332` collapse; `GW_2^sim(4,4,2)` bound `0`; Spekkens octahedron NRH failure (`CE19`) |
| **`Q2` — Quadratic PSD Geometry** | Positive-semidefinite Gram / Hermitian positivity + Born-type inner product | `P* ∉ Q_1` (`tr(Z_int G_1(P*)) = -18 < 0`); `P_{AQ-IC}` vs. `Q_2`; Tsirelson CHSH visibility bound $v_Q^2 = 1/2$ |
| **`Q3` — Irreducible Complex QT** | `Q2` + local tomography (`r=2`) + connected pure transitivity / purification | Exclusion of `R-QT` (`-1,-9,-36`), `H-QT` (`+8,+72,+288`), `F-QT`, and `C-QT_super` (`CE18`) |

---

## 4. Aggregate Formal Verification Totals (`Phases A–P`)

- **Core Lean 4 (`24` clean `.lean` files, `-DwarningAsError=true`, `0` `sorry`):** **`110` `#print axioms`-audited theorems** (`64` pure constructive `0`-axiom, `43` intuitionistic choice-free, `3` `Classical.choice`; **`0` `Classical.choice` across Phases L, M, N, O, and P**).
- **Dependency Registry ([`lean/dependency_registry.json`](../lean/dependency_registry.json)):** **`409`** kernel declarations (**`186`** theorems), **`19`** formal counterexample refutations (**`CE1–CE19`**), and **`3`** cleanly isolated non-kernel Stage-2 / open entries (`E2.1–E2.2`, `C1`, `H3_open`).
