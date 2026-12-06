# Phase A & Phase B Technical Research Report

**Project:** Generative Relational Fitness (GRF) — Quantum Foundations Verification Workbench  
**Date:** 6 December 2026  
**Scope:** Executable verification, exact rational certification, and adversarial testing of candidate non-Hilbert-space compositional axioms in the $(2,2,2,2)$ Bell scenario. Previously published manuscripts in `papers/` and `submissions/` were not modified.

---

## 1. Epistemic Classification

| Category | Items in This Report |
|---|---|
| **Established Theorems (Credited)** | Fine's theorem (1982); Tsirelson's bound (1980); Popescu–Rohrlich boxes (1994); nonsignalling shareability collapse (Terhal–Doherty–Spedalieri 2003; Barrett–Kent–Pironio 2006); NPA hierarchy (Navascués–Pironio–Acín 2008); Information Causality (Pawłowski et al. 2009); Local Orthogonality $\text{LO}^2$ (Fritz et al. 2013); Almost-Quantum $\tilde{\mathcal{Q}} \supsetneq \mathcal{Q}$ (Navascués et al. 2015); Almost-Quantum violation of the No-Restriction Hypothesis (Sainz et al. 2018). |
| **Independently Verified Exact Certificates** | 16 symbolic marginal identities for E4a (`sympy`); 10-pair (5-event) & 45-pair (10-event) $\text{LO}^2$ cliques (`sympy`); full 256-vertex $\text{LO}^2$ MILP optima; cross-solver (`CLARABEL` vs. `SCS`) agreement (`< 2e-8`); solver-free exact rational primal ($\tilde{\mathcal{Q}}$) and dual ($\mathcal{Q}_2$) $LDL^\top$ certificates (`verify_aq_certificate.py`); 96 symbolic checks for E4d-1 & 16 for E4d-2 (`sympy`). |
| **Computational Observations** | $P_{\text{cert}} \in \tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$ passes all 256-vertex $\text{LO}^2$ cliques (`1.0000`) and standard $(2,2,2,2)$ Information Causality ($U_{\text{IC}} \approx 0.8410 \le 1$, $I_1 \approx 0.6774 \le 1$), while violating the certified $\mathcal{Q}_2$ dual witness $\Phi(P_{\text{cert}}) \approx -0.002756 < 0$. |
| **Disproved GRF Candidates** | **E1**, **E4a**, **E4b** (full $\text{LO}^2$), **E4c** ($\mathcal{Q}^{1+AB}$), **E4d-1**, **E4d-2**, and standalone $(2,2,2,2)$ van Dam **E4e** as complete selectors of $\mathcal{Q}$. |
| **Open Conjecture** | Whether a pregeometric GRF principle of **reflexive dual-cone admissibility** (where allowed relational contexts and allowed contextual evaluations constrain each other without external restriction, echoing Sainz et al. 2018) can be formulated without presupposing Hilbert space. |

---

## 2. Phase A Findings: Rigorous Certification

1. **Full 256-Vertex $\text{LO}^2$ vs. Single 5-Event Clique:**  
   In [`experiments/grf_workbench.py`](../experiments/grf_workbench.py), exact HiGHS MILP over the full 256-vertex two-copy orthogonality graph distinguishes:
   - The 5-event PR-support clique ($v_{\text{crit}}^{(5)} = \frac{4\sqrt{5}}{5} - 1 \approx 0.7889$, passed by $v=0.75$ at $\frac{245}{256}$), from
   - A 10-event clique with formula $\frac{5 + 2v + 3v^2}{8}$ and $v_{\text{crit}}^{\text{full}} = \frac{\sqrt{10}-1}{3} \approx 0.7208$ (which rejects $v=0.75$ at $\frac{131}{128} = 1.0234$).
   - Crucially, **$v = 0.715$ ($\text{CHSH} = 2.86 > 2\sqrt{2}$) passes every clique in the entire 256-vertex $\text{LO}^2$ graph** (`lo2_full_256_max = 1.0000`), demonstrating rigorously that full $\text{LO}^2$ cannot select $\mathcal{Q}$ (or even $\mathcal{Q}_1$).

2. **Solver-Free Exact Rational Proof of $P_{\text{cert}} \in \tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$:**  
   Using the Collins–Gisin witness $\vec{c} = [-8,-3,-4,-1,4,8,7,-4]$, `CLARABEL` and `SCS` agree within `1.30e-8` across $\mathcal{Q}_1, \tilde{\mathcal{Q}}, \mathcal{Q}_2$. [`experiments/verify_aq_certificate.py`](../experiments/verify_aq_certificate.py) independently verifies [`experiments/aq_exact_certificate.json`](../experiments/aq_exact_certificate.json) using **only Python stdlib + SymPy exact rationals**:
   - Primal $\Gamma^{(1+AB)}(y_{\text{cert}})$: $9/9$ exact $LDL^\top$ pivots $> 0$, $16/16$ probabilities $> 0$, exact nonsignalling $= 0$, $L_{\text{cert}} \approx 0.0405268966$.
   - Dual $(Z_{\text{cert}}, \lambda_{\text{cert}})$ for $\mathcal{Q}_2$: $13/13$ exact $LDL^\top$ pivots $> 0$, $\lambda_{\text{cert}} \ge 0$, $30/30$ dual equality residuals $= 0$ identically, $U_{\text{cert}} \approx 0.0377710074$.
   - Exact rational separation: $L_{\text{cert}} - U_{\text{cert}} \approx 0.0027558892 > 0$.

---

## 3. Phase B Findings: Compositional Candidates Beyond $\tilde{\mathcal{Q}}$

### 3.1 Two-Sided Sequential-Update Obstruction (E4d-1 & E4d-2)
Full proofs in [`proofs/sequential_composition_obstruction.md`](../proofs/sequential_composition_obstruction.md):
- **E4d-1 (Repeatable time-ordered nonsignalling update):** Disproved. Incompatible-switch depolarization $S(a_1,a_2,b \mid x_1,x_2,y)$ satisfies all normalization, first-step marginal recovery, repeatability, and nonsignalling axioms for **every** $P \in \mathcal{NS}$.
- **E4d-2 (Order-independent / swap-symmetric sequential update):** Disproved. Requiring $S(a_0,a_1,b \mid 0,1,y) = S(a_1,a_0,b \mid 1,0,y)$ permits conditional gluing into a Fine joint distribution, collapsing to $\mathcal{L}$ ($|S| \le 2$).

### 3.2 Information Causality vs. Full $\text{LO}^2$ and $P_{\text{cert}}$ (E4e)
Maximized over all 128 relabeling and party-swap symmetries in [`experiments/phase_b_composition.py`](../experiments/phase_b_composition.py):

| Behavior | Full $\text{LO}^2$ Max | $U_{\text{IC}}$ Max (128) | $I_1^{\text{full}}$ (bits) | $\Phi(P) = U_{\text{cert}} - W(P)$ |
|---|---:|---:|---:|---:|
| `white_noise_v0` | `1.0000` | `0.0000` | `0.0000` | `+4.287771` |
| `classical_chsh_boundary_v0.5` | `1.0000` | `0.5000` | `0.3774` | `+1.412771` |
| `quantum_tsirelson_v1_sqrt2` | `1.0000` | `1.0000` | `0.7982` | `+0.221907` |
| `almost_quantum_exact_cert` ($P_{\text{cert}}$) | `1.0000` | `0.8410` | `0.6774` | **`-0.002756`** |
| `isotropic_full_lo2_gap_v0.715` | `1.0000` | **`1.0225`** | `0.8185` | `+0.176521` |
| `isotropic_5event_only_v0.75` | `1.0234` | `1.1250` | `0.9129` | `-0.024729` |
| `isotropic_postquantum_v0.8` | `1.0650` | `1.2800` | `1.0620` | `-0.312229` |
| `pr_box_v1.0` | `1.2500` | `2.0000` | `2.0000` | `-1.462229` |

**Result:** Standard $(2,2,2,2)$ Information Causality ($U_{\text{IC}} \le 1$) is strictly stronger than full $\text{LO}^2$ on isotropic noise (eliminating $v=0.715$ where full $\text{LO}^2$ passed), yet **still fails to reject $P_{\text{cert}}$**. (Whether zero-error / multi-copy IC protocols violate $\tilde{\mathcal{Q}}$ in higher scenarios remains an active literature topic; in this bipartite $(2,2,2,2)$ protocol $P_{\text{cert}}$ passes.)

### 3.3 Dual-Cone / No-Restriction Hypothesis Mechanism (E4f)
Sainz, Guryanova, Acín, & Navascués (2018, *Physical Review Letters* 120, 200402, `https://doi.org/10.1103/PhysRevLett.120.200402`) proved that the almost-quantum set $\tilde{\mathcal{Q}}$ violates the GPT **No-Restriction Hypothesis (NRH)**: no GPT realizing all of $\tilde{\mathcal{Q}}$ can treat every mathematically valid positive evaluation functional as physically admissible. In our bipartite workbench, the certified dual hyperplane $\Phi(P) = U_{\text{cert}} - W(P) \ge 0$ acts as an explicit witness of this boundary: every quantum (and $\mathcal{Q}_2$) behavior satisfies $\Phi(P) \ge 0$, while $P_{\text{cert}}$ violates it ($\Phi(P_{\text{cert}}) \approx -0.002756 < 0$).

---

## 4. Next Open Research Direction
The GRF framework emphasizes **reflexive fitting**—relations that remain coherent not only in one fixed snapshot, but when the conditions of evaluation and composition themselves participate in the system. Phases A–B show that static coherence, independent extension (E1), shareability (E4a), two-copy local orthogonality (E4b), NPA-$1+AB$ (E4c), time-ordered or order-independent sequential box updates (E4d-1/E4d-2), and standard van Dam IC (E4e) all either collapse to $\mathcal{L}$ or fail to isolate $\mathcal{Q}$ from $\tilde{\mathcal{Q}}$. The clearest surviving non-Hilbert-space avenue is **E4f**: formulating a compositional **dual-cone / no-restriction admissibility axiom** and testing it in tripartite or GPT-channel models where Sainz et al.'s obstruction bites directly.

---

## 5. Verified References
- Bell, J. S. (1964). *Physics Physique Fizika*, 1, 195–200. `https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195`
- Fine, A. (1982). *Physical Review Letters*, 48, 291–295. `https://doi.org/10.1103/PhysRevLett.48.291`
- Tsirelson, B. S. (1980). *Letters in Mathematical Physics*, 4, 93–100. `https://doi.org/10.1007/BF00417500`
- Popescu, S., & Rohrlich, D. (1994). *Foundations of Physics*, 24, 379–385. `https://doi.org/10.1007/BF02058098`
- Barrett, J. (2007). *Physical Review A*, 75, 032304. `https://doi.org/10.1103/PhysRevA.75.032304`
- Navascués, M., Pironio, S., & Acín, A. (2008). *New Journal of Physics*, 10, 073013. `https://doi.org/10.1088/1367-2630/10/7/073013`
- Pawłowski, M., et al. (2009). *Nature*, 461, 1101–1104. `https://doi.org/10.1038/nature08400`
- Fritz, T., et al. (2013). *Nature Communications*, 4, 2263. `https://doi.org/10.1038/ncomms3263`
- Navascués, M., Guryanova, Y., Hoban, M. J., & Acín, A. (2015). *Nature Communications*, 6, 6288. `https://doi.org/10.1038/ncomms7288`
- Sainz, A. B., Guryanova, Y., Acín, A., & Navascués, M. (2018). Almost-Quantum Correlations Violate the No-Restriction Hypothesis. *Physical Review Letters*, 120, 200402. `https://doi.org/10.1103/PhysRevLett.120.200402`
