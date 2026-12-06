# Phase D Technical Report & Prior-Art Audit: Recursive Compositional Admissibility (RCA)

**Date:** 2026-12-06  
**Preserved Milestones:** Phase A/B/C exact certificates (`aq_exact_certificate.json`, `aq_ic_certificate.json`), manuscripts (`papers/`), and submitted packages (`submissions/`) remain **100% unmodified**.  
**Verification Scripts:** [`experiments/phase_d_ghostworld_nrh.py`](../experiments/phase_d_ghostworld_nrh.py), [`experiments/verify_gw1_nrh_certificate.py`](../experiments/verify_gw1_nrh_certificate.py) (pure Python stdlib `fractions` only), and [`experiments/phase_d_adversarial_models.py`](../experiments/phase_d_adversarial_models.py).

---

## Executive Summary (Plain English + Verdict on Success Criteria)

Phase D asked a direct, no-compromise question: **can Generative Relational Fitness (GRF) provide an independently stated mathematical principle ("Recursive Compositional Admissibility", RCA) that either recovers quantum theory's distinctive constraints or makes a new testable prediction—without sneaking Hilbert spaces in through the back door?**

Our investigation yields **two rigorous mathematical results** and **one decisive structural limitation**:

1. **Original Result (Secondary + Positive Structural Obstruction): Exact Rational Ghostworld $\mathrm{GW}_1^{\text{marg}}$ NRH Violation (`W = -1/10`).**  
   In October 2026, Pompili & Weilenmann (`arXiv:2610.06604`) showed that 1-Ghostworld ($\mathrm{GW}_1$) contains post-quantum correlations that satisfy Information Causality forever. Using an **exact rational Farkas-dual + primal certificate** verified 100% solver-free with Python standard-library `fractions.Fraction`, we prove **Theorem D3.1**: the marginal 1-copy shareable tripartite extension $\mathrm{GW}_1^{\text{marg},(3,(3,3,2),2)}$ **violates compositional NRH (RCA-1) by $-1/10$** (compared to $-0.0033$ for Almost-Quantum $\tilde{\mathcal{Q}}$). Thus **RCA-1 eliminates $\mathrm{GW}_1^{\text{marg}}$ where Information Causality fails** (while leaving simultaneous $m_C \ge 3$ $\mathrm{GW}_1^{\text{sim}}$ explicitly open).
2. **Rigorous Negative Proof on Static Duality (Task D1):**  
   Static bipolarity ($(C^*)^* = C$) is **mathematically vacuous** across every closed convex cone, including Boxworld's PR-box tensor product $C_\square \otimes_{\max} C_\square$. Even single-system strong self-duality fails algebraically on Boxworld's square cone $C_\square$ (Theorem D1.2, 4-line proof from $r_0+r_2=r_1+r_3$) and holds in Real Quantum Theory (which is then killed by an explicit $\sigma_y \otimes \sigma_y$ local-tomography counterexample).
3. **Honest Prior-Art Verdict on Recovering $\mathbb{C}$-QT (Tasks D2 & D5):**  
   Together, axioms **RCA-1 through RCA-5** filter out **all** non-quantum adversarial models tested—Classical ($\mathcal{L}$), Boxworld ($\mathcal{NS}$), Real QT ($\mathbb{R}$-QT), Almost-Quantum ($\tilde{\mathcal{Q}}$), and marginal Ghostworld ($\mathrm{GW}_1^{\text{marg}}$)—leaving Complex Quantum Theory ($\mathbb{C}$-QT) as the sole survivor in our 6-model benchmark suite. **However, we must state honestly:** isolating $\mathbb{C}$-QT requires *all five* structural GPT axioms together (compositional NRH + reversible entangling dynamics + strong self-duality + local tomography + pure-state transitivity), and those combined axioms coincide with established GPT reconstruction theorems (Masanes & Müller 2011; Chiribella, D'Ariano, & Perinotti 2011; Barnum, Müller, & Ududec 2014). GRF has **not** discovered a brand-new single axiom that replaces them or predicts experimental deviations from standard quantum mechanics.

---

## 1. Strict Epistemic Classification (Task D5)

| Category | Item | Exact Evidence & Location |
|---|---|---|
| **1. New Mathematical Theorems / Original Certified Results** | **Theorem D3.1 ($\mathrm{GW}_1^{\text{marg}}$ violates NRH by $-1/10$):** First explicit exact-rational Farkas-dual + primal proof that marginal tripartite 1-Ghostworld violates NBF composition (`I3322 in [-3, 1/3]`, `W(P*) = -1/10 < 0` across 3,630 exact equalities) | [`proofs/ghostworld_nrh_obstruction.md`](../proofs/ghostworld_nrh_obstruction.md), [`experiments/gw1_nrh_certificate.json`](../experiments/gw1_nrh_certificate.json), [`experiments/verify_gw1_nrh_certificate.py`](../experiments/verify_gw1_nrh_certificate.py) (pure stdlib `fractions`) |
| | **Phase C Certified Intersection ($P_{\text{AQ-IC}}$, preserved):** Exact + 30-digit interval proof of $(\tilde{\mathcal{Q}}^{(2,2,2,2)} \setminus \mathcal{Q}_2^{(2,2,2,2)}) \cap \mathrm{IC}_\infty^{A \to B}$ | [`experiments/verify_aq_ic_certificate.py`](../experiments/verify_aq_ic_certificate.py) |
| **2. Established Theorems Independently Derived / Reproduced** | **Theorem D1.1 (Vacuity of Static Bipolarity):** $(C^*)^* = C$ holds identically for all cones incl. $C_\square \otimes_{\max} C_\square$ | Fenchel–Minkowski bipolarity; [`proofs/static_duality_limits.md`](../proofs/static_duality_limits.md) |
| | **Theorem D1.2 (Non-Strong Self-Duality of $C_\square$):** Elementary 4-line nullspace/distance proof via $r_0+r_2=r_1+r_3$ | Barker & Foran (1976); [`experiments/phase_d_adversarial_models.py`](../experiments/phase_d_adversarial_models.py) |
| | **Theorem D3.2 (Boxworld Entangling Impossibility):** Facet degrees `12` vs `8` ($24$ rays $\neq 16$ facets) block reversible PR-box generation | Gross, Müller, Colbeck, & Dahlsten (2010); [`phase_d_adversarial_models.py`](../experiments/phase_d_adversarial_models.py) |
| | **Real QT Local-Tomography Failure:** Explicit $\rho_\pm = \frac{1}{4}(I_4 \pm \frac{1}{2}(i\sigma_y)\otimes(i\sigma_y))$ matches on all 9 local basis products | Hardy (2001); [`phase_d_adversarial_models.py`](../experiments/phase_d_adversarial_models.py) |
| | **$\tilde{\mathcal{Q}}$ Tripartite NRH Obstruction & 2026 IC Results:** Reproduced cross-solver & symbolically | Sainz et al. (2018); Das Bhowmik & Banik (2026); Pompili & Weilenmann (2026) |
| **3. Numerical Evidence** | 6-model adversarial check summary; CNOT purity `0.50`, CHSH `2.828427` | [`experiments/phase_d_adversarial_results.json`](../experiments/phase_d_adversarial_results.json) |
| **4. Unproved Conjectures & Honest Open Problems** | **(a) Simultaneous 3-setting Ghostworld:** Does $\mathrm{GW}_1^{\text{sim},(3,(3,3,3),2)}$ (where $m_C=3$ avoids 2-input locality of Prop. 1 of `2610.06604`) obey or violate tripartite NRH? **(b) Bidirectional $(2,2,2,2)$ $\mathrm{AQ} \cap \mathrm{IC}_\infty$:** Does any point in $\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$ satisfy two-way KL contractivity? **(c) Spin factors vs RCA:** Complete Jordan classification requires formalizing associativity/spectrality beyond 2-party checks | [`proofs/ghostworld_nrh_obstruction.md`](../proofs/ghostworld_nrh_obstruction.md) §2.2; [`docs/NOVELTY_AUDIT_IC_2026.md`](NOVELTY_AUDIT_IC_2026.md) |
| **5. Metaphysical Interpretation (Non-Axiomatic)** | GRF mapping of *Sophia* (reciprocal fit), *Logos* (local articulation), and *Zoe* (reversible becoming) | [`axioms/rca_axioms.md`](../axioms/rca_axioms.md) §3 (explicitly separated from deductive axioms) |

---

## 2. Detailed Prior-Art Audit (Task D5)

To guard against reinvention or overclaiming, every component of **RCA-1 – RCA-5** maps explicitly to established mathematical literature:

1. **Generalized Probabilistic Theories & Quantum Reconstructions:**
   - **Hardy (2001, `quant-ph/0101012`), Masanes & Müller (2011, *NJP* 13, 063001), Barnum, Müller, & Ududec (2014, *NJP* 16, 123029):** Proved that local tomography (our RCA-4) + continuous pure-state reversibility (RCA-5) + strong self-duality / spectrality (RCA-3) + composite interaction (RCA-2) uniquely select complex Hilbert-space quantum mechanics. Phase D does **not** claim a shorter proof; rather, RCA translates those operational requirements into GRF relational terminology and maps where weaker fragments fail.
   - **Chiribella, D'Ariano, & Perinotti (2010/2011, *PRA* 81 / 84):** Named the No-Restriction Hypothesis (`RCA-1`) and derived quantum theory using Purification (which avoids needing local tomography vs. strong self-duality directly in their axiom set, though standard $\mathbb{C}$-QT satisfies both).
   - **Sainz, Guryanova, Acín, & Navascués (2018, *PRL* 120, 200402) & Plávala (2023, *Phys. Rep.* 1033):** Proved Almost-Quantum correlations violate compositional NRH in tripartite wiring scenarios (`RCA-1`). Our **Theorem D3.1** extends this line of attack to Lang–Vértesi–Navascués / Pompili–Weilenmann's marginal 1-Ghostworld $\mathrm{GW}_1^{\text{marg}}$.
   - **Aubrun, Lami, Palazuelos, & Plávala (2021, *PRL* 128 / `2109.04446`):** Proved that for all non-classical theories, $\otimes_{\min} \neq \otimes_{\max}$ (*entangleability*), explaining why `RCA-1` + `RCA-3` allows classical simplices until `RCA-2` rules out $\otimes_{\min} = \otimes_{\max}$ triviality.
2. **Convex Geometry:**
   - **Fenchel–Moreau & Minkowski–Weyl duality:** Establishes `Theorem D1.1` ($(C^*)^* = C$).
   - **Koecher (1957)–Vinberg (1960) & Barker–Foran (1976):** Classifies homogeneous self-dual cones into symmetric cones (Euclidean Jordan algebras: $\operatorname{Sym}_+(\mathbb{R}^d)$, $\operatorname{Herm}_+(\mathbb{C}^d)$, $\operatorname{Herm}_+(\mathbb{H}^d)$, Lorentz cones $L_n$, and $3\times 3$ octonionic $\mathcal{O}_3$), and proves regular polygons with even $2k \ge 4$ sides (including $C_\square$) are not self-dual under any inner product.
3. **Categorical Probability & Contextuality:**
   - **Abramsky & Brandenburger (2011), Fine (1982):** Showed that non-contextual/global joint distributions correspond strictly to the classical local polytope $\mathcal{L}$, mirrored in Phase A's `E4a` and Phase B's `E4d-2` disproofs.
   - **Fritz, Fritz–Perrone / Markov Categories:** Categorical probability models classical stochastic maps via copy/delete comonoids; non-broadcastability / no-cloning separates quantum/GPT monoidal categories from Markov categories (corresponding to `RCA-2`).
4. **2026 Information Causality Literature:**
   - **Gachechiladze & Miklin (`2609.10508`), Pompili & Weilenmann (`2610.06604`), Das Bhowmik & Banik (`2610.41444`):** Established $\mathrm{IC}$ and $\tilde{\mathcal{Q}}$ are incomparable strict supersets of $\mathcal{Q}$. Phase D shows why **NRH composition (RCA-1) + Strong Self-Duality (RCA-3)** cleanly exclude both $\tilde{\mathcal{Q}}$ and marginal $\mathrm{GW}_1^{\text{marg}}$, whereas IC alone could not.

---

## 3. Experimental Falsifiability Assessment (Task D5 Requirement)

Does RCA predict any **deviation from standard complex quantum theory**?
- **No.** Because $\mathbb{C}$-QT satisfies every axiom **RCA-1 through RCA-5**, and together they select $\mathbb{C}$-QT within the finite-dimensional locally tomographic GPT class, **RCA predicts exact agreement with quantum mechanics** in all Bell, contextuality, and tomographic experiments.
- Accordingly, **no spurious experimental deviation or speculative laboratory protocol is fabricated here.** What RCA provides falsifiably at the *foundational model* level is an exact mathematical filter: any future post-quantum theory satisfying RCA-1 must avoid the exact rational tripartite NBF obstruction of Theorem D3.1 (`W = -1/10`) and Sainz et al. (2018), and any theory violating any single axiom (e.g., $\mathbb{R}$-QT failing RCA-4 via holistic $\sigma_y \otimes \sigma_y$ tomography, or Boxworld failing RCA-2/RCA-3) is cleanly separated by executable counterexamples.
