# Recursive Compositional Obstructions in Ghostworld Extensions

**Author:** Joseph Michael Garrity (Independent Scholar, ORCID: `0009-0001-7569-1964`)  
**Status:** Working mathematical research manuscript — **not peer-reviewed, not submitted for publication**.  
**Rights:** All Rights Reserved (`papers/` manuscript scope; see `LICENSE_PENDING.md`).

---

## Abstract

We determine exact rational boundaries for tripartite No-Restriction Hypothesis (NRH) composition across one-copy symmetric nonsignalling extensions ("1-Ghostworld", $\mathrm{GW}_1$) using pure solver-free rational certificates. While Pompili & Weilenmann (2026) established that bipartite $\mathrm{GW}_1^{(3,2)}$ contains post-quantum correlations complying forever with Information Causality, we prove that marginal tripartite $\mathrm{GW}_1^{\text{marg},(3,(3,3,2),2)}$ violates tripartite NRH composition by exact value $W = -1/10 < 0$ (Theorem D3.1). By contrast, requiring simultaneous bipartite shareability collapses $\mathrm{GW}_1^{\text{sim},(3,3,2)} = \mathcal{L}^{(3,2)}$ identically via a 5-term rational Farkas dual (Theorem E1.1), while coupled tripartite $\mathrm{GW}_1^{\text{cond-C}}$ and fully simultaneous $\mathrm{GW}_1^{\text{sim}}$ close analytically against all one-wing-valid outer bipartite normalized functionals for arbitrary $m_C \ge 2$ (Theorems E1.2, G3.1). At $m = 4$ inputs per party, nonlocality turns back on ($I_{4422}(P^*) = 1/4$, Theorem E1.3), and simultaneous-AB tripartite composition $\mathrm{GW}_1^{\text{sim-AB},(3,(4,4,2),2)}$ again violates NRH by exact $W_{442}(P^{**}) = -2/75 < 0$ (Theorem F4.2). Every certificate is checked 100% solver-free in Python standard-library `fractions.Fraction`.

---

## 1. Taxonomy of Multipartite 1-Ghostworld Extensions

Let $P(a,b,c \mid x,y,z)$ denote a tripartite nonsignalling behavior with binary outcomes. Three distinct one-copy shareable polytopes arise:
1. **Marginal 1-Ghostworld ($\mathrm{GW}_1^{\text{marg}}$):** Independent one-copy wing extensions $Q_A(a_0,a_1,b,c)$, $Q_B(a,b_0,b_1,c)$, $Q_C(a,b,c_0,c_1)$ matching $P$.
2. **Simultaneous-AB / Marginal-C ($\mathrm{GW}_1^{\text{sim-AB}}$):** Joint simultaneous $(A_0, A_1, B_0, B_1, C)$ extension $Q_{AB}$ coupled with matching $Q_C$.
3. **Fully Simultaneous ($\mathrm{GW}_1^{\text{sim}}$):** A single 6-party symmetric nonsignalling extension $Q(a_0,a_1,b_0,b_1,c_0,c_1 \mid x_0,x_1,y_0,y_1,z_0,z_1)$.

Diagonal identical-setting blocks $(x,x)$ are redundant under single-twin no-signalling via the copy-diagonal assignment $Q(\dots,a_0,a_1,\dots\mid \dots,x,x,\dots) = \delta_{a_0,a_1}\sum_{a'_1} Q(\dots,a_0,a'_1,\dots\mid \dots,x,x',\dots)$, verified numerically to $0.00\times 10^0$ (`441` vs `144` vars bipartite; `9,261` vs `1,728` vars tripartite).

---

## 2. Main Theorems & Complete Proofs

### Theorem 1 (Exact Rational $\mathrm{GW}_1^{\text{marg},(3,(3,3,2),2)}$ NRH Violation)
1. For all $P \in \mathrm{GW}_1^{(3,2)}$, $-3 \le I_{3322}(P) \le 1/3$ (468 exact Farkas dual slacks $\ge 0$), so $U_{0|1}(P) := \frac{1 - 3 I_{3322}(P)}{10} \in [0, 1]$ is an exact valid normalized bipartite functional (NBF).
2. Over all $256$ classical vertices of $\mathcal{L}^{(3,(3,3,2),2)}$, $W(P) := V_{\text{CHSH}}(\text{XOR}_{22}, U_{0|1}; C_0, C_1) \in [0, 1]$.
3. There exists $P^* \in \mathrm{GW}_1^{\text{marg},(3,(3,3,2),2)}$ satisfying all `3,630` linear equations identically in $\mathbb{Q}$ with $W(P^*) = -1/10 < 0$.

*Proof Sketch.* Explicit sparse Farkas dual vectors (`112` and `76` nonzeros) and rational primal $(P^*, Q_A^*, Q_B^*, Q_C^*)$ (denominators dividing `16`) are verified exact in `experiments/verify_gw1_nrh_certificate.py`. $\square$

### Theorem 2 (Exact Collapse at `m = 3` and Nonlocality Onset at `m = 4` for $\mathrm{GW}_1^{\text{sim}}$)
1. **($m = 3$ Collapse):** $\mathrm{GW}_1^{\text{sim},(3,3,2)} = \mathcal{L}^{(3,2)}$. By Fine (1982) every $2\times 2$ subset obeys CHSH $\le 2$; an explicit 5-term rational Farkas dual proves $I_{3322} \le 0$ (`144/144` slacks $\ge 0$, $b^\top y = 0$); invariance under the `4,608`-element Bell group covers all `684` facets of $\mathcal{L}^{(3,2)}$ (Śliwa 2003; Collins–Gisin 2004).
2. **($m = 4$ Onset):** There exists $Q^* \in \mathrm{GW}_1^{\text{sim},(4,4,2)}$ (`141` nonzeros, `804/804` exact equalities $= 0$) attaining $I_{4422}(P^*) = 1/4 > 0$ (`local max = 0` across `256` vertices).

### Theorem 3 (Exact Rational $\mathrm{GW}_1^{\text{sim-AB},(3,(4,4,2),2)}$ NRH Violation)
On $\mathrm{GW}_1^{\text{sim},(4,4,2)}$, explicit Farkas duals certify $-6 \le I_{4422} \le 1/4$ (`576/576` slacks $\ge 0$), making $U_{0|1}^{(4422)}(P) = \frac{1 - 4 I_{4422}(P)}{25} \in [0, 1]$ exact. All `1,024` classical tripartite vertices satisfy $W_{442}(P) := V_{\text{CHSH}}(\text{XOR}_{33}, U_{0|1}^{(4422)}; C_0, C_1) \in [0, 1]$, yet an explicit `652`-nonzero rational primal $(Q_{AB}^{**}, Q_C^{**}) \in \mathbb{Q}_{\ge 0}^{2560}$ satisfies all `4,184/4,184` equations identically in $\mathbb{Q}$ and achieves $W_{442}(P^{**}) = -2/75 < 0$.

### Theorem 4 (Analytic One-Wing Closure for Fully Simultaneous $\mathrm{GW}_1^{\text{sim}}$)
For any $(m_A, m_B, m_C)$ and any homogeneous linear NBF $\{U_{\alpha|\xi}\}$ valid on $\mathrm{GW}_1^{\text{sim},(m_A,m_B,2)}$, conditioning $Q \in \mathrm{GW}_1^{\text{sim},(3,(m_A,m_B,m_C),2)}$ on Charlie's twins $(c_0,c_1,z_0,z_1)$ preserves single-twin NS and non-negativity, producing a valid Charlie-wing extension $\tilde{Q}_C \in \mathrm{GW}_1^{C\text{-only}}$ and closing all one-wing-valid outer bipartite NBFs (verified numerically on `(4,4,3)` and bounded probes on `(4,4,4)`).

---

## 3. Reproduction Instructions (Pure Standard Library)

```bash
python3 experiments/verify_gw1_nrh_certificate.py
python3 experiments/verify_phase_e_certificates.py
python3 experiments/verify_phase_f_certificates.py
```

---

## 4. Limitations & Independent Prior-Art Audit

- **Limitations:** Theorem 4 closes only outer NBFs valid on one-wing $\mathrm{GW}_1^{C\text{-only}}$; general multi-party wirings outside one-wing bipartite outer functionals remain open. Recursive exclusions in Ghostworld do not prove convergence to quantum mechanics $\mathcal{Q}$.
- **Prior Art:** Lang, Vértesi, & Navascués (2014, *J. Phys. A* 47, 424029) introduced $k$-copy Ghostworld shareability hierarchies; Sainz et al. (2018, *PRL* 120, 200402) established tripartite NRH obstructions for Almost-Quantum; Pompili & Weilenmann (Oct 2026, `arXiv:2610.06604`) connected $\mathrm{GW}_1$ to Information Causality; Śliwa (2003) and Collins & Gisin (2004) classified `(3,3,2)` and `I_4422` facets. Our original contributions are the exact rational NRH obstructions (`W = -1/10` and `W_{442} = -2/75`), exact `(3,3,2)` simultaneous collapse certificate, and Theorem 4 analytic closure.
