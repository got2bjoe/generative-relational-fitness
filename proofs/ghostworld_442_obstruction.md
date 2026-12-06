# Phase F4 Result: 4-Setting Simultaneous 1-Ghostworld ($P^* \notin \mathcal{Q}_1$ & Exact Rational NRH Obstruction $W_{442} = -2/75$)

In plain English: In Phase E we showed that requiring *simultaneous* 1-copy twin shareability on 3 measurement settings collapses completely to classical physics (`I_3322 <= 0`), so any observer who only tests 3 settings at a time cannot tell the difference. At **4 measurement settings** ($m = 4$), nonlocality suddenly turns back on (`I_4422 = 1/4`). Phase F4 probes what this 4-setting box $P^*$ really is and whether simultaneous 4-setting Ghostworld still breaks No-Restriction composition when wired to a third party Charlie.

All claims below are certified **100% solver-free in pure Python standard-library `fractions.Fraction`** by [`experiments/verify_phase_f_certificates.py`](../experiments/verify_phase_f_certificates.py) against [`experiments/phase_f_gw1_certificates.json`](../experiments/phase_f_gw1_certificates.json), and cross-checked across `CLARABEL` and `SCS` in [`experiments/phase_f_ghostworld_442.py`](../experiments/phase_f_ghostworld_442.py).

---

## 1. Theorem F4.1 — Exact Algebraic Post-Almost-Quantum & Post-$\mathcal{Q}_1$ Proof + 3-Setting Blindness

Consider the exact marginal $P^*(a,b \mid x,y)$ of Phase E's Theorem E1.3 primal witness $Q^* \in \mathrm{GW}_1^{\text{sim},(4,4,2)}$:
- $P_A^*(0 \mid x) = 3/4$ for all $x \in \{0,1,2,3\}$;
- $P_B^*(0 \mid y) = 1/4$ for all $y \in \{0,1,2,3\}$;
- Joint table $P^*(0,0 \mid x,y)$ (`4 x 4`):
  $$\begin{pmatrix} 1/4 & 1/4 & 1/4 & 1/4 \\ 1/4 & 1/4 & 1/4 & 0 \\ 1/4 & 1/4 & 0 & 1/4 \\ 1/4 & 0 & 1/4 & 1/4 \end{pmatrix}.$$

**Theorem F4.1.**
1. **Zero-Solver Contradiction in Almost-Quantum ($\tilde{\mathcal{Q}}^{(4,4,2)}$) & Quantum ($\mathcal{Q}^{(4,4,2)}$):** $P^* \notin \tilde{\mathcal{Q}}^{(4,4,2)}$.
2. **NPA Level 1 ($\mathcal{Q}_1$) Violation:** Although $\max_{\mathcal{Q}_1} I_{4422} \approx 0.5385 > 1/4$ (so $I_{4422}$ alone cannot exclude $\mathcal{Q}_1$), $P^*$ itself lies outside $\mathcal{Q}_1^{(4,4,2)}$ ($\max \lambda_{\min}(G_1) \approx -0.005835 < 0$ across both `CLARABEL` and `SCS`, while $\max_{\tilde{\mathcal{Q}}} I_{4422} \approx 0.168008 < 1/4$).
3. **Complete 3-Setting Classical Blindness:** Every one of the `16` possible `(3,3,2)` sub-tables obtained by restricting Alice and Bob to any 3 of their 4 settings satisfies all CHSH and $I_{3322}$ inequalities ($I_{3322} \le 0$, i.e., lies in $\mathcal{L}^{(3,2)}$). Thus a higher-order non-quantum signature is completely invisible to all 3-setting sub-tests.

*Proof of (1) — Pure Exact Zero-Pattern Contradiction:*
Assume for contradiction that $P^*$ has an Almost-Quantum representation ($A_x, B_y$ commuting projectors on $|\psi\rangle$ with $\langle\psi|A_x B_y|\psi\rangle = P^*(0,0\mid x,y)$). From the entries above and $P^*(1,0 \mid x,y) = P_B^*(0\mid y) - P^*(0,0\mid x,y)$:
- Every pair $(y_1, y_2)$ with $0 \le y_1 < y_2 \le 3$ has an Alice input $x \in \{1,2,3\}$ separating $B_{y_1}|\psi\rangle$ and $B_{y_2}|\psi\rangle$ orthogonally (e.g. for $(2,3)$, $x=1$ gives $P^*(1,0\mid 1,2) = 0 \implies B_2|\psi\rangle \in \operatorname{ran} A_1$ while $P^*(0,0\mid 1,3) = 0 \implies B_3|\psi\rangle \in \ker A_1$; all 6 pairs checked cleanly in `verify_phase_f_certificates.py`).
- Thus the four vectors $\{B_y|\psi\rangle\}_{y=0}^3$ are pairwise orthogonal with $\sum_{y=0}^3 \|B_y|\psi\rangle\|^2 = 4 \cdot \frac{1}{4} = 1 = \||\psi\rangle\|^2$, forcing:
  $$|\psi\rangle = \sum_{y=0}^3 B_y|\psi\rangle.$$
- Finally, for $x = 0$, $P^*(1,0 \mid 0, y) = \frac{1}{4} - \frac{1}{4} = 0$ for all $y \in \{0,1,2,3\}$, so $A_0 B_y|\psi\rangle = B_y|\psi\rangle$ for every $y$. Summing gives $A_0|\psi\rangle = |\psi\rangle \implies P_A^*(0\mid 0) = 1 \neq 3/4$ — contradiction! $\square$

---

## 2. Theorem F4.2 — Exact Rational Tripartite NRH Obstruction ($W_{442}(P^{**}) = -2/75$)

Define the 4-setting NBF wiring pair on $(A, B)$:
1. $U_{0|0}(P) := \text{XOR}_{33}(P) = 1 - P_A(0\mid 3) - P_B(0\mid 3) + 2 P(0,0\mid 3,3) \in [0, 1]$,
2. $U_{0|1}(P) := \frac{1 - 4 I_{4422}(P)}{25}$.

Wiring $(U_{0|0}, U_{0|1})$ with Charlie ($z \in \{0,1\}$) via CHSH defines:
$$W_{442}(P) := V_{\text{CHSH}}(\text{XOR}_{33}, U_{0|1}; C_0, C_1).$$

**Theorem F4.2.**
1. **Exact Farkas Bounds on $\mathrm{GW}_1^{\text{sim},(4,4,2)}$:** Explicit rational Farkas duals $y_{\max}, y_{\min} \in \mathbb{Q}^{804}$ certify $-6 \le I_{4422}(P) \le 1/4$ for ALL $P \in \mathrm{GW}_1^{\text{sim},(4,4,2)}$ (`576/576` slacks $\ge 0$ in `Fraction` arithmetic), hence **$0 \le U_{0|1}(P) \le 1$** identically on $\mathrm{GW}_1^{\text{sim},(4,4,2)}$.
2. **Classical Tripartite Range:** Exhaustive check over all $2^{4+4+2} = 1{,}024$ deterministic vertices of $\mathcal{L}^{(3,(4,4,2),2)}$ confirms $W_{442}(P) \in [0, 1]$.
3. **Tripartite NRH Obstruction on $\mathrm{GW}_1^{\text{sim-AB},(3,(4,4,2),2)}$:** Let $\mathrm{GW}_1^{\text{sim-AB},(3,(4,4,2),2)}$ be the `2,560`-variable tripartite polytope (`4,184` equations) requiring simultaneous 1-copy twin extensions $Q_{AB}(a_0,a_1,b_0,b_1,c \mid x_0,x_1,y_0,y_1,z)$ on $(A,B)$ together with a matching 1-copy Charlie extension $Q_C(a,b,c_0,c_1 \mid x,y,z_0,z_1)$. Then `phase_f_gw1_certificates.json` exhibits an explicit rational behavior $(Q_{AB}^{**}, Q_C^{**}) \in \mathbb{Q}_{\ge 0}^{2560}$ (`652` nonzero rational weights) checked solver-free across all `4,184/4,184` exact equations attaining:
   $$W_{442}(P^{**}) = -\frac{2}{75} < 0.$$

### Prior-Art Audit & Scope Qualification
- **Prior art (Lang, Vértesi, & Navascués 2014, *J. Phys. A* 47, 424029; Pompili & Weilenmann Oct 2026, `arXiv:2610.06604`):** Lang et al. introduced the $k$-copy symmetric nonsignalling extension ("Ghostworld") hierarchy as a benchmark closed under wirings that separates nonlocality levels and violates $I_{4422}$ at higher settings ($m=4$ for 1-copy simultaneous). Our Theorems F4.1–F4.2 extend that hierarchy into **tripartite No-Restriction Hypothesis composition**, delivering: (i) an explicit exact-rational $P^* \in \mathrm{GW}_1^{\text{sim},(4,4,2)} \setminus \mathcal{Q}_1$ invisible to every 3-setting subset, and (ii) a solver-free rational certificate proving simultaneous-on-$(A,B)$ 1-Ghostworld violates `RCA-1` by $-2/75$.
- **Open scope note (full 6-party simultaneous $\mathrm{GW}_1^{\text{sim},(3,(4,4,4),2)}$):** Requiring *all three* parties simultaneously extended when $m_C = 2$ forces Charlie classical (Proposition 2.2 of Phase D). Whether full simultaneous 6-party `(4,4,4)` (where $m_C = 4$ avoids 2-input locality and Alice–Bob conditionals in $\mathrm{GW}_1^{\text{sim},(4,4,2)}$ retain `I_4422 = 1/4`) violates outer $V_{I_{4422}}$ or $V_{I_{3322}}$ remains an explicit well-posed open question not claimed as resolved here.
