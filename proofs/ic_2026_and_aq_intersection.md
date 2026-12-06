# October 2026 Information Causality Breakthroughs & Certified $(\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2) \cap \mathrm{IC}_\infty^{A \to B}$ Intersection

This note summarizes our verified reproductions of two October 2026 Information Causality (IC) preprints and presents the exact + interval-certified Phase C intersection result produced by [`experiments/phase_c_ic_2026.py`](../experiments/phase_c_ic_2026.py) and checked solver-free by [`experiments/verify_aq_ic_certificate.py`](../experiments/verify_aq_ic_certificate.py).

In plain English: two new 2026 papers prove that the Almost-Quantum set ($\tilde{\mathcal{Q}}$) and the set obeying Information Causality ($\mathrm{IC}_\infty$) cut across each other rather than one nesting inside the other. Some Almost-Quantum boxes break Information Causality when many settings are available, while some non-Almost-Quantum boxes pass Information Causality forever. Below, we show something even sharper inside the simplest 2-setting Bell table: we construct an explicit rational box $P_{\text{AQ-IC}}$ that is **definitely not quantum**, **definitely Almost-Quantum**, and **certified to obey one-way Information Causality for all database sizes and multi-copy adaptive protocols**.

---

## 1. Reproduced Literature (October 2026)

### 1.1 Almost-Quantum Correlations Violate Information Causality (`arXiv:2610.41444`)
- **Citation:** Anandamay Das Bhowmik and Manik Banik (October 30, 2026), *"Almost-Quantum Correlations Violate Information Causality"*, [`arXiv:2610.41444`](https://arxiv.org/abs/2610.41444).
- **Mechanism (Zero-Error RABC):** Rather than biased-guess Random Access Codes (where IC constrains quadratic biases $E^2$), Das Bhowmik & Banik define the certificate box $\bm p^\star(a,b|x,y)$ for $N$ settings and binary outcomes with
  $$p^\star(0,0|x,y) = \frac{1}{17}\delta_{xy}, \qquad p_A^\star(0|x) = p_B^\star(0|y) = \frac{3}{17}.$$
  Every $(0,0)$ outcome certifies with certainty ($0$ error) that $x = y$, contributing mutual information *linear* in its probability $t_i$, while commuting quantum operators satisfy $\sum_x p(0,0|x,x) \le 1$ ($s \le 1/N$).
- **Verified reproductions (`phase_c_ic_2026.py`):**
  1. **Exact SymPy Appendix A realization ($N=3$, $\dim \mathcal{H} = 9$):** All Gram inner products ($\langle \psi, u_x \rangle = \|u_x\|^2 = \|v_x\|^2 = 3/17$, $\langle \psi, w_x \rangle = \|w_x\|^2 = \langle u_x, v_x \rangle = 1/17$, off-diagonal overlaps $= 0$) and explicit orthogonal projectors $A_{0|x}, B_{0|y}$ satisfy $A_{a|x} B_{b|y} |\psi\rangle = B_{b|y} A_{a|x} |\psi\rangle$ identically.
  2. **50-digit `mpmath` threshold check (Theorem 1 & Corollary 1):** In the $(k, N)$ Random-Access Block Certification protocol ($D = k N$ bits, $m = 1$ communicated bit), $\mathcal{I} \ge \frac{k}{17}[1 - (1 - 2^{-k})^N]$, crossing $1$ first at $k=18, N = 757{,}693$ ($D = 13{,}638{,}474$ bits):
     - $N = 757{,}692$: $\mathcal{I}_{\text{lb}} \approx 0.999999962 < 1$,
     - $N = 757{,}693$: $\mathcal{I}_{\text{lb}} \approx 1.000000186 > 1$,
     - For $N = k 2^k$, $\mathcal{I}_{\text{lb}} \ge \frac{k}{17}(1 - e^{-k}) \to \infty$ (verified at $k=20, 40, 100$: $1.176, 2.353, 5.882$), whereas every commuting-operator quantum box obeys $\mathcal{I}_{\text{RABC}} \le k 2^{-k} \le 1/2$.
- **Relation to Phase A's $P_{\text{cert}}$:** Because $P_{\text{cert}}$ lives in $(2,2,2,2)$ ($N = 2$ settings) with strictly positive interior probabilities ($\min p > 0.01$), it has no zero-error certificates and is untouched by the RABC family (which requires $N \ge 757{,}693$).

### 1.2 Information Causality Does Not Single Out the Quantum Set (`arXiv:2610.06604`)
- **Citation:** Marco Pompili and Mirjam Weilenmann (October 5, 2026), *"Information causality does not single out the set of quantum correlations"*, [`arXiv:2610.06604`](https://arxiv.org/abs/2610.06604).
- **Mechanism (Fixed-Input KL Contraction & Ghostworld Polytopes):** Using finite-$n$ Ghostworld GPTs ($\mathrm{GW}_n$) and a general strong data-processing inequality criterion (Theorem 1 & Theorem 2 of `arXiv:2610.06604`): for any nonsignalling behavior $P$ with $p_A(a|x) > 0$, define channels $W_{xy}(b|a) := p(a,b|x,y)/p_A(a|x)$ and fixed-input KL contraction coefficients
  $$\eta(W_{xy}, \bm p_{A|x}) := \sup_{\bm w:\, 0 < D_{\text{KL}}(\bm w \| \bm p_{A|x}) < \infty} \frac{D_{\text{KL}}(W_{xy}\bm w \| W_{xy}\bm p_{A|x})}{D_{\text{KL}}(\bm w \| \bm p_{A|x})}.$$
  If $\sum_y \eta(W_{xy}, \bm p_{A|x}) \le 1$ for every $x$, then **for every database length $n \ge 1$ and every adaptive multi-copy protocol using arbitrarily many copies of $P$ (even mixed with local boxes)**, IC holds: $P \in \mathrm{IC}_\infty$.
- **Verified reproductions (`phase_c_ic_2026.py`):**
  1. Exact symbolic convex decomposition $P_\lambda = (1 - \lambda) P_L + \lambda P_G$ ($q = (3+\lambda)/12$) and exact nonsignalling in $(2,3,2)$.
  2. Exact $Z$-channel critical root $1 - 4q + q^2 = 0 \implies \lambda_{\max} = 21 - 12\sqrt{3} \approx 0.2153903$.
  3. At $\lambda = 1/5$ ($q = 4/15$): analytic row sum $\frac{2\ln(11/15) + \ln(1/2)}{\ln(4/15)} \approx 0.993721 < 1$ (satisfying IC for all $n$ and copies), while our cross-solver $(2,3,2)$ Almost-Quantum SDP proves $P_{1/5} \notin \tilde{\mathcal{Q}}^{(3,2)}$ (`CLARABEL` and `SCS` max $\lambda_{\min}(\Gamma)$ slack $= -2.173920 \times 10^{-3} < 0$).

---

## 2. Original Phase C Result: Certified $(\tilde{\mathcal{Q}}^{(2,2,2,2)} \setminus \mathcal{Q}_2^{(2,2,2,2)}) \cap \mathrm{IC}_\infty^{(2,2,2,2),\,A \to B}$

### 2.1 Honest Audit of Raw $P_{\text{cert}}$
Before modifying anything, we screened Phase A's unmodified counterexample $P_{\text{cert}}$ against Pompili & Weilenmann's contraction criterion:
- $A \to B$ row sums: $[1.034484,\; 0.910349]$ ($\max > 1$),
- $B \to A$ row sums: $[1.018233,\; 0.903934]$ ($\max > 1$).

Therefore, while $P_{\text{cert}}$ passed the Phase B $(2,2,2,2)$ tests ($U_{\text{IC}} \approx 0.8410$, $I_1^{\text{full}} \approx 0.6774$), **it does not satisfy the Pompili–Weilenmann $\mathrm{IC}_\infty$ sufficient condition**. Passing limited bipartite checks never proved $P_{\text{cert}} \in \mathrm{IC}_\infty$.

### 2.2 Construction of $P_{\text{AQ-IC}}$
Consider the classical local face achieving the maximum local value $\max_{P \in \mathcal{L}} W(P) = 0$ of our integer witness $\vec{c} = [-8,-3,-4,-1,4,8,7,-4]$. Exactly two local deterministic vertices saturate $W = 0$: $D_{0,0;0,0}$ and $D_{0,1;1,0}$. Mixing $P_{\text{cert}}$ with weight $\varepsilon = \frac{8}{125} = 0.064$ toward their barycenter $P_{\text{bary}} = \frac{1}{2} D_{0,0;0,0} + \frac{1}{2} D_{0,1;1,0}$, and swapping Alice $\leftrightarrow$ Bob (since standard IC transmits from Alice to Bob), defines the exact rational behavior:
$$P_{\text{AQ-IC}} := \operatorname{swap}_{A \leftrightarrow B}\!\left(\frac{117}{125} P_{\text{cert}} + \frac{8}{125} P_{\text{bary}}\right).$$

**Proposition (Phase C).** *$P_{\text{AQ-IC}}$ satisfies:*
1. **$P_{\text{AQ-IC}} \in \tilde{\mathcal{Q}}^{(2,2,2,2)}$ (Almost-Quantum):** Exported as an exact rational $9 \times 9$ moment vector $y_{\text{AQ-IC}} \in \mathbb{Q}^{16}$ in [`experiments/aq_ic_certificate.json`](../experiments/aq_ic_certificate.json), verified solver-free by exact SymPy $LDL^\top$ (9/9 pivots strictly positive, $\min \approx 6.189 \times 10^{-5}$, all 16 probabilities $> 0$, exact nonsignalling $= 0$).
2. **$P_{\text{AQ-IC}} \notin \mathcal{Q}_2^{(2,2,2,2)} \supseteq \mathcal{Q}_c^{(2,2,2,2)}$ (Strictly Post-Quantum):** For the swapped witness $\vec{c}^{\,\text{swap}} = [-4,-1,-8,-3,4,7,8,-4]$, by $A \leftrightarrow B$ symmetry of $\mathcal{Q}_2$ and Phase A's unmodified exact rational dual certificate $(Z_{\text{cert}}, \lambda_{\text{cert}})$ (13/13 $LDL^\top$ pivots $> 0$, 30/30 dual equalities $== 0$):
   $$W^{\text{swap}}(P_{\text{AQ-IC}}) = \frac{117}{125} L_{\text{cert}} \approx 0.0379331752 > U_{\text{cert}} \approx 0.0377710074, \qquad \Delta_{\text{exact}} \approx +1.621678 \times 10^{-4} > 0.$$
3. **$P_{\text{AQ-IC}} \in \mathrm{IC}_\infty^{(2,2,2,2),\,A \to B}$ (Interval-Certified):** Certified via 30-digit `mpmath.iv` interval arithmetic in `verify_aq_ic_certificate.py`:
   $$\bar{\eta}(W_{00}, \bm p_{A|0}) + \bar{\eta}(W_{01}, \bm p_{A|0}) \le 0.99959554 < 1, \qquad \bar{\eta}(W_{10}, \bm p_{A|1}) + \bar{\eta}(W_{11}, \bm p_{A|1}) \le 0.90668528 < 1.$$
   By Theorem 1 and Theorem 2 of Pompili & Weilenmann (`arXiv:2610.06604`), $P_{\text{AQ-IC}}$ obeys Information Causality for every finite database length $n$ and every adaptive multi-copy Alice $\to$ Bob protocol.

### 2.3 Proof of the Interval-Certified Contraction Upper Bound
For a binary channel $W$ with $a := W(0|0)$, $b := W(0|1)$, reference $p_0 \in (0, 1)$, and $q_0 := a p_0 + b(1-p_0) \in (0, 1)$, define
$$f(w) := D_{\text{KL}}\big(a w + b(1-w) \,\|\, q_0\big), \qquad g(w) := D_{\text{KL}}(w \,\|\, p_0).$$
Both $f$ and $g$ are smooth, strictly convex, vanish with $f'(p_0) = g'(p_0) = 0$ at $p_0$, strictly decrease on $[0, p_0]$, and strictly increase on $[p_0, 1]$. Consequently:
- On any subinterval $[u, v] \subset [0, p_0 - h]$: $f(w) \le f(u)$ and $g(w) \ge g(v) > 0 \implies \sup_{w \in [u, v]} \frac{f(w)}{g(w)} \le \frac{f(u)}{g(v)}$.
- On any subinterval $[u, v] \subset [p_0 + h, 1]$: $f(w) \le f(v)$ and $g(w) \ge g(u) > 0 \implies \sup_{w \in [u, v]} \frac{f(w)}{g(w)} \le \frac{f(v)}{g(u)}$.
- On $[p_0 - h, p_0 + h]$: by Taylor's theorem with Lagrange remainder centered at $p_0$, $f(w) = \frac{(a-b)^2(w-p_0)^2}{2\zeta(1-\zeta)}$ and $g(w) = \frac{(w-p_0)^2}{2\xi(1-\xi)}$ for intermediate $\xi \in [p_0-h, p_0+h]$ and $\zeta$ between $a(p_0\pm h)+b(1-(p_0\pm h))$, yielding
  $$\sup_{w \in [p_0 - h, p_0 + h]} \frac{f(w)}{g(w)} \le (a - b)^2 \cdot \frac{\max_{\xi \in [p_0 - h, p_0 + h]} \xi(1-\xi)}{\min_{\zeta} \zeta(1-\zeta)}.$$
Evaluating all bounds in outward-rounded `mpmath.iv` intervals makes the resulting upper bound `< 1` mathematically rigorous against floating-point error.

---

## 3. Directional Scope Caveat & Updated Venn Picture

- **Directional scope caveat:** In the reverse communication direction ($B \to A$), $P_{\text{AQ-IC}}$ has interval upper bound `row0 = 1.01662154 > 1` (and `row1 = 0.91810177`). Thus `verify_aq_ic_certificate.py` certifies one-way Alice $\to$ Bob $\mathrm{IC}_\infty$, matching the directional formulation proven by Theorem 1 & Theorem 2 of `arXiv:2610.06604` (where Alice sends the classical message to Bob). Extending the scan in `grf_workbench` found zero symmetric $(2,2,2,2)$ witnesses with $\tilde{\mathcal{Q}} > \mathcal{Q}_2$ in our tested integer grid, leaving whether a point in $\tilde{\mathcal{Q}}^{(2,2,2,2)} \setminus \mathcal{Q}_2^{(2,2,2,2)}$ satisfies **both** $A \to B$ and $B \to A$ contractivity simultaneously as a crisp open computational problem.
- **Combined 2026 Hierarchy Picture:**
  1. `arXiv:2610.41444`: $\tilde{\mathcal{Q}} \not\subseteq \mathrm{IC}$ (asymptotic $N \ge 757{,}693$ RABC violation).
  2. `arXiv:2610.06604`: $\mathrm{IC}_\infty \not\subseteq \tilde{\mathcal{Q}}$ ($(3,2)$ Ghostworld $P_{1/5}$).
  3. **This Phase C certificate:** $(\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2) \cap \mathrm{IC}_\infty^{A \to B} \neq \emptyset$ already in $(2,2,2,2)$!

Therefore, **Information Causality neither contains $\tilde{\mathcal{Q}}$ nor is contained in $\tilde{\mathcal{Q}}$, and even intersecting IC with $\tilde{\mathcal{Q}}$ leaves strictly post-quantum correlations in $(2,2,2,2)$.**
