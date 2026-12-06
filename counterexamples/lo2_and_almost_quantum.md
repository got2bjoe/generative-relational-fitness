# Counterexamples: Two-Copy Local Orthogonality ($\text{LO}^2$) and the Almost-Quantum Gap ($\tilde{\mathcal{Q}} \setminus \mathcal{Q}$)

All numerical and symbolic values below are verified deterministically by [`experiments/grf_workbench.py`](../experiments/grf_workbench.py) and recorded in [`experiments/grf_workbench_results.json`](../experiments/grf_workbench_results.json).

---

## 1. Two-Copy Local Orthogonality ($\text{LO}^2$) Clique & Overbreadth (E4b)

**Literature credit:** Fritz, Sainz, Augusiak, Brask, Chaves, Leverrier, & Acín (2013), *Nature Communications* 4, 2263.

Consider two independent copies $P^{\otimes 2}$ of a bipartite $(2,2,2,2)$ behavior, and the 5-event set where each event is $((a_1,b_1,x_1,y_1), (a_2,b_2,x_2,y_2))$:

- $e_0 = (0,0 \mid 0,0) \times (0,0 \mid 0,0)$
- $e_1 = (0,0 \mid 0,1) \times (1,1 \mid 0,0)$
- $e_2 = (0,1 \mid 1,1) \times (1,1 \mid 0,1)$
- $e_3 = (1,1 \mid 0,0) \times (1,0 \mid 1,1)$
- $e_4 = (1,1 \mid 1,0) \times (0,0 \mid 1,0)$

All $\binom{5}{2} = 10$ pairs satisfy Local Orthogonality (each pair disagrees on at least one party's outcome for an identical input setting in copy 1 or copy 2). Hence $\text{LO}^2$ requires:
$$I_{\text{LO}^2}(P) := \sum_{i=0}^{4} P^{\otimes 2}(e_i) \le 1.$$

On the isotropic CHSH family $P_v(a,b \mid x,y) = \frac{1-v}{4} + \frac{v}{2}\mathbf{1}[a\oplus b = xy]$, every event above satisfies $a\oplus b = xy$, so $P_v(e_i^{(1)}) = P_v(e_i^{(2)}) = \frac{1+v}{4}$ and:
$$I_{\text{LO}^2}(P_v) = 5\left(\frac{1+v}{4}\right)^2.$$

Verified values:
- **PR box ($v = 1$, $S = 4$):** $I_{\text{LO}^2}(P_1) = \frac{5}{4} = 1.25 > 1$ — **excluded** without Hilbert-space assumptions.
- **Postquantum isotropic ($v = 0.8$, $S = 3.2$):** $I_{\text{LO}^2}(P_{0.8}) = \frac{81}{80} = 1.0125 > 1$ — **excluded**.
- **Exact threshold:** $v_{\text{crit}} = \frac{4\sqrt{5}}{5} - 1 \approx 0.78885438$ ($\text{CHSH} \approx 3.15541753$).
- **Overbreadth counterexample ($v = 0.75$, $S = 3.0 > 2\sqrt{2}$):** $I_{\text{LO}^2}(P_{0.75}) = \frac{245}{256} \approx 0.95703125 < 1$ — **passes** this $\text{LO}^2$ inequality even though it violates the quantum Tsirelson bound and fails NPA levels $\mathcal{Q}_1, \tilde{\mathcal{Q}}, \mathcal{Q}_2$.

---

## 2. Explicit Almost-Quantum Counterexample $P_{\tilde{\mathcal{Q}}} \in \tilde{\mathcal{Q}} \setminus \mathcal{Q}$ (E4c)

**Literature credit:** Navascués, Guryanova, Hoban, & Acín (2015), *Nature Communications* 6, 6288 (establishing that $\mathcal{Q} \subsetneq \tilde{\mathcal{Q}}$, and that $\text{LO}^\infty$ is satisfied by all of $\tilde{\mathcal{Q}}$).

In 8-dimensional Collins–Gisin coordinates
$$\vec{v}(P) = \bigl[P_A(0|0),\, P_A(0|1),\, P_B(0|0),\, P_B(0|1),\, P(0,0|0,0),\, P(0,0|0,1),\, P(0,0|1,0),\, P(0,0|1,1)\bigr],$$
consider the asymmetric linear Bell witness $W(P) = \vec{c} \cdot \vec{v}(P)$ with integer coefficients:
$$\vec{c} = [-8,\; -3,\; -4,\; -1,\; 4,\; 8,\; 7,\; -4].$$

Verified SDP maxima across the NPA hierarchy (`experiments/grf_workbench.py`):
- **NPA Level 1 ($\mathcal{Q}_1$):** $\max_{\mathcal{Q}_1} W \approx 0.30012738$
- **Almost-Quantum ($\tilde{\mathcal{Q}} = \mathcal{Q}^{1+AB}$):** $\max_{\tilde{\mathcal{Q}}} W \approx 0.04087635$
- **NPA Level 2 ($\mathcal{Q}_2 \supseteq \mathcal{Q}$):** $\max_{\mathcal{Q}_2} W \approx 0.03772201$
- **Strict gap:** $\max_{\tilde{\mathcal{Q}}} W - \max_{\mathcal{Q}_2} W \approx 0.00315433 > 3\times 10^{-3}$.

The maximizing almost-quantum behavior $P_{\tilde{\mathcal{Q}}}$ (whose exact Collins–Gisin coordinates are recorded in `experiments/grf_workbench_results.json`) satisfies:
- Valid normalized, non-negative, nonsignalling probabilities (`nonsignalling_error = 0.0`, `min_probability ≈ 0.01077`),
- $\text{CHSH}(P_{\tilde{\mathcal{Q}}}) \approx 2.5854 < 2\sqrt{2}$ (demonstrating why unbiased CHSH alone cannot detect $\tilde{\mathcal{Q}} \setminus \mathcal{Q}$),
- Passes $\text{LO}^2$ 5-event clique ($0.8104 \le 1$) and lies in $\mathcal{Q}_1$ (`margin = +0.005978`) and $\tilde{\mathcal{Q}}$ (`margin = 0.0`),
- **Fails $\mathcal{Q}_2$** (`margin = -0.000292 < -1e-4`), proving $P_{\tilde{\mathcal{Q}}} \notin \mathcal{Q}$.

### Diagnostic Impact
Because every behavior in $\tilde{\mathcal{Q}}$ satisfies $\text{LO}^\infty$ (Navascués et al. 2015), this counterexample demonstrates that neither multi-copy Local Orthogonality nor NPA-$1+AB$ suffices to isolate $\mathcal{Q}$. Any successful **E4** axiom for GRF must reject $P_{\tilde{\mathcal{Q}}}$ without smuggling in Hilbert-space inner products.
