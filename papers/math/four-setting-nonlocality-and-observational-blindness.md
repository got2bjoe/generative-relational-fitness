# Four-Setting Nonlocality and Restricted-Observation Blindness

**Author:** Joseph Michael Garrity (Independent Scholar, ORCID: `0009-0001-7569-1964`)  
**Status:** Working mathematical research manuscript — **not peer-reviewed, not submitted for publication**.  
**Rights:** All Rights Reserved (`papers/` manuscript scope; see `LICENSE_PENDING.md`).

---

## Abstract

We construct and verify an explicit exact-rational bipartite correlation $P^* \in \mathrm{GW}_1^{\text{sim},(4,4,2)}$ that simultaneously exhibits two striking boundary properties: (i) $P^*$ lies strictly outside both the Almost-Quantum set $\tilde{\mathcal{Q}}^{(4,4,2)}$ (proved by an elementary 10-line zero-pattern contradiction requiring no SDP) and the lowest Navascués–Pironio–Acín level $\mathcal{Q}_1^{(4,4,2)}$ (certified by an explicit exact integer $9 \times 9$ strictly positive definite matrix $Z_{\text{int}} \in \mathbb{Z}^{9 \times 9}$ with $9/9$ positive $LDL^\top$ pivots and trace $\operatorname{tr}(Z_{\text{int}} G_1(P^*)) = -18 < 0$); yet (ii) every single one of its `16` three-setting restrictions $P^*|_{X \times Y}$ ($|X|=|Y|=3$) admits an explicit positive rational local hidden-variable decomposition in $\mathcal{L}^{(3,2)}$. We further certify that passing to $k = 2$ simultaneous copies suppresses $I_{4422}$ back to classical `0` ($\mathrm{GW}_2^{\text{sim},(4,4,2)}$, `1,024/1,024` Farkas slacks $\ge 0$) and map the visibility hierarchy $v_{\mathcal{L}} \approx 0.7895 < v_{\tilde{\mathcal{Q}}} \approx 0.8583 < v_{\mathcal{Q}_1} \approx 0.9611 < 1$ along which every 3-setting restriction stays classical.

---

## 1. Exact Distribution & Main Results

Let $P_A^*(0 \mid x) = 3/4$ ($x \in \{0,1,2,3\}$), $P_B^*(0 \mid y) = 1/4$ ($y \in \{0,1,2,3\}$), and
$$P^*(0,0 \mid x,y) = \begin{cases} 0 & (x,y) \in \{(1,3), (2,2), (3,1)\}, \\ 1/4 & \text{otherwise.} \end{cases}$$

### Theorem 1 (Elementary Post-$\tilde{\mathcal{Q}}$ & Exact Integer $\mathcal{Q}_1$ Exclusion)
1. **Algebraic Exclusion from $\tilde{\mathcal{Q}}^{(4,4,2)}$:** Using $P^*(1,0 \mid x,y) = \frac{1}{4} - P^*(0,0 \mid x,y)$, every pair $0 \le y_1 < y_2 \le 3$ has an Alice setting $x \in \{1,2,3\}$ placing $B_{y_1}|\psi\rangle$ in $\operatorname{ran} A_x$ and $B_{y_2}|\psi\rangle$ in $\ker A_x$, proving pairwise orthogonality $\langle\psi| B_{y_1} B_{y_2} |\psi\rangle = 0$. Since $\sum_{y=0}^3 \|B_y|\psi\rangle\|^2 = 4 \cdot \frac{1}{4} = 1$, $|\psi\rangle = \sum_{y=0}^3 B_y|\psi\rangle$. Because $P^*(1,0 \mid 0,y) = 0$ for all $y$, $A_0 B_y|\psi\rangle = B_y|\psi\rangle$, yielding $A_0|\psi\rangle = |\psi\rangle$ and $P_A^*(0\mid 0) = 1 \neq 3/4$ — contradiction.
2. **Exact Integer Dual Exclusion from $\mathcal{Q}_1^{(4,4,2)}$:** Notice $I_{4422}(P^*) = 1/4$ is strictly below $\max_{\mathcal{Q}_1} I_{4422} \approx 0.5385$, so $I_{4422}$ itself cannot detect post-$\mathcal{Q}_1$ status. Instead, [`experiments/phase_g_q1_certificate.json`](../../experiments/phase_g_q1_certificate.json) exhibits $Z_{\text{int}} \in \mathbb{Z}^{9 \times 9}$ symmetric with `12/12` zeros on all free $AA$/$BB$ off-diagonal entries, `9/9` strictly positive $LDL^\top$ pivots, and $\operatorname{tr}(Z_{\text{int}} G_1(P^*)) = -18 < 0$, proving no $9\times 9$ PSD matrix $G_1 \succeq 0$ realizes $P^*$.

### Theorem 2 (Complete 3-Setting Local Classicality & Visibility Slice)
1. **16/16 Explicit Rational LHV Decompositions:** Every `3 x 3` setting sub-table $P^*|_{X \times Y}$ belongs to $\mathcal{L}^{(3,2)}$ (both via Theorem E1.1 and via `16` explicit positive rational convex mixtures of deterministic vertices stored in `experiments/phase_g_blindness_results.json`).
2. **Visibility Thresholds ($P_v = v P^* + (1-v)P_{\text{prod}}$):** While every `3x3` restriction remains classical for all $v \in [0, 1]$, global admissibility crosses $\mathcal{L}^{(4,4,2)}$ at $v_{\mathcal{L}} \approx 0.7895$, $\tilde{\mathcal{Q}}^{(4,4,2)}$ at $v_{\tilde{\mathcal{Q}}} \approx 0.8583$, and $\mathcal{Q}_1^{(4,4,2)}$ at $v_{\mathcal{Q}_1} \approx 0.9611$.
3. **2-Copy Collapse:** $\max_{P \in \mathrm{GW}_2^{\text{sim},(4,4,2)}} I_{4422}(P) = 0$ via exact rational Farkas dual (`1,024/1,024` slacks $\ge 0$).

---

## 2. Reproduction Instructions

```bash
python3 experiments/verify_phase_f_certificates.py
python3 experiments/verify_phase_g_certificates.py
```

---

## 3. Limitations & Independent Prior-Art Audit

- **Limitations:** $P^*$ certifies blindness for a single specific witness at $(4,4,2)$ and `k=2` suppression on $I_{4422}$ rather than classifying all `4`-setting facets under $\mathrm{GW}_2^{\text{sim}}$.
- **Prior Art:** Marginal gluing obstructions trace to **Vorob'ev (1962)** and **Fine (1982)**, sheaf-theoretic contextuality to **Abramsky & Brandenburger (2011, *NJP* 13, 113036)**, entropic marginal obstructions to **Fritz & Chaves (2013)**, shareability hierarchies to **Lang, Vértesi, & Navascués (2014)**, and general contextuality surveys to **Budroni et al. (2022, *Rev. Mod. Phys.* 94, 045007)**. Our original contribution is the integer-$LDL^\top$ $\mathcal{Q}_1$-exclusion certificate coupled with explicit `16/16` rational LHV sub-table witnesses and the `k=2` rational Farkas collapse certificate.
