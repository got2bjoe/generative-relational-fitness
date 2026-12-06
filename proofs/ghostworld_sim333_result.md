# Phase E1 Result: Simultaneous and Coupled 3-Setting 1-Ghostworld ($\mathrm{GW}_1$)

In plain English: Phase D left an open scope question: when we proved marginal 1-Ghostworld violates No-Restriction composition by $-1/10$, we noted that demanding a **simultaneous** 1-copy extension forces Charlie to behave classically whenever Charlie has only `2` settings ($m_C = 2$). What happens when **all three parties have `3` settings** ($m_A = m_B = m_C = 3$)?

Below we resolve this exact threshold cleanly with **two exact rational certificates** (verified 100% solver-free via Python standard-library `fractions.Fraction` in [`experiments/verify_phase_e_certificates.py`](../experiments/verify_phase_e_certificates.py)) and **one analytic closure theorem**.

---

## 1. Diagonal Elimination Exactness Check (`441 -> 144` and `9,261 -> 1,728`)

In the twin-pair 1-Ghostworld extension $Q(\dots, a_0, a_1, \dots \mid \dots, x_0, x_1, \dots)$, identical-setting diagonal blocks $(x, x)$ impose **no extra constraint** beyond normalization, no-signalling, and twin symmetry of the strictly off-diagonal blocks $(x_0 < x_1)$, because for any off-diagonal solution $Q$ with well-defined single-copy marginals $m(a \mid x) := \sum_{a_1} Q(a, a_1, \dots \mid x, x', \dots)$ (independent of $x' \neq x$ by single-twin no-signalling), the copy-diagonal assignment
$$Q(\dots, a_0, a_1, \dots \mid \dots, x, x, \dots) := \delta_{a_0, a_1}\, m(\dots, a_0, \dots \mid \dots, x, \dots)$$
is automatically non-negative, twin-symmetric, marginal-consistent, and nonsignalling across every remaining party.

[`experiments/phase_e_ghostworld_sim333.py`](../experiments/phase_e_ghostworld_sim333.py) verifies this computationally to machine precision:
- **Bipartite `(3,3,2)` (`441` full vars vs. `144` off-diagonal vars):** `max I_3322 = 0.0` in both (`|diff| = 0.00e+00`).
- **Tripartite `(3,(3,3,3),2)` (`9,261` full vars, `20,952` equalities vs. `1,728` off-diagonal vars):** 3-setting parity test `E000 + E012 + E120 - E211` reaches `4.0` in both (`|diff| = 0.00e+00`).

---

## 2. Theorem E1.1 — Exact Rational Collapse of Bipartite Simultaneous `(3,3,2)` 1-Ghostworld

**Theorem E1.1.** *Every behavior in the bipartite simultaneous 1-Ghostworld polytope $\mathrm{GW}_1^{\text{sim},(3,3,2)}$ (admitting a single 4-party nonsignalling twin extension $Q(a_0,a_1,b_0,b_1 \mid x_0,x_1,y_0,y_1)$) lies inside the classical local polytope $\mathcal{L}^{(3,2)}$:*
$$\mathrm{GW}_1^{\text{sim},(3,3,2)} = \mathcal{L}^{(3,2)}.$$

*Proof (Exact Rational Farkas Certificate + Facet Completeness).*
1. Every $2 \times 2$ subset of inputs $\{x_0, x_1\} \times \{y_0, y_1\}$ possesses a single non-negative 4-outcome joint distribution $Q(a_0,a_1,b_0,b_1 \mid x_0,x_1,y_0,y_1)$, so by Fine (1982) every CHSH inequality (under all relabelings) satisfies its classical bound on $\mathrm{GW}_1^{\text{sim},(3,3,2)}$.
2. Write $\mathrm{GW}_1^{\text{sim},(3,3,2)}$ in standard form $A x = b,\; x \ge 0$ (`144` variables). [`experiments/phase_e_gw1_certificates.json`](../experiments/phase_e_gw1_certificates.json) exhibits an explicit **5-term** exact Farkas dual vector $y \in \mathbb{Q}^m$ checked in pure `fractions.Fraction` arithmetic by `verify_phase_e_certificates.py`:
   $$A^\top y \ge c_{I_{3322}}\; (\text{all } 144/144\text{ slacks } \ge 0), \qquad b^\top y = 0.$$
   Therefore $I_{3322}(P) \le 0$ for every $P \in \mathrm{GW}_1^{\text{sim},(3,3,2)}$.
3. By Śliwa (2003) and Collins–Gisin (2004), every nontrivial Bell facet of $\mathcal{L}^{(3,2)}$ is a lifting of CHSH or a relabeling of $I_{3322}$ (and the LP is invariant under all relabelings of inputs/outputs/parties). Hence $\mathrm{GW}_1^{\text{sim},(3,3,2)} = \mathcal{L}^{(3,2)}$. $\square$

**Tripartite Corollary & Numerical Probe:** Every $(A,B)$, $(A,C)$, or $(B,C)$ bipartite marginal of full 6-party simultaneous 1-Ghostworld $\mathrm{GW}_1^{\text{sim},(3,(3,3,3),2)}$ is strictly classical $\mathcal{L}^{(3,2)}$ (so it cannot even contain Pompili–Weilenmann's $P_{1/5}$ where $I_{3322} = 1/5 > 0$). In addition, a numerical probe of 40 random $\{-1,0,1\}$ tripartite full-correlator functionals gave `max gap = 1.78e-15` vs. $\mathcal{L}^{(3,(3,3,3),2)}$; **explicit scope note:** that 40-trial probe is numerical exploration, *not* an exhaustive facet proof over all facets of $\mathcal{L}^{(3,(3,3,3),2)}$.

---

## 3. Theorem E1.2 — Coupled Tripartite $\mathrm{GW}_1^{\text{cond-C}}$ Retains $P_{1/5}$ Yet Closes Under All One-Wing-Valid Outer NBFs

Define the coupled conditional tripartite extension $\mathrm{GW}_1^{\text{cond-C},(3,(3,3,3),2)}$ (`1,728` vars) by requiring $(Q_{AC}(a_0,a_1,b,c_0,c_1 \mid x_0,x_1,y,z_0,z_1),\; Q_{BC}(a,b_0,b_1,c_0,c_1 \mid x,y_0,y_1,z_0,z_1))$ sharing a common marginal $Q_C(a,b,c_0,c_1 \mid x,y,z_0,z_1)$:
1. **Faithful Bipartite Nonlocality:** Its $(A,B)$ marginal attains exact `max I_3322 = 1/3` (`0.333333`), so it strictly contains bipartite $\mathrm{GW}_1^{(3,2)}$ and $P_{1/5}$.
2. **Analytic Closure Under Any One-Wing-Valid Outer NBF:** Let $\{U_{\alpha|\xi}\}_{\alpha,\xi}$ be any bipartite normalized functional (NBF) valid ($0 \le U_{\alpha|\xi} \le 1$) on $\mathrm{GW}_1^{(3,2)}$. Because $P(a,b \mid x,y, c_0,c_1, z_0,z_1) \in \mathrm{GW}_1^{(3,2)}$ for each fixed $(c_0,c_1,z_0,z_1)$, applying $U_{\alpha|\xi}$ linearly to $Q_C$ defines a non-negative, twin-symmetric, nonsignalling Charlie-wing extension $\tilde{Q}_C(\alpha, c_0, c_1 \mid \xi, z_0, z_1)$ of $\tilde{P}((AB)_{\text{eff}}, C)$. Hence **every outer NBF $V$ valid on $\mathrm{GW}_1^{C\text{-only}}$** (including $V_{\text{CHSH}}$ and $V_{I_{3322}}$ for arbitrary $m_C \ge 2$!) satisfies $V(U(\cdot), C) \ge 0$ identically on $\mathrm{GW}_1^{\text{cond-C}}$. Checked numerically on sample $I_{3322}(U, C)$ triples (e.g., `XOR00, XOR11, U_I` attains `0.10 <= 1/3`, `min = -3.0`).

---

## 4. Theorem E1.3 — Exact Rational Nonlocality of Simultaneous 1-Ghostworld Starts at `m = 4` ($I_{4422} = 1/4$)

Simultaneous 1-Ghostworld does **not** collapse to $\mathcal{L}$ for all numbers of inputs $m$: on `(4,4,2)` (`576` off-diagonal vars), Collins–Gisin's 4-setting inequality $I_{4422}$ has classical bound `0` (verified over all `256/256` local vertices), wing-wise $\mathrm{GW}_1^{(4,4,2)}$ maximum `2/3`, and **exact rational simultaneous 1-Ghostworld maximum `1/4 > 0`**. [`experiments/phase_e_gw1_certificates.json`](../experiments/phase_e_gw1_certificates.json) exhibits an explicit rational primal behavior $Q^* \in \mathbb{Q}_{\ge 0}^{576}$ (`141` nonzero rational weights) checked by `verify_phase_e_certificates.py` to satisfy **all `804/804` normalization and no-signalling equations with exact `0` residual** and attain exact $I_{4422}(P^*) = \frac{1}{4} > 0$.

---

## 5. Implications for the Ghostworld Open Thread

1. Why did Phase D's `W = -1/10` happen? Strictly because marginal $\mathrm{GW}_1^{\text{marg}}$ does not share Charlie's twins $(c_0, c_1)$ inside $Q_A, Q_B$.
2. Requiring Charlie's twins inside $Q_{AC}, Q_{BC}$ ($\mathrm{GW}_1^{\text{cond-C}}$) closes **all** one-wing-valid bipartite-on-Charlie NBF compositions even at $m_C = 3$.
3. Requiring *all* parties simultaneously ($\mathrm{GW}_1^{\text{sim}}$) collapses every bipartite `(3,3,2)` marginal to classical $\mathcal{L}^{(3,2)}$ (so $P_{1/5}$ is excluded outright!), and genuine nonlocality of $\mathrm{GW}_1^{\text{sim}}$ only turns on at **`m = 4`** (`I_{4422} = 1/4`).
