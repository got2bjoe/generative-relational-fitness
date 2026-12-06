# Original Phase D Result: Exact Rational Tripartite 1-Ghostworld ($\mathrm{GW}_1$) NRH Obstruction

In plain English: Pompili & Weilenmann (Oct 5, 2026, `arXiv:2610.06604`) showed that **1-Ghostworld** ($\mathrm{GW}_1$) contains post-quantum correlations that pass Information Causality forever, and remarked that their bipartite Ghostworld GPT explicitly violates the No-Restriction Hypothesis (by keeping Boxworld measurements on a smaller set of states). That raised our exact open question at the end of Phase C: **does $\mathrm{GW}_1$ intrinsically violate NRH composition the way Almost-Quantum correlations do, even if you allow all valid normalized Ghostworld measurements?**

Below we prove **yes** for the natural marginal one-copy shareable tripartite extension $\mathrm{GW}_1^{\text{marg}}$—with an **exact integer/rational Farkas-dual + primal certificate** hitting $W = -1/10 < 0$ (33$\times$ stronger than Sainz et al.'s $-0.0033$ violation for $\tilde{\mathcal{Q}}$!), verified **100% solver-free using only Python standard library `fractions.Fraction`** in [`experiments/verify_gw1_nrh_certificate.py`](../experiments/verify_gw1_nrh_certificate.py)—while carefully documenting the exact scope distinction for simultaneous 6-party extensions.

---

## 1. Marginal Tripartite 1-Ghostworld ($\mathrm{GW}_1^{\text{marg}}$) Violates Tripartite NRH / RCA-1

Recall from Lang, Vértesi, & Navascués (2014) and Appendix A of Pompili & Weilenmann (2026) that a bipartite distribution $P(a,b|x,y)$ lies in $\mathrm{GW}_1$ iff there exist nonsignalling 1-copy symmetric wing extensions $Q_A(a_0,a_1,b|x_0,x_1,y)$ and $Q_B(a,b_0,b_1|x,y_0,y_1)$ recovering $P$ as their marginals. Extending this one-copy wing-shareability definition naturally to three parties $A, B, C$ defines the polytope $\mathrm{GW}_1^{\text{marg},(3,(3,3,2),2)}$ of tripartite nonsignalling behaviors $P(a,b,c|x,y,z)$ admitting symmetric nonsignalling 1-copy extensions $Q_A(a_0,a_1,b,c|x_0,x_1,y,z)$, $Q_B(a,b_0,b_1,c|x,y_0,y_1,z)$, and $Q_C(a,b,c_0,c_1|x,y,z_0,z_1)$.

Consider three bipartite functionals with exact rational coefficients:
1. $U_{0|0}(P) := 1 - P_A(0|2) - P_B(0|2) + 2 P(0,0|2,2)$ (classical wiring $\text{XOR}_{22}$, automatically in $[0, 1]$ on all nonsignalling boxes).
2. $U_{0|1}(P) := \frac{1}{10} - \frac{3}{10} I_{3322}(P)$, where
   $$I_{3322}(P) := -P_A(0|0) - 2P_B(0|0) - P_B(0|1) + P_{00} + P_{01} + P_{02} + P_{10} + P_{11} - P_{12} + P_{20} - P_{21}.$$
3. $V_{\text{CHSH}}(\tilde{P}) := \tilde{P}_A(0|0) + \tilde{P}_B(0|0) - \tilde{P}(0,0|0,0) - \tilde{P}(0,0|0,1) - \tilde{P}(0,0|1,0) + \tilde{P}(0,0|1,1)$ on $(2,2,2,2)$.

Composing $V_{\text{CHSH}}$ with $\{U_{0|\xi}\}_{\xi \in \{0,1\}}$ on $(A, B)$ and party $C$ ($z \in \{0, 1\}$) defines:
$$W(P) := U_{0|0} + P_C(0|0) - U_{0|0} \cdot C_0 - U_{0|0} \cdot C_1 - U_{0|1} \cdot C_0 + U_{0|1} \cdot C_1$$
(written compactly using symbolic outcome indicators $C_z \leftrightarrow c_z = 0$).

**Theorem D3.1 (Exact $\mathrm{GW}_1^{\text{marg}}$ Tripartite NRH Obstruction).**
1. *(Bipartite NBF Validity):*
   - For every $P \in \mathrm{GW}_1^{(2,2)} = \mathcal{L}^{(2,2)}$, $0 \le V_{\text{CHSH}}(P) \le 1$.
   - For every $P \in \mathrm{GW}_1^{(3,2)}$, $-3 \le I_{3322}(P) \le \frac{1}{3}$, hence **$0 \le U_{0|1}(P) \le 1$**.
2. *(Classical Tripartite Consistency):* For all $P \in \mathcal{L}^{(3,(3,3,2),2)}$, $0 \le W(P) \le 1$.
3. *(Tripartite NRH Violation):* There exists an explicit rational behavior $P^* \in \mathrm{GW}_1^{\text{marg},(3,(3,3,2),2)}$ (with all probabilities having denominators in $\{4, 8, 16\}$) such that
   $$W(P^*) = -\frac{1}{10} < 0.$$
   Consequently, no GPT whose correlation set at $(3,(3,3,2),2)$ includes $\mathrm{GW}_1^{\text{marg}}$ while restricting $(2,3,2)$ and $(2,2,2)$ to $\mathrm{GW}_1$ can satisfy RCA-1 (the No-Restriction Hypothesis under NBF composition).

*Proof (Purely Rational & Solver-Free Verified).*
1. Exhaustive evaluation over all $2^4 = 16$ local deterministic strategies gives $V_{\text{CHSH}} \in \{0, 1\}$, and since $\mathrm{GW}_1^{(2,2)} = \mathcal{L}^{(2,2)}$ (Proposition 1 of `arXiv:2610.06604`: $n+1 = 2 \ge m$), $V_{\text{CHSH}} \in [0, 1]$ holds on all of $\mathrm{GW}_1^{(2,2)}$.
2. Write the bipartite $\mathrm{GW}_1^{(3,2)}$ polytope in standard form $A_{\text{bi}} x = b_{\text{bi}}, x \ge 0$ ($468$ variables, $573$ equations). [`experiments/gw1_nrh_certificate.json`](../experiments/gw1_nrh_certificate.json) exhibits explicit sparse rational dual vectors $y_{\max}, y_{\min} \in \mathbb{Q}^{573}$ (`112` and `76` nonzero entries, denominators dividing $24$) checked in exact `Fraction` arithmetic by [`experiments/verify_gw1_nrh_certificate.py`](../experiments/verify_gw1_nrh_certificate.py) to satisfy:
   $$A_{\text{bi}}^\top y_{\max} \ge c_{I_{3322}}, \;\; b_{\text{bi}}^\top y_{\max} = \frac{1}{3}, \qquad A_{\text{bi}}^\top y_{\min} \ge -c_{I_{3322}}, \;\; b_{\text{bi}}^\top y_{\min} = 3.$$
   By weak LP duality over $\mathbb{Q}$, every $P \in \mathrm{GW}_1^{(3,2)}$ satisfies $-3 \le I_{3322}(P) \le 1/3$, so $U_{0|1}(P) = \frac{1}{10}(1 - 3 I_{3322}(P)) \in [0, 1]$ identically.
3. Exhaustive check over all $2^{3+3+2} = 256$ tripartite local deterministic strategies gives $W \in [0, 1]$.
4. Exhibit the explicit rational primal certificate $(P^*, Q_A^*, Q_B^*, Q_C^*) \in \mathbb{Q}_{\ge 0}^{2448}$ in `experiments/gw1_nrh_certificate.json`. `verify_gw1_nrh_certificate.py` checks in exact `Fraction` arithmetic that all `3,630` normalization, permutation-symmetry, marginal-consistency, and nonsignalling equations hold with exact zero residual, while $W(P^*) = -1/10$. $\square$

---

## 2. Why It Happens & Scope Qualification on Simultaneous 6-Party Extensions

### 2.1 Algebraic Mechanism Behind $W(P^*) = -1/10$
Notice how simple the mechanism is: if $C$'s two measurements $c_0, c_1$ were jointly realized (as in a local classical distribution $P_C(c_0, c_1)$), then conditioning on $(c_0, c_1) \in \{0,1\}^2$ would give:
- $(0, 0)$: $W = U_{0|0}$,
- $(1, 1)$: $W = 1 - U_{0|0}$,
- $(0, 1)$: $W = U_{0|1}$,
- $(1, 0)$: $W = 1 - U_{0|1}$.

Why can $W(P^*)$ drop to $-1/10$? Because **Charlie uses a PR-like/ghostworld non-local correlation between $C$ and $(A, B)$**: even though each conditional bipartite box $P(a,b|x,y,c,z)$ lies in $\mathrm{GW}_1^{(3,2)}$ when $c$ and $z$ are fixed (because $P \in \mathrm{GW}_1^{\text{marg}}$ only enforces bipartite/wing shareability while $C$ sits unshared when testing $A$ and $B$), a **convex combination** of an $I_{3322}=1$ box (where $U_{0|1} = -1/5 < 0$!) and a counter-balancing classical box averages back inside $\mathrm{GW}_1^{(3,2)}$ on every observed conditional marginal $c=0,1$, yet the effective difference term $-U_{0|1}(C_0 - C_1)$ isolates the algebraic $I_{3322} = 1$ slice!

### 2.2 Scope Qualification: Simultaneous Shareable Polytope $\mathrm{GW}_1^{\text{sim}}$
Consider instead the stricter **simultaneous** multipartite extension polytope $\mathrm{GW}_1^{\text{sim}}$ where all three parties are extended at once (requiring $C$ to admit $z_0=0, z_1=1$ simultaneously when computing the conditional distributions on $A, B$, analogously to Proposition 1 of `arXiv:2610.06604`):
- **Proposition (2-Input Charlie Locality Qualification).** *Whenever party $C$ has only $m_C = 2$ inputs, $n+1 = 2 \ge m_C$ forces $C$ to admit a global joint outcome pair $(c_0, c_1)$ conditioned on $(a, b|x, y)$ in any simultaneously $(C_0, C_1)$-extended behavior $Q(a,b,c_0,c_1|x,y,0,1)$ whose $(A, B)$ conditionals remain in $\mathrm{GW}_1^{(3,2)}$. For every such simultaneously extended tripartite distribution, $W(P) \ge 0$ automatically holds!*

This exposes a crisp, honest scope distinction—and a well-posed open Phase E problem: **does $\mathrm{GW}_1^{\text{sim}}$ satisfy or violate tripartite NRH when Charlie also has $m_C \ge 3$ inputs (so no single party has $\le n+1$ settings)?**

---

## 3. Theorem D3.2 — Combinatorial Proof That Boxworld ($\mathcal{NS}$) Violates RCA-2

On Boxworld's bipartite square-cone tensor product $C_\square \otimes_{\max} C_\square \subset \mathbb{R}^9$ (the $(2,2,2,2)$ nonsignalling polytope), [`experiments/phase_d_adversarial_models.py`](../experiments/phase_d_adversarial_models.py) verifies an elementary finite proof of Gross et al. (2010):
- There are $16$ extremal product-effect facets $p(a,b|x,y) \ge 0$ and $24$ extremal state rays ($16$ local deterministic vertices + $8$ PR boxes).
- **Facet-incidence degree invariant:** Every local deterministic vertex saturates (vanishes on) exactly **`12`** of the $16$ product-effect facets, whereas every PR box vanishes on exactly **`8`** of the $16$ facets.
- Because any cone automorphism $T \in \operatorname{Aut}(C_\square \otimes_{\max} C_\square)$ must map extremal rays to extremal rays and preserve incidence with the $16$ facets ($T^* \mathcal{E}_{\min} = \mathcal{E}_{\min}$), **no reversible transformation can map any local product state to a PR box** ($12 \neq 8$), and $\operatorname{Aut}(C_\square \otimes_{\max} C_\square)$ is finite—violating RCA-2 (and RCA-5).
