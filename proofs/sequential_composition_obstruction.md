# Proof Note: Two-Sided Obstruction for Sequential-Update Extensions (E4d-1 and E4d-2)

**Status:** Symbolically verified GRF diagnostic proof (`experiments/phase_b_composition.py`).  
**Related results:** Fine (1982), *PRL* 48, 291–295 (`10.1103/PhysRevLett.48.291`); Barrett (2007), *PRA* 75, 032304 (`10.1103/PhysRevA.75.032304`); Gallego et al. (2014), *PRL* 113, 120401 (`10.1103/PhysRevLett.113.120401`).

---

## Motivation

In `proofs/shareability_collapse.md`, *simultaneous* symmetric nonsignalling shareability (**E4a**) collapsed to the classical local polytope $\mathcal{L}$. A natural GRF alternative asks whether *time-ordered sequential composition*—extending a bipartite behavior $P(a,b \mid x,y)$ to a repeatable two-step protocol $S(a_1, a_2, b \mid x_1, x_2, y)$ on Alice's wing—selects the quantum middle $\mathcal{Q}$.

This note establishes a **two-sided obstruction**:
1. **E4d-1 (Repeatable time-ordered nonsignalling update)** is **too weak**: every nonsignalling behavior $P \in \mathcal{NS}$ (including the PR box and $P_{\text{cert}} \in \tilde{\mathcal{Q}} \setminus \mathcal{Q}$) admits a valid repeatable sequential extension.
2. **E4d-2 (Order-independent / swap-symmetric sequential update)** is **too strong**: requiring $S(a_0, a_1, b \mid 0,1,y) = S(a_1, a_0, b \mid 1,0,y)$ constructs an explicit Fine joint distribution and collapses the admissible set to $\mathcal{L}$ ($|S| \le 2$).

---

## Proposition 1 (E4d-1 Admits All Nonsignalling Behaviors)

Let $P(a,b \mid x,y)$ be any normalized nonsignalling bipartite behavior with $a,b,x,y \in \{0,1\}$, and let $P_A(a \mid x) := \sum_b P(a,b \mid x,y)$ be Alice's well-defined marginal. Define the two-step sequential behavior $S(a_1, a_2, b \mid x_1, x_2, y)$ by incompatible-switch depolarization:
$$S(a_1, a_2, b \mid x_1, x_2, y) := \begin{cases} \delta_{a_1, a_2}\, P(a_1, b \mid x_1, y), & x_1 = x_2, \\ P(a_1, b \mid x_1, y)\, P_A(a_2 \mid x_2), & x_1 \neq x_2. \end{cases}$$

Then $S$ satisfies:
1. **Non-negativity and normalization:** $S \ge 0$ and $\sum_{a_1,a_2,b} S(a_1,a_2,b \mid x_1,x_2,y) = 1$ for all $x_1, x_2, y$.
2. **First-step marginal recovery:** $\sum_{a_2} S(a_1,a_2,b \mid x_1,x_2,y) = P(a_1,b \mid x_1,y)$ for all $x_1,x_2,y$.
3. **Repeatability:** $S(a_1,a_2,b \mid x,x,y) = 0$ whenever $a_1 \neq a_2$.
4. **Full nonsignalling:**
   - $\sum_b S(a_1,a_2,b \mid x_1,x_2,y)$ is independent of $y$,
   - $\sum_{a_1,a_2} S(a_1,a_2,b \mid x_1,x_2,y) = P_B(b \mid y)$ is independent of $(x_1, x_2)$,
   - Post-update marginal $\sum_{a_1} S(a_1,a_2,b \mid x_1,x_2,y)$ is nonsignalling in $y$.

**Proof.** Direct substitution: when $x_1 = x_2$, $\sum_{a_2} \delta_{a_1,a_2} P(a_1,b \mid x_1,y) = P(a_1,b \mid x_1,y)$; when $x_1 \neq x_2$, $\sum_{a_2} P(a_1,b \mid x_1,y) P_A(a_2 \mid x_2) = P(a_1,b \mid x_1,y) \cdot 1$. Repeatability is immediate from $\delta_{a_1,a_2}$. Alice-to-Bob nonsignalling holds because $\sum_b P(a_1,b \mid x_1,y) = P_A(a_1 \mid x_1)$ is independent of $y$. Bob-to-Alice nonsignalling holds because summing over $a_1, a_2$ reduces to $\sum_{a_1} P(a_1,b \mid x_1,y) = P_B(b \mid y)$. $\square$

*(All 8 normalization, 32 first-marginal, 16 repeatability, and 40 nonsignalling identities are symbolically verified with zero residual in `verify_e4d1_repeatable_update_symbolic()` inside [`experiments/phase_b_composition.py`](../experiments/phase_b_composition.py).)*

---

## Proposition 2 (E4d-2 Order-Independence Collapses to $\mathcal{L}$)

Suppose $S(a_1, a_2, b \mid x_1, x_2, y)$ is a nonsignalling sequential extension of $P$ (satisfying first-step recovery $\sum_{a_2} S(a_1,a_2,b \mid x_1,x_2,y) = P(a_1,b \mid x_1,y)$ and Alice-to-Bob nonsignalling) that additionally obeys **order independence**:
$$S(a_0, a_1, b \mid 0, 1, y) = S(a_1, a_0, b \mid 1, 0, y) \quad \forall\, a_0, a_1, b, y \in \{0,1\}.$$

Then $P$ admits a Fine joint distribution $q(a_0,a_1,b_0,b_1)$ and therefore $P \in \mathcal{L}$ ($|S| \le 2$).

**Proof.** By Alice-to-Bob nonsignalling on $S$, the $(a_0,a_1)$ marginal
$$r(a_0, a_1) := \sum_{b \in \{0,1\}} S(a_0, a_1, b \mid 0, 1, y)$$
is independent of $y \in \{0,1\}$. Define
$$q(a_0, a_1, b_0, b_1) := \begin{cases} \dfrac{S(a_0, a_1, b_0 \mid 0,1,0)\, S(a_0, a_1, b_1 \mid 0,1,1)}{r(a_0, a_1)}, & r(a_0, a_1) > 0, \\[8pt] 0, & r(a_0, a_1) = 0. \end{cases}$$
Non-negativity and normalization ($\sum q = \sum r = 1$) are immediate. Marginalizing over $(a_1, b_1)$ yields $\sum_{a_1} S(a_0, a_1, b_0 \mid 0,1,0) = P(a_0, b_0 \mid 0,0)$, and over $(a_1, b_0)$ yields $P(a_0, b_1 \mid 0,1)$. By order independence, summing over $(a_0, b_1)$ gives
$$\sum_{a_0} S(a_0, a_1, b_0 \mid 0,1,0) = \sum_{a_0} S(a_1, a_0, b_0 \mid 1,0,0) = P(a_1, b_0 \mid 1,0),$$
and summing over $(a_0, b_0)$ gives $P(a_1, b_1 \mid 1,1)$. By Fine's theorem (1982), $P \in \mathcal{L}$. $\square$

*(All 16 marginal identities are symbolically verified in `verify_e4d2_swap_symmetric_update_symbolic()` inside [`experiments/phase_b_composition.py`](../experiments/phase_b_composition.py).)*
