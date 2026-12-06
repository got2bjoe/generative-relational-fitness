# Proof Note: Why Symmetric Nonsignalling Shareability (E4a) Collapses to Classical Local Models

**Status:** Standard quantum-foundations result reproduced and symbolically verified as a diagnostic boundary for the GRF program.  
**Prior credit:** Terhal, Doherty, & Spedalieri (2003); Barrett, Kent, & Pironio (2006); Masanes, Acín, & Gisin (2006); Toner (2009); Fine (1982).  
**Executable check:** `verify_e4a_shareability_symbolic()` in [`experiments/grf_workbench.py`](../experiments/grf_workbench.py).

---

## Context in the GRF Program

Section 5 of `papers/quantum/relational-admissibility-quantum-middle.md` noted a scope restriction on Proposition 1: while *independent* ancillary extensions (E1) admit every nonsignalling box, *overlapping or shareable* extensions are strictly stronger. A natural candidate **E4a** axiom asks whether requiring a bipartite behavior $P(a,b|x,y)$ to admit a symmetric nonsignalling extension $Q(a,b_1,b_2|x,y_1,y_2)$ (so Alice's wing can simultaneously participate in two Bob contexts) selects the quantum middle $\mathcal{Q}$.

It does not: in the bipartite $(2,2,2,2)$ scenario, **even $k=2$ nonsignalling shareability on one wing collapses the admissible set all the way to the classical local polytope $\mathcal{L}$**, enforcing $|S| \le 2$ and excluding entangled quantum correlations.

---

## Proposition (E4a Collapse to Fine's Joint Distribution)

Let $P(a,b|x,y)$ be a bipartite behavior with $x,y \in \{0,1\}$ and outcomes $a,b \in \{0,1\}$. Suppose there exists a tripartite nonsignalling probability distribution $Q(a,b_1,b_2 \mid x,y_1,y_2)$ such that:
1. Both Bob marginals recover $P$:
   $$\sum_{b_2} Q(a,b_1,b_2 \mid x,y_1,y_2) = P(a,b_1 \mid x,y_1), \qquad \sum_{b_1} Q(a,b_1,b_2 \mid x,y_1,y_2) = P(a,b_2 \mid x,y_2),$$
2. $Q$ is nonsignalling from Alice to $(B_1, B_2)$:
   $$\sum_{a} Q(a,b_1,b_2 \mid 0,y_1,y_2) = \sum_{a} Q(a,b_1,b_2 \mid 1,y_1,y_2) \quad \text{for all } b_1, b_2, y_1, y_2.$$

Then $P$ admits a valid global joint probability distribution $q(a_0,a_1,b_0,b_1)$ over all four CHSH observables, and therefore $P \in \mathcal{L}$ and $|S| \le 2$.

---

## Proof

Fix the simultaneous Bob settings $(y_1, y_2) = (0, 1)$, and define the non-negative conditional slices for $x \in \{0,1\}$:
$$q_x(a, b_0, b_1) := Q(a, b_0, b_1 \mid x, 0, 1).$$

By Alice-to-$(B_1,B_2)$ nonsignalling, the marginal distribution over $(b_0, b_1)$ is independent of Alice's setting $x$:
$$r(b_0, b_1) := \sum_{a \in \{0,1\}} q_0(a, b_0, b_1) = \sum_{a \in \{0,1\}} q_1(a, b_0, b_1) \ge 0, \qquad \sum_{b_0, b_1} r(b_0, b_1) = 1.$$

Define the conditionally glued 4-variable distribution $q(a_0, a_1, b_0, b_1)$ by:
$$q(a_0, a_1, b_0, b_1) := \begin{cases} \dfrac{q_0(a_0, b_0, b_1)\, q_1(a_1, b_0, b_1)}{r(b_0, b_1)}, & \text{if } r(b_0, b_1) > 0, \\[8pt] 0, & \text{if } r(b_0, b_1) = 0. \end{cases}$$

**1. Non-negativity and normalization:** Since $q_x \ge 0$, $q \ge 0$. Whenever $r(b_0,b_1) > 0$, summing over $a_0$ and $a_1$ yields
$$\sum_{a_0, a_1} q(a_0, a_1, b_0, b_1) = \frac{\left(\sum_{a_0} q_0(a_0, b_0, b_1)\right)\left(\sum_{a_1} q_1(a_1, b_0, b_1)\right)}{r(b_0, b_1)} = \frac{r(b_0, b_1)^2}{r(b_0, b_1)} = r(b_0, b_1).$$
Summing over $(b_0, b_1)$ gives $\sum_{a_0,a_1,b_0,b_1} q(a_0,a_1,b_0,b_1) = \sum_{b_0,b_1} r(b_0,b_1) = 1$.

**2. Marginal recovery:** For the $(x=0, y=0)$ marginal, summing over $(a_1, b_1)$ gives
$$\sum_{a_1, b_1} q(a_0, a_1, b_0, b_1) = \sum_{b_1 : r(b_0,b_1)>0} q_0(a_0, b_0, b_1) \frac{\sum_{a_1} q_1(a_1, b_0, b_1)}{r(b_0, b_1)} = \sum_{b_1} q_0(a_0, b_0, b_1) = P(a_0, b_0 \mid 0, 0),$$
where terms with $r(b_0,b_1)=0$ vanish identically since $0 \le q_0(a_0,b_0,b_1) \le r(b_0,b_1) = 0$. Symmetrically:
- $\sum_{a_1, b_0} q(a_0, a_1, b_0, b_1) = \sum_{b_0} q_0(a_0, b_0, b_1) = P(a_0, b_1 \mid 0, 1)$,
- $\sum_{a_0, b_1} q(a_0, a_1, b_0, b_1) = \sum_{b_1} q_1(a_1, b_0, b_1) = P(a_1, b_0 \mid 1, 0)$,
- $\sum_{a_0, b_0} q(a_0, a_1, b_0, b_1) = \sum_{b_0} q_1(a_1, b_0, b_1) = P(a_1, b_1 \mid 1, 1)$.

By Fine's theorem (1982) and Proposition 2 of `relational-admissibility-quantum-middle.md`, existence of $q(a_0, a_1, b_0, b_1)$ forces $P \in \mathcal{L}$ and $|S| \le 2$. $\square$

---

## Symbolic Verification & GRF Consequence

All 16 marginal identities are symbolically verified in `verify_e4a_shareability_symbolic()` inside [`experiments/grf_workbench.py`](../experiments/grf_workbench.py). Together with Proposition 1 (E1) and Proposition 2 (E2), this shows why **neither unrestricted independent composition (E1) nor simultaneous nonsignalling shareability (E4a)** hits the quantum middle: quantum states permit monogamous bipartite entanglement precisely because they violate nonsignalling shareability while still prohibiting signalling.
