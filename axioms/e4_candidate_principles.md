# Candidate E4 Relational-Admissibility Principles

This ledger classifies candidate compositional and extension principles tested by [`experiments/grf_workbench.py`](../experiments/grf_workbench.py) against the bipartite $(2,2,2,2)$ correlation hierarchy:

$$\mathcal{L} \;(\text{E2 / E4a}) \;\subsetneq\; \mathcal{Q} \;\subsetneq\; \tilde{\mathcal{Q}} \;(\mathcal{Q}^{1+AB}) \;\subsetneq\; \mathcal{Q}_1 \;(\text{ML}) \;\subsetneq\; \mathcal{NS} \;(\text{E1}).$$

No principle below is claimed as a newly discovered physical law or a completed derivation of quantum mechanics from Generative Relational Fitness (GRF). Each candidate is evaluated as a diagnostic test of what GRF axioms can and cannot select.

---

## Summary Table

| Principle | Formal Condition | Selected Set in $(2,2,2,2)$ | GRF Diagnostic Verdict | Prior Literature Credit |
|---|---|---|---|---|
| **E1** | Unrestricted independent ancilla product $P \otimes R$ | $\mathcal{NS}$ | **Too weak:** admits PR box ($S=4$) | Popescu & Rohrlich (1994); Barrett (2007) |
| **E2** | Global counterfactual joint distribution $q(A_0,A_1,B_0,B_1)$ | $\mathcal{L}$ | **Too strong:** enforces $\|S\|\le 2$, excludes quantum correlations | Bell (1964); Fine (1982); Abramsky & Brandenburger (2011) |
| **E3** | Normalized unit-vector Gram matrix $E_{xy}=\langle u_x, v_y\rangle$ | Quantum CHSH correlator elliptope ($\|S\|\le 2\sqrt{2}$) | **Imports Hilbert/inner-product positivity** as an axiom | Tsirelson (1980); Navascués, Pironio, & Acín (2008) |
| **E4a** | $k=2$ symmetric nonsignalling shareability on one wing | $\mathcal{L}$ | **Too strong (collapses to E2):** conditional gluing yields a Fine joint distribution | Terhal, Doherty, & Spedalieri (2003); Barrett, Kent, & Pironio (2006); Masanes, Acín, & Gisin (2006); Toner (2009) |
| **E4b** | Multi-copy Local Orthogonality ($\text{LO}^1, \text{LO}^2, \dots, \text{LO}^\infty$) | Strictly between $\tilde{\mathcal{Q}}$ and $\mathcal{NS}$ (e.g., $\text{LO}^2$ excludes $v > \frac{4\sqrt{5}}{5}-1$) | **Partially selective without Hilbert space, yet too weak:** $\text{LO}^\infty \supseteq \tilde{\mathcal{Q}} \supsetneq \mathcal{Q}$, and finite $\text{LO}^2$ passes $v=0.75$ ($S=3$) | Fritz, Sainz, Augusiak, Brask, Chaves, Leverrier, & Acín (2013) |
| **E4c** | NPA level $1+AB$ ($9\times 9$ moment matrix $\Gamma \succeq 0$) | $\tilde{\mathcal{Q}}$ (Almost-Quantum set) | **Strict outer approximation:** includes non-quantum $P_{\tilde{\mathcal{Q}}} \in \tilde{\mathcal{Q}}\setminus\mathcal{Q}$ and still presupposes PSD moment positivity | Navascués, Guryanova, Hoban, & Acín (2015) |

---

## Detailed Definitions & Open Target

1. **E1 (Independent-ancilla extension):** Already analyzed in `papers/quantum/relational-admissibility-quantum-middle.md`. Preserved by every nonsignalling box.
2. **E2 (Global counterfactual gluing):** Equivalent to existence of a classical local hidden-variable model in $(2,2,2,2)$ (Fine 1982).
3. **E3 (Positive Gram compatibility):** Gives $|S|\le 2\sqrt{2}$ for unbiased binary correlators, but assumes Euclidean inner-product positivity rather than deriving it.
4. **E4a (Symmetric $k=2$ shareability):** Replaces *independent* ancillas with *overlapping, simultaneously compatible* extensions on one wing ($Q(a,b_1,b_2|x,y_1,y_2)$). See [`proofs/shareability_collapse.md`](../proofs/shareability_collapse.md) for the exact proof that this collapses to $\mathcal{L}$.
5. **E4b (Multi-copy Local Orthogonality):** Demanding that mutually exclusive event cliques in tensor-power compositions $P^{\otimes k}$ have total probability $\le 1$. Even at $k=2$, this rules out the PR box ($5/4 > 1$) without mentioning Hilbert spaces, but finite $\text{LO}^2$ still admits $v=0.75$ ($S=3$) and $\text{LO}^\infty$ still admits all of $\tilde{\mathcal{Q}}$.
6. **E4c (Almost-Quantum $\tilde{\mathcal{Q}}$ / NPA-$1+AB$):** Captures all behaviors consistent with $\text{LO}^\infty$ and several information-theoretic principles, yet strictly contains non-quantum behaviors (see [`counterexamples/lo2_and_almost_quantum.md`](../counterexamples/lo2_and_almost_quantum.md)).

### The Open GRF Problem
No known non-Hilbert-space compositional principle in this table uniquely isolates $\mathcal{Q}$ from $\tilde{\mathcal{Q}}$. Any future **E4** candidate proposed under GRF must:
1. Be stated without presupposing positive-semidefinite moment matrices or Hilbert-space structure,
2. Exclude both superquantum isotropic boxes ($v > 1/\sqrt{2}$) and the explicit $\tilde{\mathcal{Q}}\setminus\mathcal{Q}$ counterexample $P_{\tilde{\mathcal{Q}}}$ in `experiments/grf_workbench.py`, and
3. Retain valid quantum behaviors such as the Tsirelson box ($v = 1/\sqrt{2}$) and Hardy's quantum optimum ($\frac{5\sqrt{5}-11}{2}$).
