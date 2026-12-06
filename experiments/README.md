# Numerical & Symbolic Verification Studies

These scripts reproduce established quantum-foundations examples and test candidate **E4** relational-admissibility axioms. They are mathematical and computational diagnostics—not empirical laboratory data, and not a claim to have derived quantum mechanics from GRF.

- `chsh_reproduction.py` — Isotropic CHSH / contextual-fraction LP reproduction.
- `contextual_fraction.py` — Contextual-fraction LP exploration (`chsh_results.json` / `contextual_fraction_results.json`).
- `quantum_candidate.py` — Restricted 4-vector Gram/correlation benchmark (`quantum_candidate_results.json`).
- `quantum_middle_verify.py` — Finite verification of E1 independent extensions and boundary Gram matrix (`quantum_middle_results.json`).
- `grf_workbench.py` — **GRF Mathematical Verification Workbench**: SymPy symbolic verification of E4a shareability collapse and $\text{LO}^2$ 5-event clique, CVXPY NPA hierarchy ($\mathcal{Q}_1, \tilde{\mathcal{Q}}=\mathcal{Q}^{1+AB}, \mathcal{Q}_2$) calibrated against Hardy's paradox and Tsirelson's bound, and explicit counterexample testing across $\mathcal{L} \subsetneq \mathcal{Q} \subsetneq \tilde{\mathcal{Q}} \subsetneq \mathcal{Q}_1 \subsetneq \mathcal{NS}$ (`grf_workbench_results.json`).

Install dependencies with `pip install -r experiments/requirements.txt` before running.
