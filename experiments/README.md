# Numerical & Symbolic Verification Studies

These scripts reproduce established quantum-foundations examples, verify exact rational certificates, and test candidate **E4** relational-admissibility axioms. They are mathematical and computational diagnostics—not empirical laboratory data, and not a claim to have derived quantum mechanics from GRF.

- `chsh_reproduction.py` — Isotropic CHSH / contextual-fraction LP reproduction.
- `contextual_fraction.py` — Contextual-fraction LP exploration (`chsh_results.json` / `contextual_fraction_results.json`).
- `quantum_candidate.py` — Restricted 4-vector Gram/correlation benchmark (`quantum_candidate_results.json`).
- `quantum_middle_verify.py` — Finite verification of E1 independent extensions and boundary Gram matrix (`quantum_middle_results.json`).
- `grf_workbench.py` — **Phase A Workbench**: SymPy symbolic verification (E4a shareability collapse, 5-event and 10-event $\text{LO}^2$ cliques), full 256-vertex $\text{LO}^2$ MILP, cross-solver (`CLARABEL` & `SCS`) NPA hierarchy ($\mathcal{Q}_1, \tilde{\mathcal{Q}}, \mathcal{Q}_2$), and export of exact rational certificates (`grf_workbench_results.json`, `aq_exact_certificate.json`).
- `verify_aq_certificate.py` — **Solver-Free Exact Verifier**: Checks `aq_exact_certificate.json` using only Python stdlib and SymPy exact `Rational` $LDL^\top$ arithmetic (zero numerical optimizers).
- `phase_b_composition.py` — **Phase B Compositional Investigation**: Symbolic disproofs of E4d-1/E4d-2 sequential updates, 128-symmetry Information Causality ($U_{\text{IC}}, I_1$), and dual-cone NRH probe (`phase_b_results.json`).

Install dependencies with `pip install -r experiments/requirements.txt` before running.
