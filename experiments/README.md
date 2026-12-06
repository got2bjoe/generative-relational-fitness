# Numerical & Symbolic Verification Studies

These scripts reproduce established quantum-foundations examples, verify exact rational certificates, and test candidate **E4** relational-admissibility axioms. They are mathematical and computational diagnostics—not empirical laboratory data, and not a claim to have derived quantum mechanics from GRF.

- `chsh_reproduction.py` — Isotropic CHSH / contextual-fraction LP reproduction.
- `contextual_fraction.py` — Contextual-fraction LP exploration (`chsh_results.json` / `contextual_fraction_results.json`).
- `quantum_candidate.py` — Restricted 4-vector Gram/correlation benchmark (`quantum_candidate_results.json`).
- `quantum_middle_verify.py` — Finite verification of E1 independent extensions and boundary Gram matrix (`quantum_middle_results.json`).
- `grf_workbench.py` — **Phase A Workbench**: SymPy symbolic verification (E4a shareability collapse, 5-event and 10-event $\text{LO}^2$ cliques), full 256-vertex $\text{LO}^2$ MILP, cross-solver (`CLARABEL` & `SCS`) NPA hierarchy ($\mathcal{Q}_1, \tilde{\mathcal{Q}}, \mathcal{Q}_2$), and export of exact rational certificates (`grf_workbench_results.json`, `aq_exact_certificate.json`).
- `verify_aq_certificate.py` — **Solver-Free Exact Verifier**: Checks `aq_exact_certificate.json` using only Python stdlib and SymPy exact `Rational` $LDL^\top$ arithmetic (zero numerical optimizers).
- `phase_b_composition.py` — **Phase B Compositional Investigation**: Symbolic disproofs of E4d-1/E4d-2 sequential updates, 128-symmetry Information Causality ($U_{\text{IC}}, I_1$), and dual-cone NRH probe (`phase_b_results.json`).
- `phase_c_ic_2026.py` — **Phase C October 2026 IC & Intersection**: Reproduces Das Bhowmik & Banik (`arXiv:2610.41444`, RABC $N=757{,}693$) and Pompili & Weilenmann (`arXiv:2610.06604`, $P_{1/5} \in \mathrm{IC}_\infty \setminus \tilde{\mathcal{Q}}$), and exports exact rational $P_{\text{AQ-IC}} \in (\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2) \cap \mathrm{IC}_\infty^{A \to B}$ (`phase_c_ic_2026_results.json`, `aq_ic_certificate.json`).
- `verify_aq_ic_certificate.py` — **Solver-Free Exact & Interval Verifier**: Checks `aq_ic_certificate.json` using only stdlib, SymPy exact `Rational` $LDL^\top$, and 30-digit `mpmath.iv` interval arithmetic (no `cvxpy`/`scipy`/`numpy`).
- `phase_c_nrh_tripartite.py` — **Phase C Tripartite NRH Obstruction**: Cross-solver (`CLARABEL` & `SCS`) reproduction of Sainz et al. (2018, *PRL* 120, 200402) strictly normalized tripartite NBF violation in $\tilde{\mathcal{Q}}$ with interior strictly PSD witness (`phase_c_nrh_results.json`).
- `phase_d_ghostworld_nrh.py` — **Phase D Ghostworld NRH Obstruction**: Constructs bipartite Farkas duals ($-3 \le I_{3322} \le 1/3$ on $\mathrm{GW}_1^{(3,2)}$) and exact rational tripartite $\mathrm{GW}_1^{\text{marg}}$ primal violation $W(P^*) = -1/10 < 0$ (`gw1_nrh_certificate.json`, `phase_d_ghostworld_nrh_results.json`).
- `verify_gw1_nrh_certificate.py` — **Pure-Stdlib Ghostworld Verifier**: Checks `gw1_nrh_certificate.json` using ONLY Python standard library `fractions.Fraction` (zero NumPy/SciPy/SymPy/CVXPY).
- `phase_d_adversarial_models.py` — **Phase D 6-Model Adversarial & Static Duality Suite**: Tests RCA-1–RCA-5 across Classical $\Delta_d$, $\mathbb{C}$-QT, $\mathbb{R}$-QT ($\sigma_y \otimes \sigma_y$ local-tomography failure), Boxworld $C_\square$ (non-strong-self-duality + facet degrees `12` vs `8`), $\tilde{\mathcal{Q}}$, and $\mathrm{GW}_1$ (`phase_d_adversarial_results.json`).
- **Phases E–G Verification & Certificates**: See `docs/PHASE_E_REPORT.md`, `docs/PHASE_F_REPORT.md`, `docs/PHASE_G_REPORT.md`, and pure-stdlib verifiers `verify_phase_e_certificates.py`, `verify_phase_f_certificates.py`, `verify_phase_g_certificates.py`.
- **Phase H Atemporal Invariance & Semiring Suite**:
  - `phase_h_atemporal_reconstruction.py` — Undirected Foulis–Randall hypergraph reconstruction & 7-axis assumption dependency matrix (`phase_h_h1_reconstruction_results.json`).
  - `phase_h_semiring_separation.py` — Semiring separation across $\mathbb{B}, \mathbb{R}_{\max}, \mathbb{R}_{\ge 0}, \mathbb{R}$, Theorems H2.1–H2.3 (`phase_h_h2_semiring_results.json`).
  - `phase_h_threshold_staircase.py` — $k$-copy vs setting-diversity thresholds, exact $I_{5522}=1/2$ witness $P_5^*$, and `GW_2` audits (`phase_h_h3_threshold_results.json`).
  - `phase_h_atemporal_causal.py` — Exhaustive 2-party & 3-party discrete atemporal process self-composition, Theorems H4.1–H4.2 (`phase_h_h4_causal_results.json`).
  - `phase_h_geometry_dynamics.py` — Projective vs metric invariance, Theorem H5.1 dynamical underdetermination, DAG transition embedding (`phase_h_h5_geometry_results.json`).
  - `verify_phase_h_certificates.py` — **Pure-Stdlib Phase H Verifier** checking exact H2–H5 certificates with zero third-party packages.
- `foundational_grf_separations.py` — **Pure-Stdlib Probability-Free Foundational Suite** verifying the four formal constructions of *Before Information* §7 plus quotient non-invertibility, finite Lawvere–Cantor diagonal non-closure (`512/512`), cross-scale partial-order reversal, and second-order reconditioning (`foundational_grf_separations_results.json`; zero third-party packages).
- **Phase I Pure-Stdlib Suite (Track A/B/C under Charter):**
  - `phase_i_open_reconditioning.py` — Closed-library Universal Lift collapse (`I1.1`) vs. three scoped asymmetries (`I1.2`: non-factorization, non-conservative grammar, fixed-budget reflexive growth, `24/64` parasitism audit; `phase_i_reconditioning_results.json`).
  - `phase_i_multiscale_fitness.py` — Six-way structural archetype independence (`I2.1`), faithful coarsening invariance (`I2.2`), and multiscale partial-order incomparability (`I2.3`; `phase_i_multiscale_results.json`).
  - `phase_i_math_archaeology.py` — Spatial (`D_4`) vs. pointless (`M_3`, Specker-3) boundary (`I3.1`), AFA co-constitution (`I3.2`), Chu duality & 6-formalism audit (`phase_i_archaeology_results.json`).
  - `verify_phase_i_certificates.py` — **Pure-Stdlib Phase I Verifier** checking Tracks A–C with zero third-party packages.
- **Phase J Pure-Stdlib Suite (Primacy Without Separation):**
  - `phase_j_primacy_without_separation.py` — Terminal countermodel, 16-model exact fiber `|G|=2+Delta`, and congruence-preserving boundary `M_cong` (`phase_j_primacy_results.json`).
  - `phase_j_modal_information_rival.py` — Executable `GRF <-> ModalInfo` round-trip bi-interpretability (`6/6`) vs `Record-Info` `16->1` collapse (`phase_j_modal_rival_results.json`).
  - `phase_j_dependency_scope.py` — Backward closure `Dep(S_0)` vs evaluative scope, `alpha_local` failure, and `16`-boundary abstraction theorem (`phase_j_dependency_scope_results.json`).
  - `phase_j_invariant_ontology.py` — Cross-formalism audit across sets, zero-element point-free context closure (`4 vs 7`), coalgebras, and enabling graphs (`phase_j_invariant_results.json`).
  - `verify_phase_j_certificates.py` — **Pure-Stdlib Phase J Verifier** checking J1–J4 with zero third-party packages.
- **Phase K — From Representational Invariance to Structural Necessity (`docs/PHASE_K_REPORT.md`, `proofs/phase_k_structural_necessities.md`):**
  - `phase_k_structural_necessity.py` — Exhaustive pure-stdlib stress suite checking arbitrary-partition non-factorization (`128` tests) vs symmetric Chu duality (`K1`), `8`-node redundant-host minimal closed supports `K(S0)` and naive `Dep_all` false positives (`4/16`) (`K2`), `R1 < R2 < R3 < R4` constructive doubling tower vs finite budgets (`K3`), and static-coherence / zero-constraint symmetry limits (`K4`) (`phase_k_results.json`).
  - `verify_phase_k_certificates.py` — **Pure-Stdlib Phase K Verifier** independently checking all K1–K4 certificates with zero third-party packages.
- **Phase L — Intelligence as Invariant Informational Organization (`docs/PHASE_L_REPORT.md`, `proofs/phase_l_informational_organization.md`):**
  - `phase_l_informational_organization.py` — Pure-stdlib structural test suite verifying 3-substrate quotient isomorphism & zero-threshold toggle (`L1`), 16-pair strong partial congruence compounding/aggregation/lossy/partial separations & 4-level regeneration (`L2`), atemporal 6-node `nu(F)` role constitution across `720/720` relabelings (`L3`), and Triad Independence + `24/24` 3-way rival bi-interpretability & ablation collapses (`L4`) (`phase_l_results.json`).
  - `verify_phase_l_certificates.py` — **Pure-Stdlib Phase L Verifier** independently checking all L1–L4 certificates with zero third-party packages.

Install dependencies with `pip install -r experiments/requirements.txt` (or exact pinned versions in `experiments/requirements-lock.txt`) before running.
