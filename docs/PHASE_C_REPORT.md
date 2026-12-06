# Phase C Technical Report: 2026 Information Causality Breakthroughs, Certified AQ–IC Intersection, and Tripartite NRH Obstruction

**Scope & Scientific Standard:** Phase C addresses three concrete mathematical objectives built strictly on top of the preserved Phase A/B milestones (`d13c393`) without altering any completed Phase A/B certificates or philosophical manuscripts (`papers/`, `submissions/`). Throughout this report, **reproduced literature**, **certified original results**, **numerical observations**, and **negative findings / open gaps** are kept strictly distinct.

---

## Executive Summary (Plain English + Mathematical Results)

After Phase B left two open paths—Information Causality (`E4e`) and dual-cone/NRH closure (`E4f`)—two October 2026 preprints reshaped the exact question we were testing:

1. **Das Bhowmik & Banik (Oct 30, 2026, `arXiv:2610.41444`)** proved that Almost-Quantum ($\tilde{\mathcal{Q}}$) correlations *do* violate Information Causality (IC) without bound once Alice and Bob have $\ge 757{,}693$ settings generating zero-error equality certificates (`1/17` rate).
   - *Reproduced:* [`phase_c_ic_2026.py`](../experiments/phase_c_ic_2026.py) symbolically verifies their exact $\mathbb{R}^{2N+3}$ Gram vectors & projectors ($N=3$, $\dim 9$) in SymPy and confirms the 50-digit IC threshold at $k=18, N=757{,}693$ ($\mathcal{I}_{\text{lb}} = 1.000000186 > 1$).
2. **Pompili & Weilenmann (Oct 5, 2026, `arXiv:2610.06604`)** proved the complementary direction: IC (for all database lengths $n$ and adaptive multi-copy protocols) *does not* isolate the quantum set $\mathcal{Q}$—constructed Ghostworld points $P_\lambda$ ($\lambda \le 21 - 12\sqrt{3}$) satisfy $\mathrm{IC}_\infty$ while lying outside *both* $\mathcal{Q}_c$ and Almost-Quantum $\tilde{\mathcal{Q}}$.
   - *Reproduced:* Verified exact symbolic decomposition & nonsignalling of $P_\lambda$, $Z$-channel contraction sum $0.993721 < 1$ at $\lambda = 1/5$, and `CLARABEL`/`SCS` SDP proof that $P_{1/5} \notin \tilde{\mathcal{Q}}^{(3,2)}$ (`slack = -2.174e-3`).
3. **Certified Original Phase C Intersection Witness ($P_{\text{AQ-IC}}$):**
   - *Honest check on Phase A's $P_{\text{cert}}$:* Raw $P_{\text{cert}}$ itself does **not** pass Pompili & Weilenmann's contraction test (`1.0345` $A \to B$, `1.0182` $B \to A$). Passing limited $(2,2,2,2)$ tests in Phase B did not prove full $\mathrm{IC}_\infty$ compliance.
   - *New certified construction:* Taking $\frac{117}{125} P_{\text{cert}} + \frac{8}{125} P_{\text{bary}}$ toward the optimal classical face $W=0$ and swapping $A \leftrightarrow B$ yields $P_{\text{AQ-IC}}$, exported to [`experiments/aq_ic_certificate.json`](../experiments/aq_ic_certificate.json) and proven by our **solver-free** SymPy + 30-digit `mpmath.iv` interval verifier [`experiments/verify_aq_ic_certificate.py`](../experiments/verify_aq_ic_certificate.py) to satisfy:
     $$P_{\text{AQ-IC}} \in \bigl(\tilde{\mathcal{Q}}^{(2,2,2,2)} \setminus \mathcal{Q}_2^{(2,2,2,2)}\bigr) \cap \mathrm{IC}_\infty^{(2,2,2,2),\,A \to B}$$
     with 9/9 primal $LDL^\top$ pivots $>0$, 13/13 dual pivots $>0$, exact rational gap $+1.621678 \times 10^{-4} > 0$, and interval-certified $A \to B$ row sums $0.999596 < 1$ and $0.906685 < 1$.
     (*Directional caveat:* reverse $B \to A$ bound is $1.0166 > 1$, so simultaneous two-way $(2,2,2,2)$ intersection remains open.)
4. **Tripartite GPT No-Restriction Hypothesis Obstruction (Sainz et al. 2018, *PRL* 120, 200402):**
   - *Reproduced (`phase_c_nrh_tripartite.py`):* Strictly rescaled bipartite NBFs $U_{0|0}, U_{0|1}^{\text{strict}}, V^{\text{strict}}$ compose to $W^{\text{strict}}$ satisfying $W^{\text{strict}} \ge 0$ across all 256 classical deterministic vertices (`L_min = +0.010308`) yet violated by an interior strictly-PSD tripartite $\tilde{\mathcal{Q}}$ state ($\lambda_{\min}(\Gamma_{\text{feas}}) = 7.38 \times 10^{-7}$, $\min p = 6.99 \times 10^{-3}$, $W^{\text{strict}}(p_{\text{feas}}) = -0.003043 < 0$, cross-validated between `CLARABEL` and `SCS`).
   - *Negative E4f conclusion:* While NRH rules out $\tilde{\mathcal{Q}}$ cleanly, **NRH alone cannot isolate $\mathcal{Q}$** because both classical theory ($\mathcal{L}$) and Boxworld ($\mathcal{NS}$ via max-tensor states & product effects) also satisfy NRH. **GRF has not yet established a standalone theorem isolating quantum theory.**

---

## Classification of Findings

| Category | Item | Exact Status & Location |
|---|---|---|
| **Preserved Phase A/B Baseline** | `aq_exact_certificate.json`, `verify_aq_certificate.py`, `grf_workbench.py`, `phase_b_composition.py`, `PHASE_B_REPORT.md` | **Untouched** (`git diff` empty); Phase A gap `+0.002756 > 0` preserved intact |
| **Reproduced Literature** | Das Bhowmik & Banik (2026, `2610.41444`); Pompili & Weilenmann (2026, `2610.06604`); Sainz et al. (2018, `1707.02620`) | Executed & cross-checked in [`phase_c_ic_2026.py`](../experiments/phase_c_ic_2026.py) & [`phase_c_nrh_tripartite.py`](../experiments/phase_c_nrh_tripartite.py) |
| **Certified Original Result** | $P_{\text{AQ-IC}} \in (\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2) \cap \mathrm{IC}_\infty^{A \to B}$ in $(2,2,2,2)$ | [`aq_ic_certificate.json`](../experiments/aq_ic_certificate.json), verified solver-free in [`verify_aq_ic_certificate.py`](../experiments/verify_aq_ic_certificate.py) (`gap = +1.6217e-4`, `row_ub <= 0.999596 < 1`) |
| **Negative Findings & Scope Qualifications** | (1) Raw $P_{\text{cert}}$ fails contraction criterion; (2) HiGHS MILP $\text{LO}^2$ vs. symbolic clique; (3) Bipartite dual hyperplane $\neq$ tripartite NRH; (4) NRH alone admits $\mathcal{L}$ and $\mathcal{NS}$ | Documented in [`proofs/ic_2026_and_aq_intersection.md`](../proofs/ic_2026_and_aq_intersection.md), [`proofs/nrh_and_relational_self_duality.md`](../proofs/nrh_and_relational_self_duality.md), [`axioms/e4_candidate_principles.md`](../axioms/e4_candidate_principles.md), and [`counterexamples/lo2_and_almost_quantum.md`](../counterexamples/lo2_and_almost_quantum.md) |

---

## Implications for the GRF Research Program

1. **Completed Venn Map of $(\mathcal{Q}, \tilde{\mathcal{Q}}, \mathrm{IC}_\infty)$:** Even intersecting Almost-Quantum ($\tilde{\mathcal{Q}}$) with all-protocol one-way Information Causality ($\mathrm{IC}_\infty^{A \to B}$) does **not** recover $\mathcal{Q}$ in the minimal $(2,2,2,2)$ Bell scenario. Thus no combination of $\text{LO}^2$, NPA `1+AB`, and one-way KL-contractivity suffices.
2. **NRH Is Necessary Against $\tilde{\mathcal{Q}}$, Insufficient Against $\mathcal{NS}$ and $\mathcal{L}$:** If GRF seeks a compositional axiom without presupposing Hilbert spaces, NRH (`E4f`) blocks $\tilde{\mathcal{Q}}$ cleanly, *provided* it is paired with another non-Hilbert principle that rules out Boxworld ($\mathcal{NS}$) and classical simplices ($\mathcal{L}$) (such as IC / nontrivial communication complexity + purity/reversibility).
3. **Sharpened Phase D Open Questions (No Claims Prematurely Made):**
   - Does Pompili & Weilenmann's Ghostworld GPT $\mathrm{GW}_1$ satisfy or violate tripartite NRH?
   - Does any $(2,2,2,2)$ point in $\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$ satisfy *bidirectional* ($A \to B$ and $B \to A$) KL contractivity $< 1$ simultaneously?
   - For full-graph $\text{LO}^2$ (`E4b`), can an independent branch-and-bound / CPLEX / SCIP / exact integer certificate cross-validate HiGHS MILP on all 256-vertex constraints?
