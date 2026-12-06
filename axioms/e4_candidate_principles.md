# Candidate E4 Relational-Admissibility Principles

This ledger classifies all candidate compositional and operational principles tested by [`experiments/grf_workbench.py`](../experiments/grf_workbench.py), [`experiments/verify_aq_certificate.py`](../experiments/verify_aq_certificate.py), and [`experiments/phase_b_composition.py`](../experiments/phase_b_composition.py) across the $(2,2,2,2)$ correlation hierarchy:

$$\mathcal{L} \;(\text{E2 / E4a / E4d-2}) \;\subsetneq\; \mathcal{Q} \;\subsetneq\; \tilde{\mathcal{Q}} \;(\mathcal{Q}^{1+AB}) \;\subsetneq\; \mathcal{Q}_1 \;(\text{ML}) \;\subsetneq\; \mathcal{NS} \;(\text{E1 / E4d-1}).$$

No principle below is claimed as a newly discovered physical law or a completed derivation of quantum mechanics from Generative Relational Fitness (GRF). Failed candidates are preserved transparently.

---

## Summary Ledger

| Principle | Formal Condition | Selected / Tested Region | GRF Diagnostic Verdict | Prior Literature Credit |
|---|---|---|---|---|
| **E1** | Independent ancilla product $P \otimes R$ | $\mathcal{NS}$ | **Disproved (too weak):** admits PR box ($S=4$) | Popescu & Rohrlich (1994); Barrett (2007) |
| **E2** | Global counterfactual joint distribution $q(A_0,A_1,B_0,B_1)$ | $\mathcal{L}$ | **Disproved (too strong):** forces $\|S\|\le 2$, excludes $\mathcal{Q}$ | Bell (1964); Fine (1982); Abramsky & Brandenburger (2011) |
| **E3** | Normalized unit-vector Gram matrix $E_{xy}=\langle u_x, v_y\rangle$ | Quantum CHSH correlator elliptope ($\|S\|\le 2\sqrt{2}$) | **Imports Hilbert/inner-product positivity** as an axiom | Tsirelson (1980); Navascués, Pironio, & Acín (2008) |
| **E4a** | $k=2$ symmetric nonsignalling shareability on one wing | $\mathcal{L}$ | **Disproved (too strong):** collapses to E2 via conditional gluing | Terhal, Doherty, & Spedalieri (2003); Barrett, Kent, & Pironio (2006); Masanes, Acín, & Gisin (2006); Toner (2009) |
| **E4b** | Two-copy Local Orthogonality ($\text{LO}^2$: 5-event & full 256-vertex graph) | Strictly wider than $\mathcal{Q}_1$ ($v_{\text{crit}}^{\text{full}} = \frac{\sqrt{10}-1}{3} \approx 0.7208$) | **Disproved (too weak):** passes $v=0.715$ ($\text{CHSH}=2.86$) and $P_{\text{cert}} \in \tilde{\mathcal{Q}}\setminus\mathcal{Q}$ | Fritz, Sainz, Augusiak, Brask, Chaves, Leverrier, & Acín (2013) |
| **E4c** | NPA level $1+AB$ ($9\times 9$ moment matrix $\Gamma \succeq 0$) | $\tilde{\mathcal{Q}}$ (Almost-Quantum set) | **Disproved (too weak + assumes PSD):** certified $P_{\text{cert}} \in \tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$ | Navascués, Guryanova, Hoban, & Acín (2015) |
| **E4d-1** | Repeatable time-ordered nonsignalling sequential update | $\mathcal{NS}$ | **Disproved (too weak):** incompatible-switch depolarization works for all $P \in \mathcal{NS}$ | Barrett (2007); Gallego et al. (2014) |
| **E4d-2** | Order-independent / swap-symmetric sequential update | $\mathcal{L}$ | **Disproved (too strong):** collapses to E2 via conditional gluing | Fine (1982); this repository (`proofs/sequential_composition_obstruction.md`) |
| **E4e** | Information Causality ($U_{\text{IC}} \le 1$, direct depth-1 $I_1 \le 1$) | Tighter than $\text{LO}^2$ on isotropic noise ($v \le 1/\sqrt{2}$), yet admits $P_{\text{cert}}$ | **Incomplete:** rules out $v=0.715$ ($U_{\text{IC}}=1.0225$), but passes $P_{\text{cert}}$ ($U_{\text{IC}}=0.8410$) | Pawłowski, Paterek, Kaszlikowski, Scarani, Winter, & Żukowski (2009); Miklin et al. |
| **E4f** | Dual-cone / GPT No-Restriction Hypothesis (NRH) | Separates $\mathcal{Q}_2$ from $P_{\text{cert}}$ ($\Phi(P_{\text{cert}}) \approx -0.002756 < 0$) | **Promising structural mechanism, requires GPT-level reformulation:** bipartite dual witness is certified, while full $\tilde{\mathcal{Q}}$ exclusion proved in tripartite GPTs | Sainz, Guryanova, Acín, & Navascués (2018, *PRL* 120, 200402) |

---

## Remaining Open GRF Research Target
Every static, pairwise, two-copy $\text{LO}^2$, and time-ordered/order-independent sequential-update box axiom tested in Phases A–B either collapses to $\mathcal{L}$, admits $\mathcal{NS}$, or fails to exclude $P_{\text{cert}} \in \tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$. The strongest physically selective candidate without assuming Hilbert spaces upfront is an **intrinsic dual-cone / self-dual admissibility principle** (inspired by **E4f**, Sainz et al. 2018), asking why the space of admissible contexts and the space of admissible evaluations must be mutually dual under recursive composition rather than restricted ad hoc.
