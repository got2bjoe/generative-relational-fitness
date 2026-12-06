# Novelty Audit Against September–October 2026 Information Causality Literature

**Date:** 2026-12-06  
**Target Artifact Under Audit:** Phase C witness $P_{\text{AQ-IC}} \in \bigl(\tilde{\mathcal{Q}}^{(2,2,2,2)} \setminus \mathcal{Q}_2^{(2,2,2,2)}\bigr) \cap \mathrm{IC}_\infty^{(2,2,2,2),\,A \to B}$ ([`experiments/aq_ic_certificate.json`](../experiments/aq_ic_certificate.json), verified solver-free in [`experiments/verify_aq_ic_certificate.py`](../experiments/verify_aq_ic_certificate.py)).

In plain English: before writing a separate physics paper around our Phase C certificate, we must check carefully what leading researchers already proved in September–October 2026, what our calculation genuinely adds beyond them, and where our claim stops.

---

## 1. Primary-Source Literature Comparison (Verified on arXiv)

| Paper & Date | Scenario & Target | Main Theorem / Result | What It Leaves Open / Does Not Cover |
|---|---|---|---|
| **Gachechiladze & Miklin** (Sep 9, 2026, [`arXiv:2609.10508`](https://arxiv.org/abs/2609.10508)) | $(2,2,2,2)$, correlated inputs | Correlated-input IC recovers the exact **4D correlator projection** (Tsirelson–Landau–Masanes criterion, $\mathcal{Q}_c = \tilde{\mathcal{Q}} = \mathcal{Q}_1$ on full correlators $\langle A_x B_y\rangle$). | Does **not** exclude biased-marginal behaviors in the full **8D Collins–Gisin space** where $\mathcal{Q} \subsetneq \tilde{\mathcal{Q}}$ strictly differs. |
| **Pompili & Weilenmann** (Oct 5, 2026, [`arXiv:2610.06604`](https://arxiv.org/abs/2610.06604)) | $(3,3,2,2)$ & $(n+1,2)$, all IC formulations (including `2609.10508`) | Constructs bidirectional Ghostworld family $P_\lambda \in \mathrm{IC}_\infty^{(3,2)} \setminus \tilde{\mathcal{Q}}^{(3,2)}$ ($\lambda = 1/5$) via fixed-input KL contraction ($\sum_y \eta \le 1$). Proves IC fails to isolate $\mathcal{Q}_c$. | Ghostworld $\mathrm{GW}_n$ cannot violate any 2-input inequality (`2610.06604`, p. 3), and $P_{1/5}$ lies **outside** $\tilde{\mathcal{Q}}$. Explicitly notes intersection/relation with $\tilde{\mathcal{Q}}$ as active territory. |
| **Das Bhowmik & Banik** (Oct 30, 2026, [`arXiv:2610.41444`](https://arxiv.org/abs/2610.41444)) | $(N, N, 2, 2)$ with $N \ge 757{,}693$ | Proves $\tilde{\mathcal{Q}} \not\subseteq \mathrm{IC}$ unconditionally: certificate box $p^\star(0,0|x,y)=\delta_{xy}/17$ violates IC without bound under RABC ($k=18, N=757{,}693$). | Uses a rare zero-error certificate mechanism unavailable in $N=2$ strictly interior $(2,2,2,2)$ distributions; does **not** rule out $(2,2,2,2)$ behaviors inside $\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$. |

---

## 2. Precise Assessment of Novelty in Phase C

### 2.1 What Is Genuinely Original
1. **Scenario minimality inside $\tilde{\mathcal{Q}}$:** Pompili & Weilenmann's multi-copy $\mathrm{IC}_\infty$ counterexample $P_{1/5}$ requires **$3$ inputs per party** and lies **outside $\tilde{\mathcal{Q}}$** ($P_{1/5} \notin \tilde{\mathcal{Q}}^{(3,2)}$, confirmed in our `phase_c_ic_2026.py`). Our Phase C construction $P_{\text{AQ-IC}}$ demonstrates that **already in the minimal $(2,2,2,2)$ Bell scenario**, and **strictly inside the Almost-Quantum cone $\tilde{\mathcal{Q}}$**, there exists a strictly interior behavior $P_{\text{AQ-IC}} \in \tilde{\mathcal{Q}}^{(2,2,2,2)} \setminus \mathcal{Q}_2^{(2,2,2,2)}$ satisfying the Pompili–Weilenmann $\mathrm{IC}_\infty^{A \to B}$ contractivity condition across all database lengths $n$ and adaptive multi-copy Alice $\to$ Bob protocols (covering correlated-input IC per Theorem 2 & Eq. (17) of `arXiv:2610.06604`).
2. **Exact + interval certification standard:** Unlike numerical SDP checks alone, `verify_aq_ic_certificate.py` combines a solver-free exact SymPy `Rational` $LDL^\top$ primal/dual certificate (`9/9` primal pivots $>0$, `13/13` dual pivots $>0$, `30/30` dual equalities $==0$, gap $= +1.621678 \times 10^{-4} > 0$) with a rigorous 30-digit `mpmath.iv` interval-arithmetic proof of KL contractivity (`row0 <= 0.999596 < 1`, `row1 <= 0.906685 < 1`).

### 2.2 Strict Non-Novelty Boundaries & Directional Scope Caveat
1. **No new entropic proof technique:** Our $\mathrm{IC}_\infty^{A \to B}$ implication directly invokes Theorem 1, Theorem 2, and Appendix C of **Pompili & Weilenmann (2026, `arXiv:2610.06604`)**, specializing their contraction theorem to our $(2,2,2,2)$ rational witness.
2. **Strict directional caveat (`A -> B` only — DO NOT OVERCLAIM):**
   - For $P_{\text{AQ-IC}}$, Alice $\to$ Bob contraction is strictly $< 1$ (`0.99959554` and `0.90668528`).
   - However, the reverse **Bob $\to$ Alice** contraction row sum is **`1.01662154 > 1`** (`row1 = 0.91810177`).
   - **We do NOT claim bidirectional or universal (party-swapped) IC compliance for $P_{\text{AQ-IC}}$.** In contrast, Pompili & Weilenmann's $(3,2)$ $P_{1/5}$ is $A \leftrightarrow B$ symmetric (`0.993721 < 1` in both directions, verified in our pre-plan checks).
   - Furthermore, raw Phase A $P_{\text{cert}}$ violates the contraction criterion in both directions (`1.0345` and `1.0182`).

---

## 3. Pre-Paper Gate (Must Clear Before Any Standalone Submission)

If the Phase C intersection result is ever considered for a standalone technical note, **two unresolved technical questions must be investigated first** so the paper is not vulnerable to immediate referee criticism regarding the one-way restriction:
1. **Bidirectional $(2,2,2,2)$ check:** Does *any* behavior in $\tilde{\mathcal{Q}}^{(2,2,2,2)} \setminus \mathcal{Q}_2^{(2,2,2,2)}$ satisfy $\sum_y \eta(W_{xy}, \bm p_{A|x}) \le 1$ AND $\sum_x \eta(W_{yx}^{\text{rev}}, \bm p_{B|y}) \le 1$ **simultaneously**? (Our initial scan over $200$ integer symmetric witnesses in `(2,2,2,2)` found zero witnesses with $\tilde{\mathcal{Q}} > \mathcal{Q}_2$, suggesting asymmetric marginals may be tightly coupled to the $(2,2,2,2)$ $\tilde{\mathcal{Q}} \setminus \mathcal{Q}$ gap—an intriguing conjecture to resolve before publishing!)
2. **Reverse-direction ($B \to A$) IC protocols:** Does $P_{\text{AQ-IC}}$ actually violate an explicit correlated-input `B -> A` IC protocol (e.g., of Gachechiladze–Miklin `2609.10508` type), or does it merely fail Pompili & Weilenmann's *sufficient* condition in the $B \to A$ direction?

Until those two questions are settled, Phase C should remain documented cleanly as a **certified workbench milestone (`v0.2.0-workbench`)** rather than rushed into a separate paper.
