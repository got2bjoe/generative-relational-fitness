# Phase F Technical Report: Generative Valuation, Compositional Emergence & Independent Verification

**Date:** 2026-12-06  
**Preserved Immutable Artifacts:** `papers/`, `submissions/`, `LICENSE_PENDING.md`, `CITATION.cff`, `experiments/requirements.txt`, `experiments/grf_workbench.py`, and all Phase A–E certificates and proof documents remain **100% unmodified**.  
**Phase F Scripts & Pure-Stdlib Verifier:** [`experiments/phase_f_audit_and_quotients.py`](../experiments/phase_f_audit_and_quotients.py), [`experiments/phase_f_valuation_and_duality.py`](../experiments/phase_f_valuation_and_duality.py), [`experiments/phase_f_ghostworld_442.py`](../experiments/phase_f_ghostworld_442.py), [`experiments/verify_phase_f_certificates.py`](../experiments/verify_phase_f_certificates.py) (zero third-party imports).

---

## Executive Summary (Plain English + Honest Verdict)

Phase F tackled the central open problem left by Phase E: **how quantitative probabilities and operational duality might emerge from a qualitative generative relation $G \subseteq C \times E \times C$**, while independently auditing every Phase E theorem and probing 4-setting simultaneous Ghostworld.

Here are the main findings:
1. **Task F1 (Independent Audit of Phase E — All Core Math Verified, Two Crucial Qualifications/Corrections Issued):**
   - **Confirmed:** Theorem E1.1 ($\mathrm{GW}_1^{\text{sim},(3,3,2)} = \mathcal{L}^{(3,2)}$ covers all `684` facets across `36` positivity + `72` CHSH + `576` $I_{3322}$ orbits under the `4,608`-element Bell group), Theorem E1.2 (`cond-C` domain bounded explicitly to one-wing-valid outer NBFs, with homogeneous zero-sector check), and Theorem E2.1 (`2 != 3` Bidisk).
   - **Tightened:** Theorem E2.2 upgraded from $\dim \ge 6$ to **exact equality $\dim = 6 \neq 5$** via the `3` necessary tangent constraints at $(0,0)$.
   - **Corrected:** `RCA-1`–`RCA-5` were **not** proved mutually 4-vs-1 independent in Phases D–E (`RCA-3` follows from `1,2,4,5` under Masanes–Müller 2011; `RCA-1` & `RCA-2` full 4-vs-1 countermodels remain open). **New witness:** Finite-dimensional Quantum–Classical Hybrid $C^*$-algebra $\mathcal{A} = \mathbb{C} \oplus M_2(\mathbb{C})$ (`dim 25 = 5 x 5`, CNOT purity `0.50`) cleanly proves `RCA-5` independent of `{1,2,3,4}`!
2. **Task F2 (Generative Valuation):** Bare qualitative order cannot determine numbers (Theorem F2.1 nonlinear reparametrization residuals `0.2812`, `0.1745`), and incompatible articulations ($M_3$ lattice, Theorem F2.2) block global Boolean additivity, forcing **context-indexed frame valuations**. Deriving real-valued sum/product probability calculus from `G` requires explicit **Knuth–Skilling / Aczél functional-equation axioms (`V1`–`V7`)**: dropping `V7` admits the **tropical max-plus semiring**, while dropping `V4` admits **associative noisy-OR**. Even `V1`–`V7` alone still leave convex mixture closure and finite tomographic rank unstated.
3. **Task F3 (Five-Tier Duality Hierarchy):** Strictly separates Tier 1 (Galois polarity) $\subsetneq$ Tier 2 (operational bilinear pairing) $\subsetneq$ Tier 3 (bipolarity / NRH $\mathcal{E} = C^*$, separated by an explicit full-rank `dim=4` restricted-effect $L_3$ model) $\subsetneq$ Tier 4 (Strong Self-Duality, separated by Boxworld, 4D Bidisk, 8D $L_2\otimes_{\min} L_2$) $\subsetneq$ Tier 5 (dynamically preserved pairing, separated by $\Delta_d$, $C_5$, and $\mathbb{C}\oplus M_2(\mathbb{C})$).
4. **Task F4 (4-Setting Simultaneous Ghostworld):**
   - **Theorem F4.1:** Proves with an **exact 10-line zero-solver algebraic contradiction** that Phase E's rational box $P^* \in \mathrm{GW}_1^{\text{sim},(4,4,2)}$ ($I_{4422} = 1/4$) lies strictly **outside** Almost-Quantum $\tilde{\mathcal{Q}}^{(4,4,2)}$, and cross-checks in `CLARABEL`/`SCS` that it **also violates NPA Level 1 ($\mathcal{Q}_1$, $\max\lambda_{\min} \approx -0.005835 < 0$)**—yet every one of its `16` three-setting sub-tables lies inside $\mathcal{L}^{(3,2)}$.
   - **Theorem F4.2:** Exhibits an **exact rational tripartite NRH obstruction** on $\mathrm{GW}_1^{\text{sim-AB},(3,(4,4,2),2)}$ attaining **$W_{442}(P^{**}) = -2/75 < 0$** (`576/576` max & min Farkas dual slacks $\ge 0$, `1,024/1,024` classical vertices in $[0,1]$, `4,184/4,184` exact zero-residual equations in `fractions.Fraction`).
5. **Task F5 (Nondeterministic Congruence Upgrade):** Demonstrates explicitly on $c_1 = a.(b+c)$ vs. $c_2 = a.b + a.c$ synchronized with $O = a.b$ that Phase E's Layer 0 trace equivalence **fails deadlock congruence** (`deadlocks: False vs True`), requiring Park/Milner **strong bisimulation** (or De Nicola–Hennessy refusal testing) for nondeterministic composition. Concludes honestly that GRF integrates established concurrency, lattice, valuation, and GPT reconstruction machinery rather than inventing a new equivalence theorem.
6. **Task F6 (Non-Destructive CI Isolation):** Adds a separate legacy constraint file [`experiments/requirements-legacy-clarabel.txt`](../experiments/requirements-legacy-clarabel.txt) (`clarabel==0.10.0`) so preserved `grf_workbench.py` and `requirements.txt` remain completely untouched and zero mathematical assertions are weakened, while pure-stdlib verifiers run in CI *before* `pip install`.

---

## Generative Valuation & Five-Tier Duality Dependency Graph

```mermaid
flowchart TD
    G["Qualitative Relation G subset C x E x C"] -->|"Strong Bisimulation (Park/Milner) [Restores Congruence]"| Q0["Bisimulation Quotient & Galois Polarity (Tier 1)"]
    Q0 -.->|"FAILS! Thm F2.1 (Monotone Reparam.) + Thm F2.2 (M_3 Lattice)"| ADD["Scalar Additive Context Probability"]
    Q0 -->|"+ V1..V7 Context Frame Axioms (Knuth-Skilling / Aczel)"| VAL["Scalar Context-Indexed Probability Calculus"]
    VAL -.->|"Drop V7: Tropical (max,+); Drop V4: Noisy-OR"| VAL
    VAL -->|"+ Convex Mixtures & Finite Rank (L1b)"| T2["Tier 2: Operational Bilinear Pairing (M = S E^T)"]
    T2 -.->|"FAILS! Restricted-Effect L_3 (rank 4, E != C*)"| T3["Tier 3: Convex-Cone Bipolarity & NRH (E = C*)"]
    T2 -->|"+ No-Restriction Hypothesis (NRH)"| T3
    T3 -.->|"FAILS! Boxworld, Bidisk GL(5), L2 x_min L2 GL(9)"| T4["Tier 4: Strong Self-Duality (G(C) = C*)"]
    T3 -->|"+ 2-Frame Bit-Symmetry (Muller-Ududec 2012)"| T4
    T4 -.->|"FAILS! Delta_d, Pentagon C_5, Hybrid C (+) M_2(C)"| T5["Tier 5: Dynamically Preserved Pairing (T^T G T = G, RCA-2+5)"]
    T5 -->|"+ Local Tomography (RCA-4) & Finite Dim"| CQT["Complex Quantum Theory (C-QT)"]
```

| Arrow / Separation | Status | Explicit Witness / Missing Premise | Prior-Art Attribution |
|---|---|---|---|
| Trace $\sim_{\text{tr}} \to$ Congruence | **Refuted (Nondet.)** | $a.(b+c)$ vs. $a.b+a.c$ under $\parallel a.b$ | Milner (1980); Park (1981); De Nicola–Hennessy (1984) |
| Tier 1 (Galois) $\to$ Tier 2 (Valuations) | **Fails Alone** | Nonlinear monotone maps + $M_3$; requires `V1–V7` + mixtures | Birkhoff (1940); Aczél (1966); Knuth–Skilling (2012) |
| Tier 2 $\to$ Tier 3 (NRH) | **Refuted** | Full-rank `4D` restricted octahedral $L_3$ effect subcone | Ludwig (1985); Chiribella et al. (2010) |
| Tier 3 $\to$ Tier 4 (Strong Self-Duality) | **Refuted** | $C_\square$, 4D Bidisk (`GL(5)`), 8D $L_2\otimes_{\min} L_2$ (`GL(9)`, exact `6!=5`) | Barker–Foran (1976); Müller–Ududec (2012) |
| Tier 4 $\to$ Tier 5 (Dynamic Entangling) | **Refuted** | Classical $\Delta_d$, Pentagon $C_5$, Hybrid $\mathbb{C}\oplus M_2(\mathbb{C})$ (`RCA-5` fail) | Masanes–Müller (2011); Barnum et al. (2014) |

---

## Comprehensive Prior-Art Audit (Task F1 / F2 / F3 / F4 / F5)

- **Process Algebra & Equivalence Lattices:** Trace, failure/refusal, and bisimulation congruence hierarchies are classical results of Milner (*CCS*, 1980), Park (1981), De Nicola & Hennessy (1984), van Glabbeek (1990), and Larsen & Skou (1991). Operational quotienting into state–effect dual pairs follows Ludwig (1985), Hardy (2001), and Chiribella–D'Ariano–Perinotti (2010), plus Chu/Galois constructions (Birkhoff 1940; Barr 1979; Ganter & Wille 1999).
- **Valuation Foundations:** Cox (1946), Aczél (*Lectures on Functional Equations*, 1966), Knuth & Skilling (*Axioms* 2012), and Halpern (*Reasoning about Uncertainty*) already determine when lattice valuations yield probability versus possibilistic/tropical semirings.
- **Ghostworld / Shareability Hierarchies & Bell Facets:** Complete `(3,3,2)` facets are due to Śliwa (2003) and Collins–Gisin (2004); $k$-copy symmetric nonsignalling extensions were introduced by Lang, Vértesi, & Navascués (2014, *J. Phys. A* 47, 424029) and analyzed against IC by Pompili & Weilenmann (Oct 2026, `arXiv:2610.06604`). Our Phase F4 contribution adds the exact-rational `(4,4,2)` $\mathcal{Q}_1$/$\tilde{\mathcal{Q}}$-separation with complete `(3,3,2)` blindness (Theorem F4.1) and the solver-free rational tripartite NRH obstruction $W_{442} = -2/75$ (Theorem F4.2).

---

## Strict 5-Category Epistemic Classification

| Category | Item | Exact Evidence & File |
|---|---|---|
| **1. New Theorems / Original Certified Results** | **Theorem F4.1 (Zero-Solver Algebraic Post-$\tilde{\mathcal{Q}}$ Proof + $\mathcal{Q}_1$ Violation + 3-Setting Blindness):** Exact $P^* \in \mathrm{GW}_1^{\text{sim},(4,4,2)} \setminus \mathcal{Q}_1$ (`Q_1 max min-eig = -0.005835`), `10`-line zero-pattern proof of $P^* \notin \tilde{\mathcal{Q}}$, all `16/16` `(3,3,2)` subtables classical | [`proofs/ghostworld_442_obstruction.md`](../proofs/ghostworld_442_obstruction.md), [`experiments/verify_phase_f_certificates.py`](../experiments/verify_phase_f_certificates.py) |
| | **Theorem F4.2 (Exact Rational Tripartite Simultaneous-AB 4-Setting Ghostworld Obstruction):** Farkas duals `-6 <= I_4422 <= 1/4` (`576/576` slacks $\ge 0$) + primal $(Q_{AB}^{**}, Q_C^{**})$ (`4,184/4,184` zero-residual equalities) attaining $W_{442}(P^{**}) = -2/75 < 0$ | [`experiments/phase_f_gw1_certificates.json`](../experiments/phase_f_gw1_certificates.json), [`experiments/verify_phase_f_certificates.py`](../experiments/verify_phase_f_certificates.py) |
| | **Theorem E2.2 Exact Equality Upgrade (`dim == 6 != 5`):** SymPy rank-3 tangent obstruction tightening `C_max` exposed dual face dimension on $L_2 \otimes_{\min} L_2$ | [`experiments/phase_f_audit_and_quotients.py`](../experiments/phase_f_audit_and_quotients.py) |
| | **New `RCA-5` Independence Witness ($\mathbb{C} \oplus M_2(\mathbb{C})$):** Passes `RCA-1..4` (`dim 25 = 5x5`, CNOT purity `0.50`, SSD), fails `RCA-5` ($\{p_0\} \sqcup S^2$) | [`proofs/phase_e_independent_audit_and_quotients.md`](../proofs/phase_e_independent_audit_and_quotients.md) |
| **2. Reproduced / Synthesized Literature** | `L^{(3,2)}` `684` facets; `a.(b+c)` vs `a.b+a.c` trace vs bisimulation congruence; $M_3$ non-distributive lattice; tropical `(max,+)` & noisy-OR semiring countermodels; Tier 2 vs 3 restricted $L_3$ model | [`experiments/phase_f_audit_and_quotients.py`](../experiments/phase_f_audit_and_quotients.py), [`experiments/phase_f_valuation_and_duality.py`](../experiments/phase_f_valuation_and_duality.py) |
| **3. Numerical Cross-Solver Observations** | `CLARABEL`/`SCS` agreement on $P^* \notin \mathcal{Q}_1$ (`-0.005835`), $\max_{\mathcal{Q}_1} I_{4422} = 0.5385$, and $\max_{\tilde{\mathcal{Q}}} I_{4422} = 0.168008 < 1/4$ | [`experiments/phase_f_ghostworld_442.py`](../experiments/phase_f_ghostworld_442.py) |
| **4. Open Problems & Unresolved Questions** | **(a)** Full 6-party simultaneous 4-setting `(3,(4,4,4),2)` NRH behavior; **(b)** Composite 4-vs-1 independence of `RCA-1` and `RCA-2` individually; **(c)** Whether any *genuinely non-GPT* single principle generates convex probabilities + strong self-duality from $G$ alone | Explicitly preserved as open |
| **5. Conceptual / Methodological Takeaways** | GRF provides a structured **philosophical and architectural integration** (connecting relational congruence, valuation theory, and GPT duality tiers), **not** an empirical deviation from $\mathbb{C}$-QT or an ab-initio replacement of Cox/Knuth–Skilling/GPT axioms | Strictly separated from deductive claims |
