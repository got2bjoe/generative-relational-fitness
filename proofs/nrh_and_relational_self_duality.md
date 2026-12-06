# Tripartite GPT No-Restriction Hypothesis Obstruction & Assessment of Relational Self-Duality (E4f)

This note documents our cross-solver reproduction of **Sainz, Guryanova, Acín, & Navascués (2018)**, *"Almost quantum correlations violate the no-restriction hypothesis"*, *Physical Review Letters* **120**, 200402 (`arXiv:1707.02620`), implemented in [`experiments/phase_c_nrh_tripartite.py`](../experiments/phase_c_nrh_tripartite.py), and evaluates the central Phase C question for GRF candidate principle **E4f**:

> *Can the admissibility of a relationship be constrained by the admissibility of its own possible evaluations, without presupposing the mathematical structure we are trying to derive?*

In plain English: if a physical theory allows certain bipartite experiments to be wired together into a bigger "meta-experiment" on a third system (as demanded by the **No-Restriction Hypothesis**), that composed meta-experiment must always give valid probabilities between $0$ and $1$. Sainz et al. proved that for Almost-Quantum correlations ($\tilde{\mathcal{Q}}$), wiring two valid bipartite tests together produces a tripartite test whose minimum over Almost-Quantum correlations drops **below zero**! Thus Almost-Quantum correlations cannot come from any complete self-dual theory. However, as we show below, self-duality **alone** is still not enough to isolate Quantum Mechanics, because classical physics and maximally nonlocal "boxworld" are also self-dual.

---

## 1. Computational Reproduction of Sainz et al. (2018)

From Eqs. (5) and (6) of Sainz et al. (*PRL* **120**, 200402), we construct bipartite normalized Bell functionals (NBFs) $U_{0|0}, U_{0|1}$ on $(2,3,2)$ and $V$ on $(2,2,2)$.

### 1.1 Finite-Precision Rounding vs. Strictly Valid Bipartite NBFs
- Evaluating the published 4-decimal coefficients directly across $\tilde{\mathcal{Q}}$ via `CLARABEL` and `SCS` reveals tiny numerical rounding artifacts at $10^{-6}$–$10^{-5}$ (`U_{0|1}` max `1.0000207`, `V` min `-2.5e-6`).
- Defining the rational rescaled functionals $f^{\text{strict}} := (f + 10^{-4}) / (1 + 2.5 \times 10^{-4})$ restores strict NBF bounds strictly inside $(0, 1)$ across both independent solvers:
  - $U_{0|0}^{\text{strict}}$ (exact wiring): $\min = 0$, $\max = 1$ (agree to $< 3 \times 10^{-9}$).
  - $U_{0|1}^{\text{strict}}$ on $\tilde{\mathcal{Q}}_{(2,3,2)}$ (`16x16` SDP): $\min \approx +0.0001156$, $\max \approx +0.9998708$ (`CLARABEL` vs. `SCS` agree to $< 6 \times 10^{-6}$).
  - $V^{\text{strict}}$ on $\tilde{\mathcal{Q}}_{(2,2,2)}$ (`9x9` SDP): $\min \approx +0.0000975$, $\max \approx +0.9998174$ (`CLARABEL` vs. `SCS` agree to $< 2 \times 10^{-5}$).

### 1.2 Tripartite NBF Composition & Interior $\tilde{\mathcal{Q}}$ Violation
Under the **No-Restriction Hypothesis (NRH)**—that every mathematically valid positive evaluation on states is a physically allowed effect—any bipartite complete NBF pair $\{U_{0|\xi}, U_{1|\xi} = 1 - U_{0|\xi}\}$ defines a valid binary instrument $\xi \mapsto (\mathbf{u}_{0|\xi}, \mathbf{u}_{1|\xi}) \in \mathcal{E}_{AB}$ on $A\text{-}B$, which can be fed into another valid bipartite NBF $V$ on $(AB)\text{-}C$ to yield a tripartite NBF $W^{\text{strict}}(a,b,c,x,y,z)$ satisfying $0 \le W^{\text{strict}}(p) \le 1$.

Our executable check on the `48x48` tripartite AQ SDP (`274` free moments) confirms in [`experiments/phase_c_nrh_results.json`](../experiments/phase_c_nrh_results.json):
- **Classical local polytope check (exhaustive over all 256 deterministic vertices):** $\min_{p \in \mathcal{L}} W^{\text{strict}}(p) = +0.010308 \ge 0$, $\max_{p \in \mathcal{L}} W^{\text{strict}}(p) = +0.999150 \le 1$.
- **Tripartite AQ optimization (`replace_V_party_1`, matching Sainz et al.'s $-0.0033$):** Both `CLARABEL` and `SCS` yield $\min_{p \in \tilde{\mathcal{Q}}} W^{\text{strict}}(p) = -0.0030889 < 0$ (agreement $< 10^{-8}$).
- **Strictly interior positive-definite $\tilde{\mathcal{Q}}$ witness:** Mixing the optimizer $\Gamma^*$ with weight $\eta = 10^{-4}$ toward the uniform box $\Gamma_{\text{unif}}$ constructs an interior tripartite behavior $p_{\text{feas}}$ with:
  $$\lambda_{\min}(\Gamma_{\text{feas}}) \approx 7.38 \times 10^{-7} > 0, \quad \min p_{\text{feas}} \approx 6.99 \times 10^{-3} > 0, \quad W^{\text{strict}}(p_{\text{feas}}) = -0.0030435 < 0.$$
  Even after rescaling away finite-precision rounding and stepping strictly inside the PSD moment cone, **Almost-Quantum correlations violate NRH composition.**

---

## 2. Explicit Distinction: Phase B Dual Hyperplane vs. Tripartite NRH Theorem

It is mathematically critical not to conflate two distinct objects in this repository:

| Feature | Phase B Bipartite Dual Hyperplane (`phase_b_composition.py`) | Sainz et al. (2018) Tripartite NRH Obstruction (`phase_c_nrh_tripartite.py`) |
|---|---|---|
| **Scenario** | Bipartite $(2,2,2,2)$ | Tripartite $(3,(3,3,2),2)$ composed from $(2,3,2)$ & $(2,2,2)$ |
| **Mathematical object** | Supporting hyperplane $\Phi(P) = U_{\text{cert}} - W(P) \ge 0$ separating $\mathcal{Q}_2$ from $P_{\text{cert}}$ | Composition identity $W = V \circ (U_{0|\xi}, C)$ of valid NBFs inside $\tilde{\mathcal{Q}}$ |
| **What it proves** | $P_{\text{cert}} \notin \mathcal{Q}_2$ via convex duality of $\mathcal{Q}_2$; gives a Hilbert-independent *witness* separating $\mathcal{Q}_2$ from $\tilde{\mathcal{Q}}$, **not** an intrinsic impossibility proof for $\tilde{\mathcal{Q}}$ | **No GPT obeying NRH ($\mathcal{E} = \mathcal{S}^*$) can reproduce (or even closely approximate) $\tilde{\mathcal{Q}}$** |

Phase B's dual hyperplane showed what an admissible-effect boundary *looks like* around $P_{\text{cert}}$; only Sainz et al.'s tripartite wiring contradiction proves that an NRH-obeying GPT genuinely forbids $\tilde{\mathcal{Q}}$.

---

## 3. Critical Evaluation of E4f: What Can Relational Self-Duality Derive?

Return to our core GRF question:
> *Can the admissibility of a relationship be constrained by the admissibility of its own possible evaluations, without presupposing quantum structure?*

### 3.1 Where E4f Succeeds
As an admissibility filter across our candidate hierarchy:
- **Kills PR/boxworld? NO.** (See §3.2 below!)
- **Kills $\tilde{\mathcal{Q}}$? YES.** NRH (`E4f`) strictly excludes the Almost-Quantum set $\tilde{\mathcal{Q}}$, succeeding precisely where $\text{LO}^2$ (`E4b`), repeatable sequential updates (`E4d-1`), and single-scenario / $(2,2,2,2)$ Alice$\to$Bob $\mathrm{IC}_\infty$ (`E4e` / $P_{\text{AQ-IC}}$) fail. Moreover, NRH does *not* assume Hilbert spaces, inner products, Born rules, or $9 \times 9$ Gram positivity upfront—it states an operational closure principle (*self-duality / completeness of evaluations*: every normalized functional that respects the state cone is an allowed evaluation context).

### 3.2 Negative Finding: NRH Alone Does Not Single Out $\mathcal{Q}$
By simple convexity and duality, **NRH is satisfied by at least three fundamentally different correlation theories**:
1. **Classical probability theory ($\mathcal{L}$):** State spaces are finite simplices $\Delta_d$; their dual cones are positive hypercubes $[0,1]^d$ with unique deterministic extremal effects and unique classical tensor product $\mathcal{L}$. Classical theories satisfy NRH trivially.
2. **Boxworld ($\mathcal{NS}$):** Local state spaces are generalized $g$-bit polygons/squares, composed via the **minimal tensor product** ($\mathcal{S}_A \otimes_{\min} \mathcal{S}_B$, product effects $\mathcal{E}_{AB}$ only) or **maximal tensor product** ($\mathcal{S}_A \otimes_{\max} \mathcal{S}_B$, all nonsignalling states including PR boxes) dual to product effects! Wait—precisely: if composite states lie in the maximal nonsignalling tensor product $(\mathcal{E}_A \otimes_{\min} \mathcal{E}_B)^*$ and allowed composite effects form its dual, **that GPT satisfies NRH ($\mathcal{E} = \mathcal{S}^*$) while generating all of $\mathcal{NS}$**, including PR boxes ($S = 4$).
3. **Quantum mechanics ($\mathcal{Q}$):** $\mathcal{S} = \{ \rho \ge 0, \operatorname{Tr}\rho = 1 \}$ is self-dual with $\mathcal{E} = \{ 0 \le E \le I \}$, composite systems satisfy local tomography and NRH.

**Conclusion (Negative Result):** NRH (`E4f`) by itself **cannot derive quantum theory or rule out super-quantum nonsignalling boxes like PR boxes ($S=4$)**. Self-duality of state and evaluation spaces is *compatible* with $\mathcal{L}$, $\mathcal{Q}$, and $\mathcal{NS}$, while *incompatible* with $\tilde{\mathcal{Q}}$.

### 3.3 Comparison with Established GPT Reconstructions & Open Phase D Target
In the quantum-foundations literature (Hardy 2001; Chiribella, D'Ariano, & Perinotti 2011; Masanes & Müller 2011; Barnum, Müller, & Ududec 2014), NRH (or the closely related *self-duality / strong symmetry* of pure states) isolates Hilbert-space quantum mechanics **only when paired with additional structural axioms**:
- **Local tomography** (composite states are determined by local correlations—note that in Boxworld $\mathcal{NS}$, local tomography *holds* for the max-tensor GPT, yet continuous reversible dynamics fail!),
- **Continuous reversible transformations** / bit-symmetry / purity preservation / **Purification** (eliminating both classical $\mathcal{L}$—which lacks continuous pure-state transitions—and Boxworld $\mathcal{NS}$—which has only trivial finite symmetry groups and lacks purification).

**Sharpest Next Mathematical Question (for Future Phase D, NOT Yet Solved):**
Sainz et al. (2018) ended with an open question directly sharpened by Pompili & Weilenmann (2026):
> *Can **NRH + Information Causality** (eliminating Boxworld $\mathcal{NS}$ via IC and eliminating $\tilde{\mathcal{Q}}$ via NRH)—or **NRH + a GRF relational composition rule**—single out a theory inside $\mathcal{Q}$, or do Pompili & Weilenmann's Ghostworld GPTs $\mathrm{GW}_n$ also satisfy NRH?*

Notice that checking whether $\mathrm{GW}_1$ (`arXiv:2610.06604`, Appendix A) obeys or violates tripartite NRH (using the exact linear/polytope NBF composition machinery) is a concrete, well-posed computational test that does not presuppose Hilbert space. For now, **GRF has reproduced established obstructions and certified new intersection witnesses inside $(2,2,2,2)$, but has NOT yet discovered a new theorem isolating $\mathcal{Q}$.**
