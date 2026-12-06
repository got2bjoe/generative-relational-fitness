# Phase F1 & F5 — Independent Audit of Phase E & Quotient Congruence

In plain English: Before moving forward, Phase F1 audited every mathematical claim from Phase E from scratch—without importing any Phase E code—to check whether any shortcuts, hidden domain gaps, or overstatements slipped in. Phase F5 then checked what happens to Phase E's qualitative quotient when systems have **nondeterministic branching** (two paths sharing the same visible label `a` leading to different future choices).

All results are verified independently in [`experiments/phase_f_audit_and_quotients.py`](../experiments/phase_f_audit_and_quotients.py) (`phase_f_audit_results.json`).

---

## 1. Independent Verification & Corrections to Phase E

### 1.1 Theorem E1.1 ($\mathrm{GW}_1^{\text{sim},(3,3,2)} = \mathcal{L}^{(3,2)}$) — Audit Verdict: **Confirmed Complete**
- **Bell Facet Completeness (Śliwa 2003; Collins–Gisin 2004):** Independently enumerating all `64` classical vertices of $\mathcal{L}^{(3,2)}$ and acting with the full `4,608`-element Bell symmetry group $G_{\text{Bell}} = ((\mathbb{Z}_2 \wr S_3) \times (\mathbb{Z}_2 \wr S_3)) \rtimes \mathbb{Z}_2$ confirms `36` positivity facets, `72` CHSH facets, and `576` $I_{3322}$ relabeling facets (`684` facets total).
- **Symmetry Invariance & Farkas Verification:** Because single-twin NS and joint non-negativity of $\mathrm{GW}_1^{\text{sim},(3,3,2)}$ are invariant under $G_{\text{Bell}}$, Fine's theorem covers all `72` CHSH facets, and independent reconstruction of the `144`-var system checks the `5`-term Farkas dual in [`phase_e_gw1_certificates.json`](../experiments/phase_e_gw1_certificates.json) with exact zero dual bound and all `144/144` slacks $\ge 0$ in `fractions.Fraction`.

### 1.2 Theorem E1.2 ($\mathrm{GW}_1^{\text{cond-C}}$) — Audit Verdict: **Confirmed Within Exact Stated Domain**
- **Boundary-Zero Measure Check ($p = P_C(c_0, c_1 \mid z_0, z_1) = 0$):** Writing a bipartite NBF $U_{\alpha|\xi}$ *homogeneously* on unnormalized non-negative weights (replacing any constant term $c_0$ by $c_0 \sum_{a,b} P(a,b \mid x_0, y_0)$) guarantees $U^{\text{hom}}_{\alpha|\xi}(0) = 0$ even at conditioning sectors of probability zero, keeping $\tilde{Q}_C \ge 0$ well-defined without dividing by $0$.
- **Exact Domain Qualification:** Closure holds strictly for outer NBFs $V$ valid on the *one-wing* set $\mathrm{GW}_1^{C\text{-only}}$ (including $V_{\text{CHSH}}$ and $V_{I_{3322}}$ for any $m_C \ge 2$). We explicitly do **not** extend Theorem E1.2 to hypothetical outer functionals valid only on strictly smaller two-wing sets unless one-wing = two-wing equality is established in that setting.

### 1.3 Theorems E2.1 & E2.2 (Exposed-Face `GL` Obstructions) — Audit Verdict: **Confirmed & Tightened**
- Re-derived independently: 4D Bidisk $C(\mathbb{D}_2\times\mathbb{D}_2) \subset \mathbb{R}^5$ has exposed dual face dimensions `2` (for $C$ rays) vs. `3` (for $C^*$ rays).
- **Tightening of Theorem E2.2 (`>= 6` upgraded to Exact Equality `dim == 6`):** Because any $M \in C_{\max} = L_2 \otimes_{\max} L_2$ annihilating $v(0)\otimes w(0)$ satisfies $f(\alpha, \beta) = v(\alpha)^\top M w(\beta) \ge 0$ on all $S^1 \times S^1$ with $f(0,0) = 0$, $(0,0)$ must be a smooth minimum, forcing three linearly independent linear constraints on $\mathbb{R}^9$: $f(0,0) = 0$, $\partial_\alpha f(0,0) = 0$, $\partial_\beta f(0,0) = 0$ (Jacobian rank `3` verified in SymPy). Thus $\dim \le 9 - 3 = 6$, which with the `6` independent matrices in $C_{\max}$ establishes **exact exposed-face dimension `6 != 5`**.

### 1.4 Correction to Phase D/E Logical Independence of `RCA-1` – `RCA-5`
Any phrasing suggesting *all five* `RCA` axioms were proved mutually independent in Phases D–E is corrected below:

| Axiom | Full 4-vs-1 Independence Proved? | Status & Witness |
|---|---|---|
| `RCA-1` (Comp. NRH) | **Open** | Almost-Quantum & Marginal $\mathrm{GW}_1$ lack full `RCA-2..5` models; full separation requires a `RCA-2..5` countermodel failing only `RCA-1`. |
| `RCA-2` (Rev. Entangling) | **Partially open** (vs `RCA-1,3,4,5`) | Under local tomography (`RCA-4`), Masanes–Müller forces spin factors $L_d$ ($d\neq 3$ fail `RCA-2`), yet $L_2, L_4$ lack locally tomographic composites satisfying `RCA-1`! |
| `RCA-3` (Strong Self-Duality) | **NO (Not Independent under GPT Smoothness)** | Masanes–Müller (2011) / Hardy (2001): `RCA-1,2,4,5` on finite-dim continuous-reversible locally-tomographic composites *imply* `RCA-3`! |
| **`RCA-4` (Local Tomography)** | **YES — Independent** | **Witness:** Real Quantum Theory ($\mathbb{R}$-QT) passes `RCA-1,2,3,5` and fails only `RCA-4` ($\dim 10 > 9$). |
| **`RCA-5` (Cont. Pure Transitivity)** | **YES — Independent (New Phase F Witness!)** | **Witness:** Quantum–Classical Hybrid $C^*$-algebra $\mathcal{A} = \mathbb{C} \oplus M_2(\mathbb{C})$ (verified in `phase_f_audit_and_quotients.py`: $\dim(\mathcal{A}\otimes\mathcal{A}) = 25 = 5\times 5$, Hilbert–Schmidt SSD, CNOT marginal purity `0.50`, NRH passes, while $\operatorname{ext}(\Omega) = \{p_0\} \sqcup S^2$ is disconnected so `RCA-5` fails!). |

---

## 2. Task F5 — Operational Quotient Congruence for Nondeterministic $G$

In plain English: Phase E's Layer 0 quotient merged two starting contexts $c_1, c_2$ whenever they allowed the same set of future event words (*trace equivalence*). That works cleanly for deterministic systems, **but breaks under parallel composition when nondeterminism is present**.

`phase_f_audit_and_quotients.py` explicitly verifies the classic concurrency counterexample on $c_1 = a.(b + c)$ vs. $c_2 = a.b + a.c$:
1. **Trace Equivalence ($\sim_{\text{tr}}$) Merges Them:** Both have exact trace set $\{\varepsilon, a, ab, ac\}$ (`trace_eq = True`).
2. **Parallel Synchronized Congruence ($\equiv_{\text{ctx}}$) Separates Them:** Synchronizing both in parallel with observer $O = a.b$:
   - $(c_1 \parallel O)$ can perform $a$ and reach state $(s_1, o_1)$, which **always** can proceed with $b$ (**zero deadlocks**: `deadlock_c1 = False`).
   - $(c_2 \parallel O)$ can perform $a$ and nondeterministically land in $(t_2, o_1)$ (only $c$ enabled on $c_2$, only $b$ on $O$), hitting an **immediate deadlock** (`deadlock_c2 = True`)!
3. **Failure/Refusal Equivalence ($\sim_{\text{fail}}$, De Nicola–Hennessy 1984 / CSP)** and **Strong Bisimulation ($\approx_{\text{bisim}}$, Park 1981 / Milner 1980 partition refinement)** both separate $c_1 \not\approx_{\text{bisim}} c_2$, and strong bisimulation is a verified **congruence** for parallel synchronized composition.

### Upgrade & Prior-Art Verdict (F5)
For arbitrary nondeterministic $G \subseteq C \times E \times C$, GRF's Layer 0 relational identity must replace trace equivalence with **strong bisimulation** (or De Nicola–Hennessy testing equivalence for linear-time refusals). Mathematically, this is an **integration of established process-algebra and lattice machinery** (Milner 1980; Park 1981; De Nicola–Hennessy 1984; van Glabbeek 1990; Larsen–Skou 1991; Abramsky–Coecke process theories), *not* a new equivalence theorem invented by GRF.
