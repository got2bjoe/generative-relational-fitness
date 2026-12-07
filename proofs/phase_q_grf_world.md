# Formal Specification & Proofs: Phase Q — GRF World

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Governing Charter:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](../docs/FOUNDATIONAL_RESEARCH_CHARTER.md) (strictly secular mathematical and philosophical terminology; all earlier manuscripts, Phase A–P proofs, and dual-scope licenses remain untouched).  
**Machine-Checked Kernel Modules:** [`lean/GRF/GRFWorldCore.lean`](../lean/GRF/GRFWorldCore.lean), [`lean/GRF/SecondOrderConstitution.lean`](../lean/GRF/SecondOrderConstitution.lean), [`lean/GRF/GRFWorldDynamics.lean`](../lean/GRF/GRFWorldDynamics.lean).  
**Executable Laboratory:** [`experiments/phase_q_grf_world.py`](../experiments/phase_q_grf_world.py) → [`experiments/phase_q_results.json`](../experiments/phase_q_results.json).

---

## 1. Q1 Formal Specification & Primitive Audit

### 1.1 Unavoidable Mathematical Primitives vs. Realization Conveniences
GRF World is founded on **one primitive ternary incidence relation** inside a minimal two-sorted type signature `(W P : Type)`:
$$\mathrm{Fit} : W \to P \to W \to \mathrm{Prop}$$
expressing that enabling relational configuration $w \in W$ admits participation $p \in P$ yielding post-participation configuration $w' \in W$.

| Component | Status in GRF World | Justification / Role |
|---|---|---|
| Carriers `(W, P)` and incidence `Fit w p w'` | **Unavoidable formal primitives** | Necessary inside dependent type theory to distinguish enabling configurations from participations (cf. `m1_empty_participation_no_identities`). |
| Quotient roles `RoleQuot G := Quot (ObsEquiv G)` | **Derived** (`Quot.sound`, `propext`) | Operational identities constituted purely by `Admissible G u p ↔ Admissible G v p`, not pre-existing individual labels (`q1_role_quot_induces_well_defined_admissibility`). |
| Differentiation, Composition, Reconditioning, Viability | **Derived definitions** | `Differentiates`, `CompFit`, `Reconditions`, `ViableKernel`, and `ReachN` unfold directly from `Fit` with zero additional axioms (`[]`). |
| Natural indices `Fin n`, permutation canonization, `n ≤ 5` bound | **Computational conveniences** (`GRF-Core` only) | Used strictly to make finite graph enumeration (`41` isomorphism classes) exhaustively checkable in pure stdlib Python. |

### 1.2 Derived Q1 Theorems (`GRFWorldCore.lean`)
- **`q1_role_quot_induces_well_defined_admissibility` (`['propext', 'Quot.sound']`):** Induces well-defined role-level admissibility `admQ : RoleQuot G → P → Prop` from `Fit` alone.
- **`q1_viable_kernel_union_closed` (`[]`):** Any union of viability kernels is a viability kernel (`ViableKernel G (fun w => S1 w ∨ S2 w)`), constructively grounding the maximal Aubin viability kernel.
- **`q1_viable_kernel_implies_indefinite_continuation` (`[]`):** Any $w$ in a viability kernel admits an $n$-step continuation `ReachN G n w w'` staying inside $S$ for every $n \in \mathbb{N}$.
- **`q1_reconditioning_enlarges_restricts_and_sustains` (`[]`):** Concrete `coreDemo` system proves in one witness that participation can enlarge future admissibility (`w0 →[p0] w1` unlocks `p2`), restrict admissibility (`w1 →[p2] w2` destroys `p1`), and separate a viable kernel `{w0, w1}` from terminal sink `w2`.

---

## 2. Q2 Second-Order Constitution & Counterexamples (`CE20–CE21`)

### 2.1 Theorem Q2.1 (`CE20`: `q2_ce20_closed_second_order_flattens_to_first_order`, `[]`)
Any closed predetermined two-level system `SecondOrderGRF W Φ P` with transition `Step2 : W → Φ → P → W → Φ → Prop` flattens losslessly onto `GRFSpace (W × Φ) P`, preserving transitions, admissibility, and viability kernels identically. Hence **a closed finite meta-rule system is mathematically equivalent to first-order transitions over a larger predetermined product space $W \times \Phi$**.

### 2.2 Substantive Non-Reductions (`Q2.2`, `Q2.3`, `CE21`)
- **`q2_second_order_non_markovian_on_base_carrier` (`[]`):** Relative to the base configuration carrier $W$ alone (`step2Base`), there exists **no** first-order system `G0 : GRFSpace W P` whose admissibility matches `Step2` across conditions $\Phi$ (**genuine non-Markovianity on $W$**, confirmed in `GRF-SecondOrder` on chorded `C_4` where `expand_mode` admits `['close_bridge', 'spawn_mediator']` and `prune_mode` admits `['prune_chord']`).
- **`q2_atemporal_second_order_context_constitution` (`[]`):** Purely atemporal context compatibility `atempCond ctx a b` (`if ctx then a = b else a ≠ b`) flips admissibility purely from outer context without physical clocks or succession.
- **`CE21` (`q2_ce21_open_reconditioning_breaks_static_conservation`, `[]`):** Open variable-carrier spawning `openSpawnGRF : GRFSpace Nat Unit` (`m = n + 1`) sustains indefinite viability `ViableKernel openSpawnGRF (fun _ => True)` while breaking every fixed conserved scalar `m ≠ n`.

---

## 3. Q3–Q5 Dynamical Archetypes, Viability & GPT Comparison (`CE22–CE23`)

### 3.1 Ten-Feature Q3 Emergence Audit (`phase_q_grf_world.py`)
1. **Distinguishable identities:** Native (`RoleQuot G`).
2. **Ordering & counting:** Counting ($\mathbb{N} \hookrightarrow \alpha$) derives under Phase P1 strict monotonicity; weak monotonicity collapses (`CE16`).
3. **Quantitative valuations:** World permits Boolean (`GRF-Bool`), open exponential counting (`1, 2, 4, 8`, `GRF-Count`), non-Archimedean lexicographic pairs (`(0, n) < (1, 0)`, `GRF-Lex`), and normalized fractions (`GRF-Prob`).
4. **Conservation / normalization:** NOT automatic in open carrier-spawning worlds (`CE21`); requires explicit balance closure.
5. **Probability:** Requires Phase P1 strict monotonicity $+$ independent Archimedean comparability (`CE17`) $+$ unit normalization.
6. **Geometry & dimensionality:** Requires NRH $+$ SSD $+$ Local Tomography (`r = 2`, Phase P2).
7. **Causal order asymmetry:** Emerges natively from non-commuting context reconditioning (`36` pairs in `GRF-Core`; `CompFit 0 0 1 2` vs `¬ CompFit 0 1 0 wB` in `CE23`).
8. **Reversible transformations:** Non-generic (`grfOrderSpace` collapses `0, 1 ↦ 2`); requires explicit automorphism restriction.
9. **Nonseparable relationships:** Cut-invariant `R_nand` emerges relationally (Phase N2).
10. **Recursively generative organization:** Emerges inside the Differentiated Viability Kernel (`23` configurations in `GRF-Core`) paired with open carrier rules.

### 3.2 Counterexamples `CE22` and `CE23`
- **`CE22` (`q4_ce22_persistence_and_max_growth_fail_relational_fitness`, `[]`):** Separates differentiated generative viability (`W_viable`, `2` roles + reconditioning) from mere persistence (`W_dead`, zero differentiation), maximal connectivity (`W_clique`, collapses to `1` role; echoed by `K_3, K_4, K_5` cliques in `GRF-Core`), and greedy short-term gain (`W_parasite`, immediate differentiation leads to sink `true`).
- **`CE23` (`q5_ce23_grf_world_separates_from_static_gpt_and_non_commutes`, `[]`):** Proves active GRF World exhibits non-commuting order asymmetry, admissibility reconditioning, many-to-one irreversibility, and deterministic `CHSH = 4` (`recondSign`) without quantum entanglement—strictly outside fixed-effect no-signaling static GPTs.

---

## 4. Primary-Source Literature Comparison & Epistemic Separation

| Related Research Programme | Primary Source(s) | Exact Relationship to GRF World |
|---|---|---|
| **Aubin Viability Theory** | Aubin (1991), *Viability Theory* | GRF World specializes differential inclusions to discrete pure-incidence `ViableKernel` lattices (`q1_viable_kernel_union_closed`) and separates bare viability (`29` states) from differentiated multi-role viability (`24` total / `23` persistent). |
| **Graph Rewriting & Causal Graph Dynamics** | Ehrig et al. (DPO); Arrighi & Dowek (2012) | Unlike fixed external rewrite rules with bounded propagation signals, GRF World pairs unlabeled graph reconditioning with endogenous mode switching (`GRF-SecondOrder`), quotient roles (`RoleQuot`), and `CE20–CE21` open-carrier audits. |
| **Adaptive Coevolutionary Networks** | Gross & Blasius (2008), *J. R. Soc. Interface* 5 | Strips continuous ODEs/time/probabilities down to minimal ternary `Fit` incidence to isolate which constraints emerge prior to real numbers (`Q1–Q3`). |
| **Categorical Process Theories & HOPTs** | Coecke & Kissinger (2017); Kissinger & Uijlen (2019) | Symmetric monoidal categories use typed wires and fixed composition signatures; GRF World models dynamic configuration-dependent admissibility shifts (`CE23`) and fragile-bridge viability bounds (`CHSH_viable = 2` vs unconstrained `4`). |
| **GPT Quantum Reconstructions** | Hardy (2001); CDP (2011); Masanes–Müller (2011); Sainz et al. (2018); Pompili–Weilenmann (2026) | GRF World is strictly more general than static fixed-cone GPTs (`CE23`) and does **not** reproduce $\mathbb{C}$-QT without adding P1+Archimedean probability, NRH, SSD, local tomography ($r=2$), and connected pure-state transitivity / purification. |

**Epistemic Boundary Check:** GRF World is mathematically constructed and proven internally consistent across `3` Core Lean 4 modules (`0` `Classical.choice`) and verified in pure stdlib Python; its operational interpretations (`RoleQuot`, viability bounds, order asymmetry) illuminate relational preconditions of coherence and continuation without asserting physical realization or predicting empirical deviations from $\mathbb{C}$-QT.
