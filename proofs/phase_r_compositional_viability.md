# Formal Proofs: Phase R — Compositional Viability and Emergent Physical Constraints in GRF World

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Governing Charter:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](../docs/FOUNDATIONAL_RESEARCH_CHARTER.md) (strictly secular mathematical and philosophical terminology; all earlier manuscripts, Phase A–Q proofs, and dual-scope licenses remain untouched).  
**Machine-Checked Kernel Modules:** [`lean/GRF/CompositionalViability.lean`](../lean/GRF/CompositionalViability.lean), [`lean/GRF/OperationalQuotientSensitivity.lean`](../lean/GRF/OperationalQuotientSensitivity.lean), [`lean/GRF/EmergentCorrelationBounds.lean`](../lean/GRF/EmergentCorrelationBounds.lean).  
**Unified Pure-Stdlib Suite:** [`experiments/phase_r_unified_grf_world.py`](../experiments/phase_r_unified_grf_world.py) → [`experiments/phase_r_results.json`](../experiments/phase_r_results.json).

---

## R1 — Constitutive Viability Under Composition & Robustness Hierarchy

### Theorem R1.1 (`r1_product_viability_iff`, `0` axioms)
For any two systems `G1 : GRFSpace W1 P1`, `G2 : GRFSpace W2 P2` and inhabited subsets `S1 : W1 → Prop`, `S2 : W2 → Prop`:
$$\mathrm{ViableKernel}\,(\mathrm{ProdGRF}\,G_1\,G_2)\,(S_1 \times S_2) \iff \mathrm{ViableKernel}\,G_1\,S_1 \land \mathrm{ViableKernel}\,G_2\,S_2.$$

### Theorem R1.2 & Counterexample CE24 (`r1_coupled_viability_iff_shared_witness`, `r1_ce24_individually_viable_fails_coupled_composition`, `0` axioms)
1. Under interface coupling `C : P1 → P2 → Prop`, `ViableKernel (CoupledGRF G1 G2 C) R` holds **if and only if** every `(w1, w2) ∈ R` admits simultaneous transitions `(p1, p2)` satisfying `C p1 p2` that remain in `R`.
2. **CE24:** `G_onlyFalse` and `G_onlyTrue` are individually universally viable (`ViableKernel` everywhere), yet under equality coupling `(· = ·)` their coupled composition has **zero** admissible futures (`¬ HasFuture`). Individual viability does not imply coupled compositional viability.

### Theorem R1.3 & Counterexample CE25 (`r1_robust_viability_strict_hierarchy`, `r1_ce25_weak_viability_fails_independent_intervention`, `0` axioms)
For disturbed systems `InterGRF W P D`:
$$\mathrm{RobustInv}\,I\,S \subsetneq \mathrm{DiscrimViable}\,I\,S \subsetneq \mathrm{WeakViable}\,I\,S.$$
- `I_fragile` satisfies `WeakViable` (`d = false`) yet fails `DiscrimViable` at `d = true`.
- `I_adaptive` satisfies Aubin–Cardaliaguet `DiscrimViable` (`p = d`) yet fails `RobustInv` (`p = !d`).

### Theorem R1.4 (`r1_diff_viability_strictly_stronger_and_min_cardinality`, `0` axioms)
Differentiated viability (`DiffViableKernel`: viable + locally differentiating everywhere + `≥ 2` distinct `ObsEquiv` roles) strictly implies `ViableKernel`, forces nontrivial carriers (`|W| ≥ 2` and `|P| ≥ 2`), and excludes trivial loop `G_unit : GRFSpace Unit Unit`.

---

## R2 — Unified Operational Realization, Sensitivity & Quotient Invariance

### Theorem R2.1 & Counterexample CE27 (`r2_bisimulation_preserves_viability_kernel`, `r2_ce27_coarse_quotient_breaks_viability_invariance`, `0` axioms)
1. Any relational forward simulation/bisimulation `R` preserves viability kernels (`ViableKernel G S → ViableKernel G (SatR R S)`).
2. **CE27:** In `coarse3` (`0 → 0`, `1 → 2`, `2` sink), `0` and `1` are 1-step `ObsEquiv` in `RoleQuot`, yet `{0}` is viable while `1` belongs to **zero** viability kernels.

### Unified 7-Case `GRF-Core` Sensitivity & Derived Graph Measurements (`phase_r_unified_grf_world.py`)
1. **`P3_n4`:** `12` reachable, `4` sinks, `8` viable, `4` diff-viable (`1/2`).
2. **`P3_n5`:** `41` reachable, `12` sinks, `29` viable, `23` diff-viable (`23/29`).
3. **Seed invariance (`P4_n5`, `C4_n5`, `Star4_n5`):** All three yield identical `(38, 11, 27, 23)`—demonstrating invariance of the **`23`-state differentiated viability kernel** across all `n = 4` seeds.
4. **Spawning ablation (`P3_n5_no_spawn`):** `(3, 1, 2, 0)`—without variable-carrier mediator spawning, differentiated viability on `P_3` collapses to **`0`**.
5. **Drain ablation (`P3_n5_no_drain`):** `(29, 0, 29, 23)`—removing cut-edge drains eliminates all sinks while leaving both the `29`-state and `23`-state kernels unchanged.
6. **Derived bipartite measurement `local_probe` (zero external response functions):**
   - Over disjoint commuting 6-node graphs (`E_{AB} = ∅`), both measurement orders commute identically and `CHSH = -1` (`|CHSH| ≤ 2`).
   - Over the coupled path `P_6` (`E_{AB} = {(2,3)}`), `local_probe` produces emergent non-commutativity (`(1, 1)` in `A→B` vs. `(0, 1)` in `B→A` at setting `(1, 1)`) AND emergent signaling (`a_{BA}|y=0 = 1 != 0 = a_{BA}|y=1`).

---

## R3 — Emergent Correlation Bounds & BS09 Wiring Non-Closure (`CE26`)

### Theorem R3.1 (`r3_commuting_local_grf_forces_classical_chsh_le_two`, `['propext', 'Quot.sound']`)
Every nonnegative integer-weighted ensemble `ws` over commuting local deterministic GRF strategies obeys `-(2 * W) ≤ S ≤ 2 * W` unconditionally for arbitrary ensemble lengths.

### Counterexample CE26 (`r3_ce26_intermediate_correlated_cut_not_wiring_closed`, `['propext', 'Quot.sound']`)
Two-copy parity wiring preserves non-signaling structure and amplifies correlated PR mixtures beyond Tsirelson in a single step:
- **All-scale strict amplification (`ε(2 - ε)` algebra):** For any `0 < p < D`, `D * p < 2 * D * p - p * p < D * D`.
- **Concrete witness (`p_0 = 414, D_0 = 1000`):** Starts at `CHSH_0 = 707/250 = 2.828 < 2√2`, jumps in ONE step to `414151/125000 = 3.313208 > 2√2`, and reaches `~3.9722` by step `3`, proving **no intermediate cutoff on that correlated noisy-PR family is closed under wirings**.
- **Phase S1 Attribution Erratum (2026-12-06):** Algebraic theorem `r3_ce26_intermediate_correlated_cut_not_wiring_closed` (`ε' = ε(2 - ε)`) is mathematically valid and is realized operationally on the biased deterministic-local family `ε PR + (1 - ε) P_{11}` under flipped parity wiring; Equations 5–6 of Brunner & Skrzypczyk (2009, *PRL* 102, 160403) on symmetric correlated noise `P_C` instead yield `ε' = ε(3 - ε)/2` (`CHSH_1 = 767651/250000 = 3.070604 > 2√2`). Both recurrences are proven on 16-entry distributions in [`proofs/phase_s_structural_closure.md`](phase_s_structural_closure.md) §S1 (`GRF/DistillationAndSymmetry.lean`), and `local_probe` above is upgraded to permutation-invariant `AllClose` and `SymProbe` (`CE28`).

### Theorem R3.2 (`r3_inner_product_forbids_positive_correlated_facet`, `['propext', 'Quot.sound']`)
For ALL finite dimensions `d` simultaneously, normalized Euclidean inner-product vectors (`‖u_x‖² = ‖v_y‖² = D`) satisfying `⟨u_0, v_0⟩ = ⟨u_0, v_1⟩ = ⟨u_1, v_0⟩ = D` force `u_1 = v_1` and `⟨u_1, v_1⟩ = D` (`CHSH = 2`), explaining why quantum inner-product geometry forbids `ε > 0` on the correlated PR facet and escapes `CE26` distillation.

---

## R4 — Strict 4-Category Originality & Literature Audit

1. **Established Mathematics (Reproduced / Formalized in Choice-Free Lean 4):** Aubin (1991) & Cardaliaguet (1996) viability / discriminating / robust invariance hierarchy; Milner/Park relational bisimulation preservation of safety/viability; Bell–CHSH convex local polytope bound (`|CHSH| ≤ 2`); Brunner–Skrzypczyk (2009) parity-wiring distillation `ε ↦ ε(2 - ε)` and Tsirelson's Euclidean inner-product rigidity (`CHSH ≤ 2√2`).
2. **Novel Cross-Domain Synthesis:** Bridging Aubin–Cardaliaguet viability kernels directly with bisimulation/quotient equivalence (`RoleQuot` vs. `CE27`), variable-carrier graph rewriting (`GRF-Core`), and wiring/correlation taxonomy inside one minimal ternary incidence formalism (`Fit : W → P → W → Prop`).
3. **Genuine New GRF Theorems & Machine-Checked Certificates:** Exact `0`-choice Lean 4 theorems separating `DiffViableKernel` from `ViableKernel` (`r1_diff_viability_strictly_stronger_and_min_cardinality`, `r1_product_viability_iff`, `r1_coupled_viability_iff_shared_witness`, `CE24–CE27`, all-dimension `r3_inner_product_forbids_positive_correlated_facet`), plus the pure-stdlib invariance & ablation certificates (`23`-state differentiated kernel across `P4_n5, C4_n5, Star4_n5` vs. `0` without spawning, and non-tuned derived signaling/order asymmetry on `P_6`).
4. **Open Conjectures / Limitations:** Complete asymptotic characterization of `GRF-Core` differentiated viability kernels for unbounded `n > 5`, and classification of ALL intermediate non-signaling correlation subsets under multi-party patch-gluing beyond `(2,2,2,2)` CHSH.
