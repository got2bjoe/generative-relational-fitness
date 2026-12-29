# Phase F2 Technical Report — Wisdom Partial Order, Filtering, Open-Ended Rules, Individuation, Disclosure & Atemporal Scope

**Date:** `2026-12-29`  
**Toolchain:** `leanprover/lean4:v4.36.0` (`-DwarningAsError=true`)  
**Lean Modules:** [`lean/GRF/ProcessDiscoveryFoundations.lean`](../lean/GRF/ProcessDiscoveryFoundations.lean) (`33` audited theorems) and [`lean/GRF/F2WisdomIndividuationAndNovelty.lean`](../lean/GRF/F2WisdomIndividuationAndNovelty.lean) (`14` audited declarations; `0` `Classical.choice`, `0` `sorry`, `0` custom axioms)  
**Upstream Dependency:** [`lean/GRF/E2InternalPolarityAndGenerativeInnocence.lean`](../lean/GRF/E2InternalPolarityAndGenerativeInnocence.lean)

---

## 1. Scope & Structure

Phase F2 consolidates the general domain-agnostic evidence-sensitive discovery layer (`GRF.ProcessDiscoveryFoundations`, `33` theorems covering non-collapsing `BranchFiber` / `DomainAccounting`, blind structural contrast, guarded continuation-indexed process individuation, mixed-branch quotient preservation-and-reflection, and asymmetric reciprocal disclosure) and proves `13` additional theorems plus a self-contained constructive pigeonhole lemma (`fin_pigeonhole_succ`) addressing open problems in [`docs/GRF_OPEN_PROBLEMS_AND_FUTURE_RESEARCH.md`](GRF_OPEN_PROBLEMS_AND_FUTURE_RESEARCH.md):

1. **Multi-clause wisdom partial order vs. single proxies (`f2_t1`–`f2_t3`)**
2. **Input-sensitive constant-output informational filters (`f2_t4`–`f2_t5`)**
3. **Open-ended rule creation vs. finite fixed-rule envelopes (`fin_pigeonhole_succ`, `f2_t6`–`f2_t7`)**
4. **Observer-dependent & context-changing process individuation (`f2_t8`–`f2_t9`)**
5. **Asymmetric reciprocal disclosure & cross-level preservation (`f2_t10`–`f2_t11`)**
6. **Atemporal partial-order constraint & grounding vs. set inclusion (`f2_t12`–`f2_t13`)**

## 2. Formal Results (`f2_t1`–`f2_t13` + `fin_pigeonhole_succ`)

| Declaration | Summary | Axioms |
| --- | --- | --- |
| `f2_t1_wisdom_partial_order_and_incomparability` | `WisdomLe` is reflexive, transitive, and antisymmetric over the 5-clause `WisdomProfile` and admits strictly incomparable profiles (no total scalar collapse). | `[]` |
| `f2_t2_five_proxies_fail_to_entail_wisdom` | Links constant-output prediction, compression erasure, `e2_t8` horizon inversion, rigid persistence, and bare admissibility — none entails full five-clause wisdom. | `[propext]` |
| `f2_t3_becoming_across_dissolution_vs_rigid_persistence` | Separates rigid self-persistence (`a = b`) from carrier-dissolving relational continuation (`a ≠ b`). | `[]` |
| `f2_t4_constant_output_filter_separates_conditioning_from_inert_wire` | `normalizingConstFilter` emits constant output while genuinely conditioning internal state (`¬ IsInertWire`). | `[]` |
| `f2_t5_constant_output_filter_insufficient_for_wisdom` | Constant-output filter cannot provide external consequential discrimination required for full wisdom. | `[]` |
| `fin_pigeonhole_succ` | Self-contained constructive pigeonhole lemma (`Fin (k + 1) → Fin k` collides) without `Classical.choice`. | `[propext, Quot.sound]` |
| `f2_t6_open_rule_generation_escapes_finite_fixed_rule_envelope` | Pairwise-distinct threshold-spawning `openRuleAt t` escapes every finite fixed-rule assignment `Fin (k + 1) → Fin k`. | `[propext, Quot.sound]` |
| `f2_t7_operational_affordance_novelty_distinct_from_state_relabeling` | Hidden-counter relabeling preserves identical behavior, unlike `openRuleAt` affordance novelty. | `[]` |
| `f2_t8_observer_refinement_splits_supported_processes` | Refining `coarseObs → fineObs` splits supported processes; all-`unresolved` profiles remain unmerged under every observer. | `[propext]` |
| `f2_t9_four_way_individuation_separation` | Separates homography, cross-form unity, path-sensitive individuation, and context-role shift. | `[propext]` |
| `f2_t10_asymmetric_reciprocal_disclosure_not_inverse` | Both directions disclose distinctions without being inverses (`0 → 1 → 1 ≠ 0`) or guaranteed for every state. | `[propext]` |
| `f2_t11_surface_bijection_does_not_preserve_relational_consequence` | Surface bijection (`Bool.not`) breaks relational edges, contrasted with `BranchBisimQuotient` path preservation & reflection. | `[propext]` |
| `f2_t12_atemporal_diamond_enforces_causal_constraint_without_total_clock` | Diamond partial order enforces joint prerequisites on node `3` with `1` and `2` incomparable (no forced total clock). | `[]` |
| `f2_t13_grounding_distinct_from_set_inclusion` | Asymmetric `Grounds` is distinct from and reverses set-inclusion direction. | `[]` |

## 3. Scope & Open Limitations

- Operational affordance novelty (`f2_t6`–`f2_t7`) does not by itself establish metaphysical ontological novelty.
- Clock-free partial orders (`f2_t12`) model constitutive constraint structure, not physical spacetime cosmology.
- Non-extensional rivalry against best substance/modal-information accounts remains an open comparative research problem.
