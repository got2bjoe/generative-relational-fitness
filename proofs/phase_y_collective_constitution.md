# Phase Y Formal Proofs & Provenance Audit (`Y1–Y10`, `CE63–CE68`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Lean 4 Kernel Modules (`15` audited theorems: `4` zero-axiom `[]`, `11` intuitionistic choice-free `['propext']` / `['propext', 'Quot.sound']`, `0` `Classical.choice`):**
- **Stage 1 (Independent Collective, Dynamical & Sheaf Mathematics — ZERO `GRF.*` Imports):**
  - [`lean/GRF/ThreeBodyAndChoreography.lean`](../lean/GRF/ThreeBodyAndChoreography.lean) (`Y2–Y4`, `3` theorems, choice-free)
  - [`lean/GRF/HigherOrderAndSheafContextuality.lean`](../lean/GRF/HigherOrderAndSheafContextuality.lean) (`Y5–Y7`, `4` theorems: `2` `0`-axiom `[]`, `2` choice-free)
- **Stage 2 (Representational Audits, Obstruction Taxonomy & Collective Wisdom `CE63–CE68`):**
  - [`lean/GRF/CollectiveRepresentabilityAudit.lean`](../lean/GRF/CollectiveRepresentabilityAudit.lean) (`Y1–Y2`, `2` theorems, choice-free, `CE63–CE64`)
  - [`lean/GRF/CollectiveInformationAndObstruction.lean`](../lean/GRF/CollectiveInformationAndObstruction.lean) (`Y6–Y7`, `3` theorems: `2` `0`-axiom `[]`, `1` choice-free, `CE65–CE66`)
  - [`lean/GRF/CollectiveWisdomAndIntegration.lean`](../lean/GRF/CollectiveWisdomAndIntegration.lean) (`Y3, Y8–Y10`, `3` theorems, choice-free, `CE67–CE68`)
- **Pure-Stdlib Companion Suite:** [`experiments/phase_y_collective_constitution.py`](../experiments/phase_y_collective_constitution.py) → [`experiments/phase_y_results.json`](../experiments/phase_y_results.json).
- **Non-Kernel Stage-2 Analytical Targets (`kernel_verified: false` in `dependency_registry.json`):** `Y_CM_KZ` (Chenciner–Montgomery $H^1$ variational existence & Kapela–Zgliczyński interval stability) and `Y_EF_CONT` (continuous 3-body Schrödinger Efimov spectrum) require `Mathlib v4.36.0` analysis/calculus and are explicitly separated from finite/algebraic kernel proofs and reproduced numerical trajectories.

---

## 1. Epistemic Provenance Table (Stage 1 Established Math vs. Stage 2 Extensions vs. Numerical Checks)

| Result / Theorem | Epistemic Status | Primary Scholarly Source | Exact Axiom Footprint |
|---|---|---|---|
| `y2_newtonian_three_body_conservation_and_determinism` | **Repro (New Lean 4 Proof)** | Newtonian 3-body central antisymmetric force laws & well-posed deterministic state evolution | `['propext', 'Quot.sound']` (choice-free) |
| `y3_choreography_cyclic_symmetry_and_zero_com` | **Repro (Algebraic Core)** + Verlet Trajectory (`experiments/`) | Chenciner & Montgomery (2000), *Annals of Math.*; Simó (2001, 2002); Kapela & Zgliczyński (2003); Yagasaki (2022) | `['propext', 'Quot.sound']` (choice-free) |
| `y4_borromean_binding_and_discrete_scaling` | **Constructive Model + Lit. Check** | Goy, Richard & Fleck (1995), *Phys. Rev. A* 52; Efimov (1970), *Phys. Lett. B* 33 (`s0 ≈ 1.006238`, `e^{π/s0} ≈ 22.69438` via Python bisection) | `['propext', 'Quot.sound']` (choice-free) |
| `y5_hypergraph_two_section_non_injectivity` | **Repro (New Lean 4 Proof)** | Battiston et al. (2020), *Physics Reports* 874, 1–92 (hypergraph/simplicial 2-section degeneracy) | `['propext', 'Quot.sound']` (choice-free) |
| `y5_triadic_oscillator_bistability_without_pairwise_coupling` | **Constructive Discrete + ODE Check** | Skardal & Arenas (2019), *PRL* 122, 248301; Skardal & Arenas (2020), *Commun. Phys.* 3, 218 (`K1=0, K2=3.0` bistability) | `['propext', 'Quot.sound']` (choice-free) |
| `y6_xor_pure_informational_synergy` | **Repro (New Lean 4 Proof)** + PID | Williams & Beer (2010), *arXiv:1004.2515* (`XOR` PID `R=0, S=1.0`; `AND`; `COPY`) | `[]` (`0` axioms) |
| `y7_abramsky_brandenburger_specker_sheaf_obstruction` | **Repro (New Lean 4 Proof)** | Abramsky & Brandenburger (2011), *New J. Phys.* 13, 113036 (Specker triangle `0/8` global sections) | `[]` (`0` axioms) |
| `y1_ce63_ce37_is_signature_specific_not_universal_binary_impossibility` | **New Refutation (`CE63`) & Relocation Thm.** | Phase T4 (`CE37`) tightened to `PairwiseAdmits` vs bipartite vertex-hyperedge `Inc` relocation | `['propext', 'Quot.sound']` (choice-free) |
| `y2_ce64_pairwise_determinism_vs_non_factorizable_collective` | **New Refutation (`CE64`)** | Separates full-state pairwise determinism (`iterateStep`) from single-body factorizability (`coupledStep3`) | `['propext', 'Quot.sound']` (choice-free) |
| `y6_ce65_projection_loss_vs_constitutive_differentiation` | **New Refutation (`CE65`)** | Separates marginal projection loss on fixed `XOR` from admissibility-constituted differentiation (`xorConstitutedGRF` vs `flatUniformGRF`) | `[]` (`0` axioms) |
| `y7_local_to_global_obstruction_common_interface` | **New Formal Interface** | Shared `HasLocalGlobalGap` unifying Specker sheaf frustration & Borromean binding inversion | `['propext', 'Quot.sound']` (choice-free) |
| `y7_ce66_obstruction_classes_are_structurally_distinct` | **New Obstruction Separation (`CE66`)** | Proves downward-hereditary sheaf families (`7/8`) and upward-emergent Borromean families (`1/8`) are bijection-non-isomorphic | `[]` (`0` axioms) |
| `y8_ce67_periodicity_binding_and_sync_do_not_entail_full_wisdom` | **New Refutation (`CE67`)** | Refutes equating periodicity, static binding, or phase synchrony individually with `IsSIW_Strong` | `['propext']` (choice-free) |
| `y8_ce68_collective_organization_without_central_organizer` | **New Realization & Refutation (`CE68`)** | Constructive `Z_3`-equivariant `choreoGRF` (`IsSIW_Strong`, `TrajectorySustainedInfo`) vs collapsing `destCollGRF` | `['propext', 'Quot.sound']` (choice-free) |
| `y9_choreography_cadence_and_living_calculus_bridge` | **New Comparative Bridge** | Exact 3-role isomorphism `choreoStepRel ↔ cadenceCoreRel` alongside `CE41` non-commutative `GenVoice` boundary | `['propext', 'Quot.sound']` (choice-free) |

---

## 2. Explicit Scope Boundaries Maintained Throughout Phase Y

1. **Determinism vs. Non-Integrability (`Y2 / CE64`):** `ThreeBodyForces` guarantees unique trajectory iteration from full state and antisymmetric central pairwise laws. Non-integrability and single-body non-factorizability (`coupledStep3`) do **not** mean pairwise forces fail to determine evolution.
2. **Signature Specificity vs. Relocation (`Y1 / CE63`):** `CE37` holds specifically for `PairwiseAdmits R` on the base carrier alone. Bipartite incidence (`Inc`) encodes multi-way structures faithfully by introducing an explicit auxiliary edge witness whose incidence fiber still carries cardinality `3`.
3. **Numerical Trajectories vs. Stage-2 Analytic Theorems (`Y3, Y4, Y5`):** Python's Velocity-Verlet figure-eight trajectory (`dE = 2.11e-7`, `T/3` error `1.13e-6`), Efimov transcendental root (`s0 = 1.00623783`), and triadic oscillator relaxation (`r = 0.0071` vs `1.0`) verify quantitative consistency numerically and are explicitly demarcated from Stage-2 continuous variational/PDE proofs (`Y_CM_KZ`, `Y_EF_CONT`).
4. **Coherence / Synchrony / Binding vs. Full Wisdom (`Y8 / CE67–CE68`):** Periodicity, Borromean ground-state binding, and unanimous phase lock each satisfy static coherence yet fail `IsSIW_Strong`; conversely, `choreoGRF` realizes decentralized `IsSIW_Strong` without a central controller.


---

## Phase Y Source-Grounded Hardening Proofs (`PairwiseBorromeanAndSheafPresheaf.lean`, `PhaseYHardening.lean`, `HexatonicAndBraidOrbits.lean`, `HexatonicAndBraidHardening.lean`)

1. **Pairwise-Only Bounded Borromean Ground State (`CE71`, `Y-F4` / `Y-F6`):**
   - `yplus_pairwise_only_borromean_bounded_ground_state`: Purely quadratic pairwise form $Q(a,b,c) = 8(a^2+b^2+c^2) - 10(ab+bc+ca)$ has strictly non-negative two-body reductions ($8(u^2+v^2)-10uv \ge 3(u^2+v^2)$), negative bound symmetric state $Q(1,1,1) = -6 < 0$, and exact norm-relative Rayleigh lower bound $Q(a,b,c) \ge -2(a^2+b^2+c^2)$ ($Q(v)/\|v\|^2 \ge -2$, `propext`, `Quot.sound`).
   - `yplus_ce71_pairwise_borromean_refutes_cubic_necessity_and_unbounded_artifact`: Pairs the Rayleigh-bounded pairwise theorem with the explicit cubic blowup `borromeanEnergy 10 10 10 = -3700 < 0` (`ThreeBodyAndChoreography.lean`, `E_3(x,y,z) = x^2+y^2+z^2 - 4xyz`).
2. **Functorial Event Presheaf & CSW Exclusivity Bridge (`CE72`, `Y-F10` / `Y-F12`):**
   - `yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction`: Proves presheaf restriction functoriality $\mathrm{res}_{UV} \circ \mathrm{res}_{VW} = \mathrm{res}_{UW}$, agreement on $\mathrm{ctxOne1}$, and non-existence of compatible global section in `EventSec ctxAll` on the Specker triangle (`propext`, `Quot.sound`).
   - `yplus_csw_pentagon_exclusivity_gap` + `yplus_csw_pentagon_fractional_upper_bound`: Proves $\alpha(C_5) = 2$ classically, gives the exact `1/2` packing witness ($5/2$), and proves the exact sum-of-edges upper bound $2 \sum w_i \le 5D$ locking $\alpha^*(C_5) = 5/2$ (`propext`, `Quot.sound`).
   - `yplus_ce72_presheaf_restriction_vs_bare_conjunction_and_csw_bridge`: Combines the presheaf global section impossibility, $C_5$ pigeonhole exclusivity, and the Phase Y `SpeckerFamily` vs `BorromeanFamily` non-equivalence separation (`CE66`) (`propext`, `Quot.sound`).
3. **Šuvakov–Dmitrašinović Braid-Word Orbit Classes (`CE76`, `Y-F3`):**
   - `y_suvakov_dmitrasinovic_braid_word_symmetry_classes` (`0` axioms `[]`): Proves cyclic reduction and exact Class A/B/C conjugacy separation across `Figure-8`, `Butterfly`, `Moth I`, and `Yin-Yang I`.
   - `y_ce76_braid_topology_underdetermines_dynamics_while_avoiding_collision` (`0` axioms `[]`): Proves combinatorial non-backtracking `noBacktrackStep` satisfies `IsSIW_Strong` while `Butterfly I` (`T = 6.2356`) and `Butterfly II` (`T = 7.0039`) separate dynamical period from identical topological word `(ab)^2(AB)^2` (assuming collisionless orbits per `Y-F3`, not deriving physical collision avoidance from word syntax).
- **Companion Pure-Stdlib Suites:** [`experiments/phase_xy_hexatonic_and_braids.py`](../experiments/phase_xy_hexatonic_and_braids.py) & [`experiments/phase_x_kappraff_and_audit_fixes.py`](../experiments/phase_x_kappraff_and_audit_fixes.py).
