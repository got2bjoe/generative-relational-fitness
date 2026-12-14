# Phase Y Report — Collective Relational Constitution, Three-Body Dynamics, and Higher-Order Organization (`Y1–Y10`, `CE63–CE68`, `CE71–CE72`, `CE76`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Canonical Foundational Research Report (Markdown — Integrated with Core Lean 4 `v4.36.0` + Pure-Stdlib Higher-Order Verification Suite).  
**Governing Charter & Proofs:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](FOUNDATIONAL_RESEARCH_CHARTER.md), [`proofs/phase_y_collective_constitution.md`](../proofs/phase_y_collective_constitution.md).  
**Lean 4 Modules & Verifier:** [`lean/GRF/ThreeBodyAndChoreography.lean`](../lean/GRF/ThreeBodyAndChoreography.lean), [`lean/GRF/HigherOrderAndSheafContextuality.lean`](../lean/GRF/HigherOrderAndSheafContextuality.lean), [`lean/GRF/CollectiveRepresentabilityAudit.lean`](../lean/GRF/CollectiveRepresentabilityAudit.lean), [`lean/GRF/CollectiveInformationAndObstruction.lean`](../lean/GRF/CollectiveInformationAndObstruction.lean), [`lean/GRF/CollectiveWisdomAndIntegration.lean`](../lean/GRF/CollectiveWisdomAndIntegration.lean), [`experiments/phase_y_collective_constitution.py`](../experiments/phase_y_collective_constitution.py), [`experiments/phase_y_results.json`](../experiments/phase_y_results.json).

---

## Executive Plain-English Answer to Phase Y

When multiple participants enter sustained collective organization—three mutually gravitating bodies weaving along a shared figure-eight choreography, three quantum particles binding together cleanly while every two-particle pair fails to bind (Borromean/Efimov states), oscillators locking coherently via triadic coupling even at zero pairwise coupling, or multivariate distributions carrying pure informational synergy invisible to every single marginal variable—what makes those collective possibilities real?

The original fifteen audited theorems (CE63–CE68) and the subsequent source-grounded constructions (CE71–CE72, CE76), together with the multiscale Phase X bridges, form a single investigation. Its current conclusions distinguish mathematical witnesses, numerical evidence, source reconstructions and open physical problems:

1. **Higher-Order Structure Is Real Even When Pairwise Laws Fix Deterministic Evolution (`Y1–Y2`, `CE63–CE64`):**
   - Newton's pairwise antisymmetric central laws (`F_ij = -F_ji`, `r_ij × F_ij = 0`) conserve linear and angular momentum and uniquely fix the full 3-body trajectory whenever the initial state is well-posed (`y2_newtonian_three_body_conservation_and_determinism`). Non-integrability does **not** mean pairwise forces fail to determine trajectories. Yet pairwise laws still need *non-factorizable* joint state evolution (`coupledStep3`, `CE64`): no isolated single-body maps `(f0, f1, f2)` can reproduce the collective step.
   - Likewise, **CE37 (`PairwiseAdmits R`) is signature-specific (`CE63`):** a bipartite vertex-hyperedge relation `Inc : Fin 3 → E → Prop` *does* encode 3-way hyperedges faithfully—yet provably **relocates** the 3-way co-incidence onto an auxiliary hyperedge node whose incidence fiber has cardinality `3` rather than dissolving higher-order structure.

2. **Decentralized Choreographic Coherence Without a Central Controller (`Y3, Y8`, `CE67–CE68`):**
   - In the Chenciner–Montgomery / Simó figure-eight choreography (`Z_3` equal `T/3` phase displacement around a shared zero-COM curve; Velocity-Verlet `dE = 2.11e-7`, `T/3` cyclic shift residual `1.13e-6`), three identical participants sustain collision-free organization with **zero privileged central organizer**.
   - Formalizing this relationally (`choreoGRF`) proves decentralized collective organization can achieve full hardened **`IsSIW_Strong` and `TrajectorySustainedInfo`** (`CE68`)—whereas mere periodic repetition, static Borromean ground-state binding, unanimous phase synchrony (`CE67`), or coherent yet self-terminating collapse (`destCollGRF`) all fail `IsSIW_Strong`.

3. **Borromean Binding, Efimov Scaling, & Hypergraph Non-Injectivity (`Y4–Y5`):**
   - **Pairwise interaction can support a collective binding witness without a genuine cubic term (`CE71`).** The original `borromeanEnergy` gives a toy sign separation but is unbounded below even in normalized Rayleigh quotient and cannot serve as a bounded physical Hamiltonian. The later pairwise quadratic form has nonnegative two-coordinate subforms, a negative collective Rayleigh direction and a normalized lower bound of −2. This finite-dimensional witness is not a continuum three-body Schrödinger derivation. Efimov scaling is investigated separately; `Y_EF_CONT` remains open.
   - Exhaustive hypergraph enumeration proves **`9` distinct multi-edge 3-vertex hypergraphs** (and both simplicial complexes `filledTriangle` vs. `hollowTriangle`) collapse onto the exact same complete `K_3` pairwise 2-section (`y5_hypergraph_two_section_non_injectivity`), while the source-grounded Skardal–Arenas reduced equation exhibits bistability under its stated detuned-frequency parameters (`Δ=1`, `K_1=0`, `K_2=10`, equilibria near 0 and 0.85065081). Zero coupling with identical frequencies is neutrally indifferent, not uniquely destabilized. Finite graph witnesses and numerical ODE evidence are separate.

4. **Projection Loss vs. Constitutive Relational Differentiation (`Y6`, `CE65`):**
   - On Williams–Beer `XOR` (`R = 0, U_1 = 0, U_2 = 0, S = 1.0` bits), zero single-variable mutual information reflects **information discarded by marginal projection**, not ex-nihilo creation (`CE65`). Genuine constitutive differentiation in the formal model appears when changing the relational admissibility structure (`xorConstitutedGRF` vs. permissive `flatUniformGRF`) creates or erases `Differentiates` across identical underlying symbols. PID agreement on symmetric AND and XOR does not generalize: the two-bit COPY example separates BROJA from I_min/MMI as described below.

5. **Local-to-Global Obstructions Have Distinct Irreducible Classes (`Y7`, `CE66`):**
   - Specker sheaf contextuality (Abramsky–Brandenburger 2011: `3/3` pairwise local contexts valid, `0/8` global sections) and the binding witness share `HasLocalGlobalGap`, but the modeled downward and upward obstruction profiles are distinct (`CE66`). `CE72` supplies actual presheaf restrictions and the CSW pentagon bounds. The Phase X/Y bridge distinguishes harmonic overlap disagreement from locally agreeing sections without a global extension (`CE95`). Shared obstruction vocabulary does not establish mechanism equivalence.

6. **Collective descriptions preserve some distinctions and lose others (`CE76`, Y9).** The braid-word results distinguish canonical conjugacy classes and show that topology does not fix physical periods; symbolic non-backtracking is not a proof of gravitational collision avoidance. The cadence/choreography bridge is an isomorphism of specified discrete transition abstractions, not of continuous dynamics and pitch classes. These limits matter when applying higher-order operators to future Living Calculus work.

---

## Section-by-Section Summary (`Y1–Y10`)

### Y1 — Reopening Phase T's Pairwise Audit (`CE63`)
- Verified all `512` directed binary relations `R` on `Fin 3` fail both `borromeanTri` and `synergyTri` (`0/512`), while bipartite incidence `Inc : Fin 3 → E → Prop` succeeds (`y1_ce63_ce37_is_signature_specific_not_universal_binary_impossibility`) strictly by forcing a cardinality-`3` incidence fiber onto an auxiliary hyperedge witness `e`.

### Y2 — Newtonian Three-Body Dynamics & Non-Factorizability (`CE64`)
- `y2_newtonian_three_body_conservation_and_determinism` proves zero net internal force, discrete impulse conservation of total linear momentum, and zero net torque from antisymmetric central pairwise laws, alongside deterministic uniqueness (`iterateStep`). `CE64` separates determinism from independent single-body factorizability via `coupledStep3`.

### Y3 — Gravitational Choreography & Collective Cadence
- `y3_choreography_cyclic_symmetry_and_zero_com` proves `Z_3` cyclic phase invariance (`sum3V (q ∘ shift3) = 0`) and collision avoidance on `figureEightSnapshot`. Pure-stdlib Velocity-Verlet verifies Simó's initial conditions (`T = 6.32591398`, `12,000` steps) cleanly (`dE = 2.11e-7`, `min_pair_dist = 0.690526`, `T/3` cyclic shift error `1.13e-6`), tagged strictly as a numerical trajectory check rather than an analytic proof (`Y_CM_KZ` in Stage-2 Mathlib list).

### Y4 — Borromean Binding & Efimov Scaling
- The original `y4_borromean_binding_and_discrete_scaling` provides the toy sign separation and geometric ladder, not a bounded physical energy. CE71 supplies the bounded normalized pairwise quadratic witness described below. The separate 80-step bisection of Efimov's equation gives `s0 = 1.00623783`, residual `4.44e-16`, `exp(π / s0) = 22.694383`; continuous Schrödinger spectrum remains `Y_EF_CONT`.

### Y5 — Higher-Order Hypergraphs & Triadic Oscillators
- `y5_hypergraph_two_section_non_injectivity` proves identical 2-sections between 2-simplex `filledTriangle` and 1-skeleton `hollowTriangle` (`9` multi-edge hypergraph preimages over `K_3`). `y5_triadic_oscillator_bistability_without_pairwise_coupling` supplies the finite formal witness. The source-grounded reduced ODE results and frequency-detuning qualification are presented below.

### Y6 — Multivariate Synergy (`XOR` PID) vs. Constitutive Differentiation (`CE65`)
- Lean `y6_xor_pure_informational_synergy` (`0` axioms) + Python PID (`XOR` `S = 1.0`, `AND` `R = 0.311278, S = 0.5`, `COPY` `R = 1.0`) anchor **`CE65`** (`y6_ce65_projection_loss_vs_constitutive_differentiation`).

### Y7 — Sheaf Contextuality & Local-to-Global Obstruction Taxonomy (`CE66`)
- `y7_abramsky_brandenburger_specker_sheaf_obstruction` (`0/8` global sections), `y7_local_to_global_obstruction_common_interface` (`HasLocalGlobalGap`), and **`CE66`** (`y7_ce66_obstruction_classes_are_structurally_distinct`, `0` axioms) connect contextuality, focus holonomy (`CE40`), and Borromean binding without conflating downward vs. upward obstructions.

### Y8–Y10 — Collective Wisdom Boundaries, Phase X + Living Calculus Bridge (`CE67–CE68`)
- **`CE67` (`y8_ce67_periodicity_binding_and_sync_do_not_entail_full_wisdom`):** Periodic lock, static ground-state binding, and unanimous phase lock all fail `IsSIW_Strong`.
- **`CE68` (`y8_ce68_collective_organization_without_central_organizer`):** Decentralized `Z_3`-symmetric `choreoGRF` proves full `IsSIW_Strong` + `TrajectorySustainedInfo` without a central organizer, distinct from self-terminating `destCollGRF`.
- **Y9 Bridge (`y9_choreography_cadence_and_living_calculus_bridge`):** Isomorphism between 3-state `cadenceCoreRel` (Phase X) and `choreoStepRel` (Phase Y), contrasted cleanly with `GenVoice` non-commutativity (`CE41`) and coupled multi-body non-factorizability (`CE64`)—showing why Living Calculus benefits from primitive higher-order relational operators rather than defaulting to unary or factorized pairwise encodings.


---

## Source-grounded binding, contextuality, coupling and braid evidence

Following verification against the primary Phase Y source PDFs on the DGX Spark (`Y-F1`, `Y-F4`, `Y-F6`, `Y-F7`, `Y-F10`, `Y-F12`, `Y-F13`, `Y-F14`, `Y-F15`), an independent **Phase Y source-grounded hardening pass** (`PairwiseBorromeanAndSheafPresheaf.lean` + `PhaseYHardening.lean` + `experiments/phase_y_plus_hardening.py`) closes five source-fidelity and scope gaps in the initial Phase Y pass without modifying any earlier theorem:

1. **Y4 Pairwise-Only Bounded Borromean Ground State (`CE71`, Erratum on `borromeanEnergy`):**
   The initial `ThreeBodyAndChoreography.lean` toy potential $E_3(x,y,z) = x^2+y^2+z^2 - 4xyz$ used a cubic interaction term that is unbounded below along $x=y=z=t \to +\infty$ ($-4t^3 + 3t^2 \to -\infty$, e.g. $E_3(10,10,10) = -3700$, diverging even after normalizing by $\|v\|^2$), whereas real physical Borromean/Efimov binding (`Y-F4` Braaten & Hammer §2.1–2.2, `Y-F6` Greene et al.) arises from **strictly pairwise** two-body potentials with positive two-body spectrum and a bounded below three-body ground state (short-range Efimov Thomas collapse is cutoff-regularized, not an unbounded cubic artifact). `yplus_pairwise_only_borromean_bounded_ground_state` replaces that artifact with the purely quadratic pairwise Hamiltonian
   $$Q(a,b,c) = 8(a^2+b^2+c^2) - 10(ab+bc+ca),$$
   proving all $2$-body subforms satisfy $8(u^2+v^2) - 10uv \ge 3(u^2+v^2) \ge 0$ (eigenvalues $\{3,13\}$), while the full $3$-body form achieves $Q(1,1,1) = -6 < 0$ yet obeys the exact **norm-relative Rayleigh lower bound**
   $$Q(a,b,c) \ge -2(a^2+b^2+c^2) \quad (\text{i.e., } Q(v)/\|v\|^2 \ge -2 \text{ on unit-normalized states})$$
   (minimum eigenvalue $-2$ via $5((a-b)^2+(b-c)^2+(c-a)^2) = Q(a,b,c) + 2(a^2+b^2+c^2)$). Note: on unrestricted unnormalized integers $(t,t,t)$, $Q(t,t,t) = -6t^2$ still scales with $\|v\|^2$; its lower bound is a finite-dimensional Rayleigh/normalized-state spectral bound, distinct from continuum Schrödinger physics (`Y_EF_CONT`). `yplus_ce71_pairwise_borromean_refutes_cubic_necessity_and_unbounded_artifact` refutes both cubic necessity and Rayleigh unboundedness in Core Lean 4.
2. **Y7 Abramsky–Brandenburger Functorial Event Presheaf & CSW Pentagon (`CE72`):**
   `yplus_abramsky_brandenburger_presheaf_restriction_and_specker_obstruction` and `yplus_ce72_presheaf_restriction_vs_bare_conjunction_and_csw_bridge` reconstruct the contravariant event presheaf $\mathcal{E}(U) = \{\text{sections on } U\}$, restriction maps $\mathrm{res}_{U \subseteq V} : \mathcal{E}(V) \to \mathcal{E}(U)$ satisfying $\mathrm{res}_{U\subseteq V} \circ \mathrm{res}_{V\subseteq W} = \mathrm{res}_{U\subseteq W}$, prove that `EventSec ctxAll` contains no global section compatible with the Specker anti-correlated pairwise sections (`Y-F10`), and pair Cabello–Severini–Winter (`Y-F12`) pentagon ($C_5$) classical packing $\alpha(C_5) = 2$ with exact fractional upper and lower bounds `yplus_csw_pentagon_fractional_upper_bound` ($2 \sum w_i \le 5D$, locking $\alpha^*(C_5) = \tfrac{5}{2}$ in Lean alongside numerical $\vartheta(C_5) = \sqrt{5}$ to $1.67\times 10^{-16}$ orthogonality tolerance in Python).
3. **Y5 Skardal–Arenas Scope Qualification:**
   `experiments/phase_y_plus_hardening.py` directly integrates the Lorentzian Ott–Antonsen reduced amplitude equation from `Y-F7` (Skardal & Arenas Eq. (1), $\dot{r} = -\Delta r + \tfrac{1-r^2}{2}(K_1 r + K_2 r^3)$ at $\Delta=1.0, K_1=0, K_2=10.0$), confirming bistability between $r_{\text{low}} \to 0$ and $r_{\text{high}} \approx 0.85065081$, while explicitly qualifying our earlier Lean finite-graph witness: with detuned natural frequencies ($\Delta > 0$), zero pairwise coupling ($K_1 = 0$) decays to $r \to 0$, whereas for **identical** natural frequencies ($\Delta = 0, K_1 = 0$), $\dot{r} = 0$ is neutrally indifferent rather than uniquely destabilized.
4. **Y6 Three-Way PID Comparison (`Y-F13`, `Y-F14`, `Y-F15`):**
   `experiments/phase_y_plus_hardening.py` compares Williams–Beer $I_{\min}$ (`Y-F13`), Bertschinger–Rauh–Olbrich–Jost–Ay BROJA (`Y-F14`), and Barrett MMI (`Y-F15`) across `XOR`, `AND`, and `COPY`: on symmetric `AND`, all three coincide at $(R \approx 0.311278, UI_1 = UI_2 = 0, S = 0.5)$, whereas on `Two-Bit COPY` ($Y=(X_1, X_2)$), BROJA yields $(R=0, UI_1=UI_2=1, S=0)$ while $I_{\min}$ and Barrett MMI assign $(R=1, UI_1=UI_2=0, S=1)$ — demonstrating experimentally that our `AND`/`XOR` Phase Y invariance result was gate-specific rather than universal across PID definitions.
5. **Y9 Structural Boundary Clarification:**
   `y9_choreography_cadence_and_living_calculus_bridge` proves exact graph-isomorphism on the 3-state transition abstraction (`cadenceCoreRel` $\cong$ `choreoStepRel`), not an isomorphism of underlying continuous Newtonian dynamics with discrete diatonic pitch classes.
6. **Šuvakov–Dmitrašinović (2013) Braid-Word Orbit Classes (`Y-F3`, `CE76`):**
   - `y_suvakov_dmitrasinovic_braid_word_symmetry_classes` (`HexatonicAndBraidOrbits.lean`, ZERO `GRF.*` imports, `0` axioms `[]`) formalizes free-group `F_2` word reduction, cyclic reduction, and orientation-preserving cyclic conjugacy on the 3-punctured shape sphere (`symA`: `a↔A, b↔B`; `symB`: `a↔b, A↔B`), classifying canonical orbits from `Y-F3` Table I: `Figure-8` and `Butterfly` (`I.A.1`/`I.A.2`, Class A), `Moth I` (`I.B.1`, Class B), and `Yin-Yang I` (`II.C.2`, Class C) across `4` pairwise distinct conjugacy classes (expanded in `experiments/phase_xy_hexatonic_and_braids.py` to `7` Table I/known orbits including `Dragonfly` and `Yarn`).
   - **Counterexample `CE76` (`y_ce76_braid_topology_underdetermines_dynamics_while_avoiding_collision`):** Proves **combinatorial non-backtracking** in reduced `F_2` words (`noBacktrackStep`: adjacent inverse letters forbidden) satisfies hardened `IsSIW_Strong`, while pairing `I.A.1` Butterfly I (`T = 6.2356`) and `I.A.2` Butterfly II (`T = 7.0039`) sharing identical Class A word `(ab)²(AB)²` yet distinct physical periods. (*Scope note:* Šuvakov & Dmitrašinović assume collisionless trajectories on the 3-punctured shape sphere to assign homotopy words; `noBacktrackStep` formalizes symbolic word non-backtracking, not an independent proof of physical gravitational collision avoidance.)

---

## Downstream Bridge from Multiscale Phase X (`y_ms_pivot_cover_sheaf_gluing_bridge` & `CE95`, 2026-12-14)

- [`lean/GRF/MultiscaleDownstreamYZ.lean`](../lean/GRF/MultiscaleDownstreamYZ.lean) proves `y_ms_pivot_cover_sheaf_gluing_bridge` (`['propext', 'Quot.sound']`), and [`lean/GRF/MultiscaleCorrectiveAudit.lean`](../lean/GRF/MultiscaleCorrectiveAudit.lean) proves `x_corr_ce95_baez_pollard_unrestricted_blackbox_separation_and_independent_3cycle_map`: Rohrmeier (2011) Bach chorale pivot-overlap sections (`phrase1RoleSec` on `ctx01`, `phrase2RoleSec` on `ctx12`) agree on surface pitch-root projection (`realizeRootPC = 7`) while **disagreeing directly on the shared overlap `ctxOne1`** (`(.gMaj, .t) ≠ (.dMaj, .s)`), whereas Abramsky–Brandenburger `sec01`/`sec12` **agree strictly on overlap `ctxOne1`** while failing global section extension across `{ctx01, ctx12, ctx02}`. Both are structurally informative cover examples without equating role-overlap collision with quantum contextuality.
- `interface_compatible_gluing_preserves_siw_strong` (`0` axioms `[]`, [`lean/GRF/MultiscaleOrganizationalFitting.lean`](../lean/GRF/MultiscaleOrganizationalFitting.lean)) proves compositional preservation when compatible interfaces, local continuation, differentiation, and bridges are supplied by hypothesis (without claiming to explain interface genesis).
