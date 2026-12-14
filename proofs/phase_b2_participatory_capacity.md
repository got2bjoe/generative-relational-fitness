# Mathematical Proof Companion — Phase B2: Constitution Without Possession

> **Research Status:** Working research checkpoint (`Phase B2`), machine-checked in Core Lean 4 (`0` `sorry`, `0` new `Classical.choice`) and pure-stdlib Python; pending independent review before any formal release milestone.

This proof companion documents the mathematical definitions, formal Lean 4 theorems (`CE111–CE120` plus independent source reconstructions), constructive counterexamples, and scope boundaries established in **Phase B2 — Constitution Without Possession: The Invariant Mathematics of Participatory Capacity**.

All four charter propositions are preserved verbatim:
- **Information** is consequential differentiation.
- **Intelligence** is the organization of information.
- **Wisdom** is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.
- **Generative innocence discipline:** absence of a requirement of independent exercise of the capacity helped constituted — *not* moral innocence, passivity, lack of information, absence of all intelligence, or guaranteed benefit.

---

## 1. Stage 1 — Independent Primary Source Reconstructions (`GRF/B2SourceFoundations.lean`, ZERO `GRF.*` Imports)

1. **Cook (2004) Elementary CA Rule 110 & Mitchell–Crutchfield–Hraber (1994) §2 Local Majority (`b2_eca_rule110_and_majority_distributed_computation`, `[]`):**
   - Exact Wolfram/Cook truth table `rule110` on periodic 5-cell ring `caStep5` exhibits nontrivial propagation without a central coordinator.
   - Exact Mitchell–Crutchfield–Hraber `(k=2, r=1)` local majority `maj3` distinguishes alternating seeds (`[T,T,T,F,F]` vs `[F,F,T,F,F]` relaxing to uniform consensus) while exposing why any single cell alone (`s ⟨0⟩`) fails global density classification — and exact 32-state enumeration in [`experiments/phase_b2_participatory_capacity.py`](../experiments/phase_b2_participatory_capacity.py) shows `22/32` relax to true majority and `10/32` adjacent `11`/`00` domain-wall configurations freeze at non-uniform fixed points (confirming MCH §2's obstruction theorem).
2. **Williams–Beer (2010) `I_min` vs. BROJA (2014) & Seeley, Visscher & Passino (2006) Quorum (`b2_broja_vs_williams_beer_pid_and_seeley_quorum`, `[]`):**
   - Exact integer count model `pXorCount` proves uniform single-source marginals (`margLeftCount = 1 = margRightCount` for every `(y, x)`) alongside joint discrimination (`1 ≠ 0`), separating pure joint synergy from `pAndCount` (`margLeftCount = 2 ≠ 0`). Pure-stdlib bit calculations additionally separate `XOR` (`I_min = 0, CI = 1.0`), `AND` (`I_min = 0.311278, BROJA SI = 0.311278, BROJA CI = 0.5`), and `COPY` (`BROJA SI = 1.0`).
   - Exact quorum threshold `seeleyQuorum := 15` (`QuorumReached n := 15 ≤ n`): every count `n < 15` (including any lone scout `n = 1`) fails quorum, while `n = 15` collective scouts reach threshold.
3. **Ashby (1956) Requisite Variety & Hoel–Albantakis–Tononi (2013) Macro Determinism (`b2_ashby_requisite_variety_and_hoel_coarse_grain_ei`, `[propext]`):**
   - Constructive pigeonhole proof on `Fin 3 → Fin 2` vs `id : Fin 3 → Fin 3` (`8/8` binary regulator maps collide; `3`-state regulator injects).
   - Finite 4-state transition structure (`microHoelMat` vs deterministic swap `macroBlockSum`), paired in Python with both the symmetric `4 → 2` baseline (`EI_micro = 1.0 = EI_macro`) and asymmetric `4 → 3` block-deterministic cycle (`EI_macro = log2(3) ≈ 1.584963 > EI_micro = 1.5000` bits causal emergence).
   - *External / Stage-2 isolations:* Cook infinite-tape cyclic-tag completeness (`B2_COOK_UNIVERSALITY`) and Vicsek thermodynamic-limit phase transition (`B2_VICSEK_THERMO`) remain explicitly isolated non-kernel items in [`lean/scripts/audit_lean.py`](../lean/scripts/audit_lean.py). *(Note: Kuramoto 1975 and Hordijk–Steel 2004 are paywalled; Hutchins 1995 and Bonabeau et al. 1999 are books; Hoel 2013 PMC retrieval hit a browser reCAPTCHA interstitial which was not bypassed.)*

---

## 2. Stage 2A — Possession vs. Participation, Six Mechanisms, Fixed Participant Contexts & Viable Conflict (`GRF/B2PossessionAndConstitution.lean`, `CE111–CE114`)

- **Theorem / Counterexample `CE111` (`b2_ce111_six_way_possession_participation_separation`, `[propext, Quot.sound]`):**
  Uses uniform `MatchedRole (Fin 4)` interfaces (`soloRel` vs `coalitionRel` over the exact same state space — zero arity tricks) to separate all six `B2.2` predicates (`IndepExercises`, `ParticipatesIn`, `EnablesRealization`, `IsNecessaryFor`, `IsSufficientFor`, `IsConsequentialIn`):
  1. Neither `partEven` (`0`) nor `partOdd` (`1`) exercises `IsSIW_Recurrent` individually, yet together `coal01` satisfies `ParticipatesIn`, mutual `IsNecessaryFor`, `EnablesRealization`, and `IsConsequentialIn`.
  2. Subgroup `coal01` is `IsSufficientFor`; adding `partOptBridge` (`2`, edge `1 ↦ 3`) makes `2` `ParticipatesIn ∧ IsConsequentialIn` inside `coal012` while `¬ IsNecessaryFor`, `¬ EnablesRealization`, and `¬ IndepExercises`.
  3. Passive catalyst `actorStepCat` (`catSoloStep := False` — zero solo transitions) has zero standalone transitions yet passively shifts admissibility from `actorStepCat false` (`¬ IsSIW_Recurrent`) to `actorStepCat true` (`IsSIW_Recurrent`).
  4. `partMismatchedCapable` satisfies `IndepExercises` (`0 ↔ 1`) yet fails inside `mismatchRoles` (`blockerGuard` locks guard to `u = 2`).
- **Theorem / Counterexample `CE112` (`b2_ce112_six_constitution_mechanisms_and_ce63_scope`, `[propext, Quot.sound]`):**
  Separates all six `B2.3` mechanisms: (1) uncoupled `uncoupledThresholdRel` (`¬ IsSIW_Recurrent`), (2) binary interface gluing `modHalf1 ⊕ modHalf2` (`CE88`), (3) `xorTripleAdmissible` uniform 4/4 pairwise projections (`CE63` scope guard preserved: tuple reification relocates rather than eliminates 3-way parity), (4) contextual scaffold `actorStepCat`, (5) heterogeneous `heteroRoles` (`IsSIW_Recurrent`) vs homogeneous cloning `homoEvenRoles` (`¬ IsSIW_Recurrent`), and (6) changed admissibility closure `baseClosureStep` vs `expandedClosureStep`.
- **Theorem / Counterexample `CE113` (`b2_ce113_fixed_participant_six_context_outcomes`, `[propext, Quot.sound]`):**
  Holds **ONE** fixed transition `fixedEdge12 : 1 ↦ 2` invariant under one uniform dispatch operator `coupleFixed12` across six concrete `HostCtx4` systems (`ctxInert`, `ctxRestrictive`, `ctxSustaining`, `ctxGenerative`, `ctxNecessary`, `ctxRedundant`), establishing context-relativity of all six `B2.5` functional roles without changing the participant rule.
- **Theorem / Counterexample `CE114` (`b2_ce114_independent_viability_conflict_vs_compatible_coupling`, `[propext, Quot.sound]`):**
  Two independently `IsSIW_Recurrent` modules (`viableModA`, `viableModB`) collapse to sink `2` under `conflictCoupledAB` (`¬ IsSIW_Recurrent`), yet succeed jointly under `compatCoupledAB` (`IsSIW_Recurrent`).

---

## 3. Stage 2B — Generative Innocence Monotonicity Controls, Distributed Ring & Intelligence vs. Fitness (`GRF/B2GenerativeInnocenceAndIntelligence.lean`, `CE115–CE117`)

- **Monotonicity Controls (`optional_expansion_continuation_monotone`, `optional_expansion_siw_recurrent_with_non_erasure`, `[]` — `0` axioms):**
  Proves a subtle formal boundary discovered during construction: under pure optional union `Ops1 ⊆ Ops2`, non-stagnant continuation `HasRecurrentCore` is **unconditionally monotone**, whereas full `IsSIW_Recurrent` additionally requires at least one transition contrast `(x1, x2, y)` not to be erased by indiscriminate flooding (`CE60` discipline).
- **Theorem / Counterexample `CE115` (`b2_ce115_optional_monotonicity_and_capable_interference_controls`, `[propext, Quot.sound]`):**
  With strictly ordered repertoires `opsSimple ⊂ opsCapable` on the same 3-state target:
  - Under pure optional union `execAction`, BOTH `opsSimple` and `opsCapable` pass `IsSIW_Recurrent` (monotonicity satisfied).
  - Under matched slot-1 preemption dispatch `dispatchWithPolicy`, simpler `opsSimple` satisfies `IsSIW_Recurrent`, while strictly wider `opsCapable` (exercising autonomous opt-out `2 : 1 ↦ 2`) destroys continuation (`¬ IsSIW_Recurrent`).
  - All three adversarial controls pass concurrently: (a) capable improves (`opsOnly0` fails vs `opsSimple` succeeds), (b) capable neutral (optional union), (c) incomparable specialists (`opsEvenOnly` & `opsOddOnly` fail alone, succeed merged).
- **Theorem / Counterexample `CE116` (`b2_ce116_distributed_infoorg_without_central_controller`, `[Quot.sound]`):**
  Three-node ring `distRingStep` (`ringRot`) satisfies `IsSIW_Recurrent` across `{ringSeedA, ringSeedB, ringSeedC}` AND `IsCoupledInfoOrg distRingOrg` with zero central controller, paired with MCH 5-cell single-node impossibility (distinguishing "no central organizer" from "zero local organization" and preserving `CE50`).
- **Theorem / Counterexample `CE117` (`b2_ce117_local_intelligence_degrading_collective_continuation`, `[propext]`):**
  Compares binary `simpleLocalOrg` against 3-output `richDestructiveOrg` (both satisfying `IsCoupledInfoOrg` over `DestNode`) under control `.b`: `simpleLocalOrg` sustains `.a ↔ .b` (`IsSIW_Recurrent`), while `richDestructiveOrg` drives `.b ↦ .sink` (`¬ IsSIW_Recurrent`), preserving our charter intelligence definition (`the organization of information`) without conflating informational richness with collective relational fitness.

---

## 4. Stage 2C — Cross-Scale Compounding, `A2 → B2` Derivative Indispensability & Synthesis (`GRF/B2CrossScaleAndSynthesis.lean`, `CE118–CE120`)

- **Theorem / Counterexample `CE118` (`b2_ce118_cross_scale_participatory_compounding_and_collapse_split`, `[propext, Quot.sound]`):**
  Scale-1 constituted coalition `coal01` (matching `cycle4Rel`) lifts via non-bijective `pi4to2` to Scale-2 `flip2Rel` (`IsSIW_Strong`, `IsSIW_Recurrent`, `IsCoupledInfoOrg macroFlipOrg`), whereas constant collapse `πUnit4` preserves continuation forward while destroying `IsSIW_Strong`, `IsSIW_Recurrent`, and `IsCoupledInfoOrg unitCollapseOrg` (`CE89`/`CE94`).
- **Theorem / Counterexample `CE119` (`b2_ce119_a2_derivative_110_indispensable_to_scale2_flux_without_primordial_need`, `[propext, Quot.sound]`):**
  Bridges directly from `A2SourceFoundations.hsdFullCrs`: derivative `110` (`Fin 10` index `7`) never forms from `hsdFullFoodOnly`, forms from `hsdFullSeed1100` to sustain `hsdFullOrg2` strict `HasExpandedFluxBalance` over `{r3, r4, r5}`, and removing `110` (`hsdFullOrgWithout110`) disables catalytic support for `100%` of reactions (`∀ r : Fin 5, ¬ rxHasActiveCat hsdFullOrgWithout110 r`, plus `¬ IsFGenerated hsdFullCrs hsdSubRx`).
- **Theorem / Counterexample `CE120` (`b2_ce120_cross_domain_quorum_catalytic_correspondence_and_honest_bounds`, `[propext, Quot.sound]`):**
  Unifies `quorumSig` (Seeley 15-bee quorum), `coalitionSig` (`partEven + partOdd`), and `autocatSig` (`hsdFullCrs`) under `IsStructuralParticipatory`, records explicitly which domain kinematics do *not* translate (count thresholds vs complementary alternation vs stoichiometry), and preserves both `CE51` (`fromModal (toModal G) = G`) and `CE106` (`W × D` equivalence + strong substance rival `substFirstTransition`).
