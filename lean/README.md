# Lean 4 Formal Verification Suite (`GRF`)

**Scope & License:** All `.lean` source files and `.py` audit scripts under `lean/` are released under the **MIT License** (`Copyright (c) 2026 Joseph Michael Garrity`; see [`lean/LICENSE`](LICENSE)). Philosophical manuscripts, proofs, and reports (`papers/`, `docs/`, `proofs/`) remain **All Rights Reserved**.

**Toolchain:** `leanprover/lean4:v4.36.0` (matching [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers)), compiled with `warningAsError = true` and **zero external dependencies** (pure Core Lean 4).

---

## Local Verification & Axiom Audit

If `elan` is installed (`~/.elan/bin` on `PATH`):

```bash
cd lean
lake build
python3 scripts/audit_lean.py
# Query downstream theorems triggered for reverification when editing a declaration:
python3 scripts/audit_lean.py --impact GRF.RedundantSupports.MaintenanceClosed
```

`scripts/audit_lean.py` automatically:
1. Strips comments and string literals across all `.lean` files under `lean/` and fails non-zero if `sorry`, `admit`, `axiom`, `opaque`, or `constant` appears.
2. Runs `lake build` (`-DwarningAsError=true`).
3. Runs `lake env lean GRF/AxiomAudit.lean` (enforcing exact `#print axioms` count parity), rejecting `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom, and exporting [`lean/axiom_audit.json`](axiom_audit.json).
4. Runs `lake env lean GRF/DependencyExport.lean` to extract exact kernel dependency edges and exports [`lean/dependency_registry.json`](dependency_registry.json) (`1,486` declarations, `475` theorems, `CE1–CE86` refuted-claim records, and `7` isolated Stage-2 / open conjecture entries).

---

## Modules

| Module | Audited Scope |
|---|---|
| [`GRF/Foundations.lean`](GRF/Foundations.lean) | Charter triad definitions (`ConsequentialDiff`, `InfoOrg`, `RelationalFitness`), §4 terminal non-wisdom countermodel, zero-threshold `Bool` toggle |
| [`GRF/FiberFactorization.lean`](GRF/FiberFactorization.lean) | Phases J1 & K1: constructive `Quot` factorization (`Quot.sound` only) vs. classical surjection (`Classical.choice`), `0`-axiom split-fiber impossibility, `4x4` Chu separation |
| [`GRF/RedundantSupports.lean`](GRF/RedundantSupports.lean) | Phases J3 & K2: arbitrary enabling networks, hitting-set collapse, `256`-subset `8`-node kernel check, naive `Dep_all` false positive, `v` evaluative independence |
| [`GRF/OpenHierarchyAndLimits.lean`](GRF/OpenHierarchyAndLimits.lean) | Phases K3 & K4: constructive Pigeonhole, `2^(n+1)` open doubling overflow vs. arbitrary finite `R_3` bound `M`, bijection symmetry, `empty`/`total` invariance vs. `cycle4` |
| [`GRF/InformationalOrganization.lean`](GRF/InformationalOrganization.lean) | Phase L: 3-substrate quotient isomorphism (`L1`), constructive `Quot` strong partial congruence + 4-way separation (`L2`), `Fin 6` `nu(F)` fixed point (`L3`), 3-way bi-interpretability (`L4`) |
| [`GRF/BellAndGhostworldAudit.lean`](GRF/BellAndGhostworldAudit.lean) | Phases A–H: `\|CHSH\| ≤ 2`, Boxworld `r0+r2 = r1+r3`, Phase G `9×9` `Z_int` exact Cholesky strict PD + `-72 < 0` trace, Phase H `K_3` directed underdetermination |
| [`GRF/CounterexampleAudit.lean`](GRF/CounterexampleAudit.lean) | Counterexample-driven refutations `CE1`–`CE5` (preserving original claims verbatim) + corrected dual symmetry `k4_1_full_bi_interpretability_dual_symmetry` |
| [`GRF/ConstitutivePriority.lean`](GRF/ConstitutivePriority.lean) | Phase M1: objectless Karoubi idempotent roles (`0` axioms), `CE6` (`xorSemigroup`), point-free closures (`cl3`), and inhabited-carrier MLTT boundary |
| [`GRF/OrganizationOfOrganization.lean`](GRF/OrganizationOfOrganization.lean) | Phase M2: fixed-rule ceiling vs. endogenous `2 → 4` rule switch, choice-free `constructive_pigeonhole_fin`, `CE7` finite cycling, open `Nat` contrast |
| [`GRF/WisdomLogosPolarity.lean`](GRF/WisdomLogosPolarity.lean) | Phase M3 (historical filename retained): single-occurrence `GenRel C E` deriving provisional predicates `FitProj`, `ArticDistinguishes`, & `OrgCompatible`; formal separation `CE8` (`G_id` vs. `G_swap`) |
| [`GRF/FoundationalInvariance.lean`](GRF/FoundationalInvariance.lean) | Phase M4: choice-free full-triad `RelIso` invariance, `CE9` (`StaticIncidence ↔ DynamicTransition`), and lossy `Unit` collapse |
| [`GRF/ConstitutiveDifferentiation.lean`](GRF/ConstitutiveDifferentiation.lean) | Phase N1: one-step `ExtQuot R` separation (`[propext, Quot.sound]`, zero choice), cardinality/selectivity limits (`0` axioms), and `CE10` weak discernibility (`K2Rel`) |
| [`GRF/RelationalNonseparability.lean`](GRF/RelationalNonseparability.lean) | Phase N2: constructive rectangularity equivalence (`0` axioms), cut-preserving invariance, `CE11` cut-relative `R_diag`, and global bijection-invariant nonseparability (`R_nand`) |
| [`GRF/ConstitutiveDependence.lean`](GRF/ConstitutiveDependence.lean) | Phase N3: nonseparability forces mutual differentiation (`0` axioms), separable & `op`-free differentiation, and `CE12` closed-system priority underdetermination (`G_from_org ↔ G_id`) |
| [`GRF/ExplanatoryPowerLimits.lean`](GRF/ExplanatoryPowerLimits.lean) | Phase N4: probe-induced selective compatibility (`0` axioms) & `n4_law_alone_underdetermines_continuation` (`G_loop` vs. `G_dead` sharing `Adm` & `op01`) |
| [`GRF/CompositionalExtension.lean`](GRF/CompositionalExtension.lean) | Phase O1: `m_crit(k) ≥ k + 2` lower bound (`0` axioms), `bfw` `64/64` single-copy check (`0` axioms), `bfw ⊗ bfw` paradoxes, and DAG cross-talk uniqueness |
| [`GRF/PhysicalDiscrimination.lean`](GRF/PhysicalDiscrimination.lean) | Phase O2: tripartite `SymBobExt` identities & `CE13` Bell monogamy (`|CHSH| ≤ 2 * D`, choice-free) blocking quantum `2828` (`D = 1000`) & PR (`4 * D`) |
| [`GRF/ExplanatoryNecessity.lean`](GRF/ExplanatoryNecessity.lean) | Phase O3: `CE14` (`G_PR` admits `FitProj` + `HasArticulation` at `CHSH = 4`, `0` axioms) & `CE15` (`boolBilinear` blind to signed `9 - 10 = -1 < 0`) |
| [`GRF/QuantitativeConstitution.lean`](GRF/QuantitativeConstitution.lean) | Phase P1: `CE16` (`boolQualMonoid` collapse), cancellation complement uniqueness, constructive `ℕ ↪ α` from strict monotonicity (`0` axioms), & `CE17` non-Archimedean `Nat × Nat` |
| [`GRF/PrincipleConstitution.lean`](GRF/PrincipleConstitution.lean) | Phase P2: All-dimension Jordan local-tomography defect identity & `r = 2` iff equivalence (`C-QT` vs. `R-QT` surplus & `H-QT` deficit, `0` `Classical.choice`) |
| [`GRF/AdversarialReconstruction.lean`](GRF/AdversarialReconstruction.lean) | Phase P3: `CE18` (`C-QT_super` local tomography vs. purification failure) & `CE19` (Spekkens octahedron Farkas separation of dual `cubeCorner` + CNOT involution, `0` `Classical.choice`) |
| [`GRF/GRFWorldCore.lean`](GRF/GRFWorldCore.lean) | Phase Q1: Minimal GRF World (`Fit : W → P → W → Prop`), `RoleQuot` admissibility, `ViableKernel` union closure (`0` axioms), unbounded `ReachN` (`0` axioms), `coreDemo` reconditioning |
| [`GRF/SecondOrderConstitution.lean`](GRF/SecondOrderConstitution.lean) | Phase Q2: `CE20` closed second-order flattening (`0` axioms), base non-Markovianity, atemporal context switching, and `CE21` open `Nat` carrier breaking static conservation (`0` axioms) |
| [`GRF/GRFWorldDynamics.lean`](GRF/GRFWorldDynamics.lean) | Phase Q3–Q5: `CE22` separating `W_viable` from dead persistence/cliques/parasitism (`0` axioms) & `CE23` active reconditioning non-commuting causal order + `CHSH = 4` (`0` axioms) |
| [`GRF/CompositionalViability.lean`](GRF/CompositionalViability.lean) | Phase R1: `ProdGRF`/`CoupledGRF` iff theorems (`0` axioms), `CE24` coupled deadlock (`0` axioms), `RobustInv ⊂ DiscrimViable ⊂ WeakViable` (`CE25`), & `DiffViableKernel` cardinality bound |
| [`GRF/OperationalQuotientSensitivity.lean`](GRF/OperationalQuotientSensitivity.lean) | Phase R2: Universal bisimulation viability preservation (`0` axioms) vs. `CE27` coarse 1-step `ObsEquiv` failure (`0` axioms) |
| [`GRF/EmergentCorrelationBounds.lean`](GRF/EmergentCorrelationBounds.lean) | Phase R3: Commuting weighted CHSH bound (`|S| ≤ 2 * ∑ c`), `CE26` parity wiring amplification (`707/250 → 414151/125000`), & all-dimension Euclidean inner-product `P_ε` exclusion (`0` `Classical.choice`) |
| [`GRF/DistillationAndSymmetry.lean`](GRF/DistillationAndSymmetry.lean) | Phase S1, S3 & S5: Exact 16-entry BS09 Eqs. 5–6 (`ε(3-ε)/2`, `767651/250000`) vs. biased `P_{11}` (`ε(2-ε)`), free-orbit choice impossibility (`0` axioms), `CE28` (`AllClose` & `SymProbe` invariance), & factorized intrinsic classicality (`0` `Classical.choice`) |
| [`GRF/StructuralViabilityTheory.lean`](GRF/StructuralViabilityTheory.lean) | Phase S2 & S4: Reversible inverse hub single-SCC/viability (`0` axioms), non-regular multi-orbit forcing (`0` axioms), `CE29` differentiation decay, & `FullBisim` coupled congruence (`0` axioms) |
| [`GRF/EmergentGenerativeCapacity.lean`](GRF/EmergentGenerativeCapacity.lean) | Phase S6: Emergent viability (`IsoA/IsoB → MutualAB`), emergent differentiation (`SymPart → RelComp`), unbounded `enablingLadder`, & `CE30` reciprocal cross-scale constitution (`0` axioms) |
| [`GRF/DissipativeCatalysis.lean`](GRF/DissipativeCatalysis.lean) | Phase U1 & U4: Acyclic dissipative collapse (`0` axioms), `IsActiveOrg ↔ ViableKernel` (`0` axioms), `CE31` co-catalysis vs. poisoning (`0` axioms), & unified `ReactionPool ↔ MultiAgentInterface` isomorphism (`0` axioms) |
| [`GRF/TransformativeRenewal.lean`](GRF/TransformativeRenewal.lean) | Phase U2: `CE32` turnover renewal (`0` cycles, `0` bounded static kernels, `FullBisim` preserved), productive dissonance (`{0} → {1,2}`), & 4-way persistence separation (`0` `Classical.choice`) |
| [`GRF/EndogenousBoundaries.lean`](GRF/EndogenousBoundaries.lean) | Phase U3: Endogenous backward dependency closure (`InDepClosure`, `0` axioms), `CE33` asymmetric extraction detection (`0` axioms), & `CE34` insulated bystander horizon limit (`['propext']`) |
| [`GRF/CompetingEpistemologies.lean`](GRF/CompetingEpistemologies.lean) | Phase T2 *(post-U)*: `CE35` state-transition concurrency flattening (`0` axioms), `CE36` `ExclusionWorld` heredity barrier (`0` axioms), & non-associative state-free `ProcessWorld` (`0` `Classical.choice`) |
| [`GRF/GrammarAndReification.lean`](GRF/GrammarAndReification.lean) | Phase T1, T3 & T4 *(post-U)*: `CE37` binary signature reification (`0/8` on `Fin 3`), Phase U dissipation/clock archaeology, & heredity transport criterion (`0` `Classical.choice`) |
| [`GRF/SecondOrderSelfAudit.lean`](GRF/SecondOrderSelfAudit.lean) | Phase T5 *(post-U)*: `CE38` residual `Nonempty X`/`=` limits (`0` axioms), `ContrastField` World E (`fieldE`), & verification-vs-epistemology boundary (`0` axioms) |
| [`GRF/CrossCulturalEpistemologies.lean`](GRF/CrossCulturalEpistemologies.lean) | Phase T6–T7 *(post-U)*: `CE39` proximate–obviative invariance & `IntervalField` propensity (`0` axioms), instrumental-vs-ontological proof (`0` axioms), & `CE40` deictic focus-shift holonomy (`0/8` global assignments, `0` axioms) |
| [`GRF/RootModulationAlgebra.lean`](GRF/RootModulationAlgebra.lean) | Phase T8 *(post-U addendum)*: `CE41` secular voice-modulated potential algebra (`0` axioms: non-factorizable `reciprocal(seedToggle)`, non-commuting `reflexive(causative)` & minimal `n=4` `reciprocal(causative)`), plus bijection invariance & idempotence classification (`0` axioms) |
| [`GRF/StructuralSelectivity.lean`](GRF/StructuralSelectivity.lean) | Phase V1: Reversible permissiveness (`0` axioms), `CE42` rarity-vs-fitness separation (`0` axioms), & decay-free clock-free 4-tier emergence (`0` axioms) |
| [`GRF/AtemporalRenewal.lean`](GRF/AtemporalRenewal.lean) | Phase V2: Clock-free `TreeNode` dissolution continuity (`0` axioms), productive dissonance (`['propext']`), `CE43` churn/rigid macro (`['propext']`), & 6-regime separation (`0` axioms) |
| [`GRF/CompositionalCatalysisTheory.lean`](GRF/CompositionalCatalysisTheory.lean) | Phase V3: Exogenous food collapse vs endogenous synergy (`0` axioms), `CE44` contextual ambivalence (`0` axioms), & `CE45` non-scalar Cycle2/Cycle3 incomparability (`0` axioms) |
| [`GRF/RelationalDiscernment.lean`](GRF/RelationalDiscernment.lean) | Phase V4: Six-way disjunctive dependency (`0` axioms), `CE46` naive closure & dynamic boundary shift (`0` axioms), & joint co-constitution (`0` axioms) |
| [`GRF/CrossDomainInvariance.lean`](GRF/CrossDomainInvariance.lean) | Phase V5: Cross-domain `AsymEnabling` invariance (`0` axioms) & `CE47` stoichiometric rivalry vs broadcast & siphon deadlock vs adaptive reconditioning (`0` axioms) |
| [`GRF/RelativeFundamentality.lean`](GRF/RelativeFundamentality.lean) | Phase W1 & W5: 7-way fundamentality separation & non-well-founded `DescendingLayer` (`0` bottom, `6/6` `S_3`, `BranchL` vs `BranchR`, `0` axioms) |
| [`GRF/WisdomAndInformation.lean`](GRF/WisdomAndInformation.lean) | Phase W2: `CE48` terminal info vs `SustainedInfo`, & `CE49` bare coherence vs `HasInfoContrast ↔ HasSelCompat` (`0` axioms) |
| [`GRF/WisdomAndIntelligence.lean`](GRF/WisdomAndIntelligence.lean) | Phase W3: Five `InfoOrg` archetypes, `CE50` bare intelligence vs full wisdom, & evaluative vs constitutive priority (`0` axioms) |
| [`GRF/ExplanatoryAsymmetry.lean`](GRF/ExplanatoryAsymmetry.lean) | Phase W4 & W6: `CE51` restricted-`Adm` blindness vs lossless `CompleteModalInfo` & 6-foundation matrix (`0` axioms) |
| [`GRF/SubstrateIndependentWisdom.lean`](GRF/SubstrateIndependentWisdom.lean) | Phase W8: Independent `IsSIW` realizations across non-isomorphic substrates (`0/81` `TreeNode[4]→Mode3`) & `CE52` contextuality (`0` axioms) |
| [`GRF/FormalHardening.lean`](GRF/FormalHardening.lean) | Phase W+: `CE53–CE56` formal hardening (`IsSIW_Strong` vs `LoopDot`, `TrajectorySustainedInfo` vs `dyingGRF`, `IsCoupledInfoOrg` vs `stagnantIntel` + `(C1)`, `ruleEmergGRF` vs `TreeStep`) + `wplus_hardened_synthesis_bridge` (`0` axioms) |
| [`GRF/MusicTransformationalTheory.lean`](GRF/MusicTransformationalTheory.lean) | Phase X1–X2 *(ZERO GRF Imports)*: Lewin (1987) `GMIT` Def 2.3.1 & Thm 2.3.2 (`0` axioms), Crans–Fiore–Satyendra `D_24 × PLR` commutativity over `24` triads (`0` axioms), & Toussaint Euclidean rhythms `E(3,8)`/`E(5,8)` + `Bar8` complementarity (`0` axioms) |
| [`GRF/HarmonicProportionsAndClosure.lean`](GRF/HarmonicProportionsAndClosure.lean) | Phase X1–X2 *(ZERO GRF Imports)*: McClain reciprocal means `A * H = a * b` (`['propext']`), Pythagorean & syntonic comma obstructions (`['propext']`, `81 ≠ 80`), & `60`-frame 5-limit comma crowding (`0` axioms) |
| [`GRF/MusicalInformationAndNoise.lean`](GRF/MusicalInformationAndNoise.lean) | Phase X3–X4: Contextual pitch-role constitution (`['propext']`), `CE57` equal marginal entropy underdetermination (`0` axioms), & `CE58` fixed reproduction vs `12`-shift `GIS` transposition (`0` axioms) |
| [`GRF/MusicalCompoundingAndIsomorphism.lean`](GRF/MusicalCompoundingAndIsomorphism.lean) | Phase X5–X7: `CE59` musical compounding `(C1)` boundary failure (`['propext']`), `CE60` `gisToGRF` symmetry saturation vs `pitch12CadenceGRF` (`['propext']`), & `WeightedExp ↔ WeightedGRF` quotient dependence (`['propext']`) |
| [`GRF/HarmonicSelectivityAndObstruction.lean`](GRF/HarmonicSelectivityAndObstruction.lean) | Phase X8–X9: `CE61` comma-loop holonomy & generative dissonance renewal (`['propext']`), `CE62` universal permissiveness-selectivity collapse (`0` axioms), & Living Calculus `GIS` vs `GenVoice` (`CE41`) bridge (`0` axioms) |
| [`GRF/ThreeBodyAndChoreography.lean`](GRF/ThreeBodyAndChoreography.lean) | Phase Y2–Y4 *(ZERO GRF Imports)*: Newtonian 3-body conservation & determinism, `Z_3` figure-eight cyclic/zero-COM invariance, & universal Borromean 2-body non-binding vs `(1,1,1)` binding + Efimov scaling (choice-free) |
| [`GRF/HigherOrderAndSheafContextuality.lean`](GRF/HigherOrderAndSheafContextuality.lean) | Phase Y5–Y7 *(ZERO GRF Imports)*: Hypergraph 2-section degeneracy, Skardal–Arenas `K_1=0` triadic bistability, Williams–Beer `XOR` pure synergy (`0` axioms), & Specker `0/8` sheaf contextuality (`0` axioms) |
| [`GRF/CollectiveRepresentabilityAudit.lean`](GRF/CollectiveRepresentabilityAudit.lean) | Phase Y1–Y2: `CE63` signature-specific `CE37` vs bipartite `Inc` relocation (fiber `= 3`) & `CE64` pairwise determinism vs non-factorizable `coupledStep3` (choice-free) |
| [`GRF/CollectiveInformationAndObstruction.lean`](GRF/CollectiveInformationAndObstruction.lean) | Phase Y6–Y7: `CE65` marginal projection loss vs constitutive `Differentiates` (`0` axioms), `HasLocalGlobalGap`, & `CE66` non-isomorphic downward sheaf (`7/8`) vs upward Borromean (`1/8`) obstructions (`0` axioms) |
| [`GRF/CollectiveWisdomAndIntegration.lean`](GRF/CollectiveWisdomAndIntegration.lean) | Phase Y3, Y8–Y10: `CE67` periodicity/binding/sync vs `IsSIW_Strong`, `CE68` decentralized `Z_3` `choreoGRF` (`IsSIW_Strong`, `TrajectorySustainedInfo`) without central organizer, & `choreoStepRel ↔ cadenceCoreRel` + `CE41` bridge (choice-free) |
| [`GRF/AncientHarmonicMatrices.lean`](GRF/AncientHarmonicMatrices.lean) | Phase X+1 *(ZERO GRF Imports)*: McClain Chart 3 `30:60`, universal `3^p*5^q` reciprocity, Chart 25 (`144,000`), Atlantis `60^1..60^4` octave bounds, & universal choice-free `< 1/M` fifth-crowding pigeonhole (`3` choice-free theorems) |
| [`GRF/PhaseXHardening.lean`](GRF/PhaseXHardening.lean) | Phase X+2: `CE69` labelled `gisToGRF` differentiation vs unlabelled `gisRel` collapse, `CE70` crowded fifth carrier retaining `IsSIW_Strong` under `fifthStepRel`, & all-step `.tritone` non-return (`3` choice-free theorems) |
| [`GRF/PairwiseBorromeanAndSheafPresheaf.lean`](GRF/PairwiseBorromeanAndSheafPresheaf.lean) | Phase Y+1 *(ZERO GRF Imports)*: Purely pairwise quadratic Borromean ground state `pairwiseBorroQ` (`≥ -2(a^2+b^2+c^2)`, Rayleigh `Q/‖v‖² ≥ -2`), Abramsky–Brandenburger presheaf restriction `resSec`, & CSW `C_5` classical pigeonhole + exact `2 ∑ w_i ≤ 5D` upper bound (`4` choice-free theorems) |
| [`GRF/PhaseYHardening.lean`](GRF/PhaseYHardening.lean) | Phase Y+2: `CE71` pairwise Borromean ground state refuting cubic necessity & unbounded cubic blowup (`borromeanEnergy 10 10 10 = -3700`), & `CE72` functorial presheaf restriction + CSW `C_5` exclusivity (`α*(C_5) = 5/2`) + `CE66` preservation (`2` choice-free theorems) |
| [`GRF/ToposOfTriadsAndTimbreDuality.lean`](GRF/ToposOfTriadsAndTimbreDuality.lean) | Phase X++1 *(ZERO GRF Imports)*: Noll (2005) `8`-element affine monoid `A({0,1,4})` across `144` maps + unique `(1,11)` violator (`4 ↦ 9`), Sethares fifth/tritone role reversal (`0` axioms), & McClain *Pythagorean Plato* `256/243` + `2025:2048` (`0` axioms) |
| [`GRF/PhaseXSourceHardening.lean`](GRF/PhaseXSourceHardening.lean) | Phase X++2: `CE73` Sethares timbre × interval co-constitution vs interval-only AND timbre-only intrinsicism (`0` axioms) & `CE74` Noll non-invertible monoid `IsSIW_Strong` selectivity vs `GIS` saturation (`['propext', 'Quot.sound']`) |
| [`GRF/HexatonicAndBraidOrbits.lean`](GRF/HexatonicAndBraidOrbits.lean) | Phase X/Y Source Upgrade *(ZERO GRF Imports)*: Berry–Fiore (`X-F13`) `PL × T/I` `216`-triple commutativity, L1 `= 1` smoothness, `6 × 6` closed composition & exact centralizer `C_{End(Hex)}(PL) = TIStab` (`0` axioms `[]`), plus Šuvakov–Dmitrašinović (`Y-F3`) `F_2` Class A/B/C orbit conjugacy (`0` axioms `[]`) |
| [`GRF/HexatonicAndBraidHardening.lean`](GRF/HexatonicAndBraidHardening.lean) | Phase X/Y Hardening: `CE75` hexatonic smoothness `IsSIW_Strong` independent of Sethares acoustics (`0` axioms `[]`) & `CE76` combinatorial non-backtracking `F_2` word transition `noBacktrackStep` vs Butterfly I/II period multiplicity (`0` axioms `[]`) |
| [`GRF/KappraffHarmonicLaw.lean`](GRF/KappraffHarmonicLaw.lean) | Phase X9–Kappraff *(ZERO GRF Imports)*: Kappraff (2006/2007) universal Nicomachus triple-mean table (`['propext', 'Quot.sound']`), `3^12 > 2^19` spiral fifths vs `14`-note Table 2 Just octave + `4:5:6`/`10:12:15` triads (`0` axioms `[]`), & `49² < 2*35² < 50²` / `7/5 < 729/512 < 10/7` tritone bracket (`0` axioms `[]`) |
| [`GRF/SimplicialHodgeAndContextualityResource.lean`](GRF/SimplicialHodgeAndContextualityResource.lean) | Phase Z Stage 1 *(ZERO GRF Imports)*: Millán–Torres–Bianconi (`Y-F8`) edge Hodge `∂₁∘∂₂ = 0` (`['propext']`), Howard (`Y-F11`) 16/16 CHSH vs qutrit negative Wigner (`0` axioms `[]`), & Noll (`X-F8/F9`) Lawvere–Tierney `3 → 6 < 12` (`['propext', 'Quot.sound']`) |
| [`GRF/ThreeOntologiesAndAsymmetry.lean`](GRF/ThreeOntologiesAndAsymmetry.lean) | Phase Z Stage 2: `CE77` `MutConst` vs `ConstPrior` + `InseparableAsymPair` (`['propext']`) & `CE78` Esfeld (`Z-F2`) + Rovelli (`Z-F3`) vs static block (`Z-F6`) (`['propext']`) |
| [`GRF/DerivativeSubstanceAndPolarities.lean`](GRF/DerivativeSubstanceAndPolarities.lean) | Phase Z Stage 2: `CE79` reified trace loss & dual polarity non-isomorphism (`0` axioms `[]`) & `CE80` Stage-2 recursive indispensability without origin reversal (`0` axioms `[]`) |
| [`GRF/InvariantOntologySynthesis.lean`](GRF/InvariantOntologySynthesis.lean) | Phase Z Stage 2: `CE81` edge Hodge + Wigner magic + hexatonic `IsSIW_Strong` with `CE51` modal equivalence (`['propext']`) & `CE82` joint consistency over `DescendingLayer` (`['propext']`) |
| [`GRF/PhaseZSourceFoundations.lean`](GRF/PhaseZSourceFoundations.lean) | Phase Z+ Stage 1 *(ZERO GRF Interpretation Imports)*: Fiore–Noll (`X-F8`) 6-ideal `Ω_T`, `χ_C`, uniqueness of all 6 topologies (`j_R={0,1,3,4,6,7,9,10}`) + Kappraff `3^12 > 2^19`, exact `ℤ[ω]` 12-stabilizer vs Strange Wigner negativity (`-6/18`), & filled `L_1 = 3I` vs hollow `C_3` harmonic kernel + `edgeFlowStep` (`3` choice-free theorems) |
| [`GRF/PhaseZHardening.lean`](GRF/PhaseZHardening.lean) | Phase Z+ Stage 2 (`CE83–CE86`): derived `MutConst` + asymmetric `IsSIW_Strong`, 5-way rivals including dynamic-in-block `tegmarkDynamicBlockStep`, trajectory loss + abstract polarities + inert scaffold reuse, unified `unifiedGenStep` genesis & cross-phase X/Y→Z kernel integration (`4` choice-free theorems) |
| [`GRF/DependencyExport.lean`](GRF/DependencyExport.lean) | Kernel metaprogram exporting exact direct `GRF.*` dependency edges & axioms into [`lean/dependency_registry.json`](dependency_registry.json) |
| [`GRF/AxiomAudit.lean`](GRF/AxiomAudit.lean) | Exhaustive `#print axioms` inspection over all `273` audited theorems (`162` `0`-axiom, `108` choice-free quotient/arith, `3` `Classical.choice`) |

---

## Stage-2 Mathlib 4 (`v4.36.0`) Blueprint (DGX Spark / CI)

Stage 1 uses **zero-dependency Core Lean 4** because a full prebuilt `mathlib4` cache requires `~8–10 GiB` of disk space (whereas the development Mac currently has `~3.8 GiB` free after Lean 4 installation) and because keeping Core Lean 4 exposes minimal constructive axiom footprints cleanly. Stage 2 targets requiring `mathlib4` (`v4.36.0`, e.g. on the DGX Spark workstation or GitHub Actions CI) include:
- `Theorem E2.1–E2.2`: Convex geometry & exposed face dimensions of the 4D Bidisk (`2 ≠ 3` in `ℝ^5`) and minimal tensor product (`6 ≠ 5` in `ℝ^9`).
- `Theorem C1`: Interval-arithmetic / transcendental `KL` divergence bounds for `P_{AQ-IC}` (`IC_∞^{A → B}`).
