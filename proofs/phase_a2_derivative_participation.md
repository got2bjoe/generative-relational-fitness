# Phase A2 — Mathematical Proof Companion: The Generative Participation of Derivative Ontology (`A2.1–A2.14`, `CE97–CE106`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Formal Verification:** Core Lean 4 (`leanprover/lean4:v4.36.0`, `-DwarningAsError=true`, `0` `Classical.choice` across all `13` Phase A2 theorems/counterexamples) + Pure-Stdlib Python (`experiments/phase_a2_derivative_participation.py`).  

---

## 1. Preserved Charter Definitions (Untouched)

- **Information:** Consequential differentiation.
- **Intelligence:** The organization of information.
- **Wisdom:** The relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.

---

## 2. Independent Primary Source Proofs (`GRF/A2SourceFoundations.lean`, `ZERO GRF.*` Imports for Source Definitions)

### Theorem A2-S1: Hordijk–Steel–Dittrich (2018) Theorem 2(iii) RAF vs. COT Non-F-Generated Self-Maintenance (`a2_hordijk_steel_dittrich_raf_cot_and_catalyzed_expansion`, `['propext', 'Quot.sound']`)
- **Primary Model (`hsdCrs : CRS 8 5`):** Exact chemical reaction system over 8 molecule types (`0="0", 1="1", 2="00", 3="11", 4="1100", 5="110", 6="11011", 7="110110"`), food `F = {0, 1, 2, 3}`, and 5 reactions (`r0..r4` corresponding to `r1..r5` in *New J. Phys.* 20:015011, Fig. 3):
  - $r_1: 00 + 11 \xrightarrow{1100} 1100$
  - $r_2: 1100 \xrightarrow{1100} 110 + 0$
  - $r_3: 110 + 11 \xrightarrow{110} 11011$
  - $r_4: 11011 + 0 \xrightarrow{110} 110110$
  - $r_5: 110110 \xrightarrow{110} 2 \cdot 110$
- **Machine-Checked Claims:**
  1. `IsRAF hsdCrs hsdAllRx` (`{r1..r5}` is an F-generated reflexive autocatalytic set).
  2. `IsCOTClosed hsdCrs hsdOrg2` where `hsdOrg2 = F ∪ {110, 11011, 110110}` (molecule `1100` is absent!).
  3. `IsCOTSelfMaintaining hsdCrs hsdOrg2 hsdFluxOrg2` under `v = (0, 0, 4, 3, 2)`, yielding exact stoichiometric net balance `S·v = [0, +1, +1] ≥ 0` on non-food species `{110, 11011, 110110}`.
  4. `¬ IsFGenerated hsdCrs hsdSubRx` (`{r3, r4, r5}` cannot originate from `F` alone: `molClosure hsdCrs hsdSubRx F 5 110 = false`).
- **Derived vs. Witness Distinction:** The closure and stoichiometry are **exact algebraic consequences** of the published reaction network (`hsdCrs`), demonstrating an authentic non-GRF biological/chemical mechanism of **derivative necessity once initiated without primary origin**.

### Theorem A2-S2: Simon (1962) Watchmaker Stable Intermediate Forms (`a2_simon_stable_intermediate_forms_advantage`, `['propext']`)
- **Exact Universal Inequality:** For every `0 < q < D`, subassembly size `k ≥ 1`, and count `m ≥ 2`,
  $$q^{m k} < q^k D^{(m - 1) k} \quad \Longleftrightarrow \quad \left(\frac{q}{D}\right)^{mk} < \left(\frac{q}{D}\right)^k.$$
- **Concrete Simon (1962) p. 470 Numerals:** `(99/100)^10 > 9/10` (`9 * 100^10 < 10 * 99^10`) while `((99/100)^10)^100 < 1/20000` (proved algebraically via 3-step `Nat.pow_mul` lifting from base `10`-exponent `by decide` checks without high-exponent axiom hacks).

### Theorem A2-S3: Turing (1952) Linearization & Gross–Blasius (2008) Adaptive Rewiring (`a2_turing_diffusion_instability_and_gross_blasius_adaptive_rewiring`, `0` axioms `[]`)
- **Turing Linearization:** Matrix `J = [[2, -3], [3, -4]]` has homogeneous `tr(J) = -2 < 0` and `det(J) = 1 > 0` (stable), while adding unequal diffusion `(Du = 1, Dv = 6)` at wave mode `k² = 1` keeps `tr(J - D) = -9 < 0` and reverses `det(J - D) = -1 < 0` (unstable).
- **Brusselator & Coevolution (`experiments/phase_a2_derivative_participation.py`):** Exact Brusselator check (`A = 2, B = 4.5, Du = 1, Dv = 6`: homogeneous `B < 1 + A^2 = 5`, diffusive `17.0 > 4 sqrt(6) ≈ 9.798`). Continuous PDE bifurcation & thermodynamic-limit pair approximation remain isolated in `UNPROVED_OR_EXTERNAL_ITEMS` (`A2_TURING_PDE`, `A2_GB_BIFURC`).
- **Gross–Blasius Finite Core:** Frozen topology `(false, false, false)` has zero admissible steps; adaptive rewiring `(true, false, false) → (true, true, false) → (true, true, true) ↔ (false, true, true)` stabilizes ongoing activity.

---

## 3. Formal Counterexamples & Theorems `CE97–CE106`

### `CE97` (`a2_ce97_substantival_taxonomy_and_identical_origin_divergence`, `0` axioms `[]`)
- Enumerates all 8 `A2.2` substantival categories (`SubstCat`) inside an `IsSIW_Strong` + `IsSIW_Recurrent` transition witness.
- **A2.11a Minimum Test:** Constructs `derivGenBranch`, `derivDeadBranch`, and `derivDeadTerminal` sharing the exact identical initial step `(.origin0, .derivShared)`: `derivGenBranch` satisfies BOTH `IsSIW_Strong` and `IsSIW_Recurrent`, `derivDeadBranch` fails `IsSIW_Recurrent` (stagnates into `deadSink`), and `derivDeadTerminal` fails `IsSIW_Strong`. Thus identical derivative structure does not determine participation independently of context.

### `CE98` (`a2_ce98_derivative_necessity_without_fundamentality_reversal`, `['propext', 'Quot.sound']`)
- **A2.4, A2.11b, A2.11g:** `emergWithoutDeriv` fails `IsSIW_Strong` (`y.val ≠ 3` universally); adding derivative catalyst `2` yields `emergWithDeriv` (`IsSIW_Strong` + `IsSIW_Recurrent`). Simultaneously `ConstPrior (derivFundFam 0) (derivFundFam 1)` holds strictly (`relational constitution ⊃ realized viability`), matching `hsdCrs` (`¬ IsFGenerated` yet `IsCOTSelfMaintaining`), while `openDerivStep` generates unboundedly fresh derivatives (`k ↦ k + 1`).

### `CE99` (`a2_ce99_two_polarities_six_modes_and_plurality_test`, `['propext']`)
- **A2.5 Non-Biological Polarities & Plurality:** Distinguishes all 6 derivative modes (`DerivMode`) by behavioral `modeSignature : Bool × Bool × Bool`, confirms foundational reciprocity (`ReciprocalPol`) vs. absorbing collapse (`AbsorbingPol`) do not depend on life/death labels (`CE85`), and proves binary internal opposition is **not a universal invariant prerequisite**:
  - `triModeStep` (`Fin 3`) is irreducibly 3-ary (`fin3_not_iso_fin2`) yet satisfies `IsSIW_Strong`.
  - `noPolarityStep` (`Nat × Bool`) is sink-free (`¬ AbsorbingPol`) and non-reciprocal (`¬ ReciprocalPol`) yet satisfies BOTH `IsSIW_Strong` and `IsSIW_Recurrent`.

### `CE100` (`a2_ce100_high_consequence_poisoning_and_pathology`, `0` axioms `[]`)
- **A2.11f & A2.12:** `poisonSys` strictly differentiates active states `(0, 1)` from dead floor `3` via sink target `2` (`∃ x1 x2 y, poisonSys x1 y ∧ ¬ poisonSys x2 y`), yet destroys `IsSIW_Recurrent poisonSys`; removing derivative `2` restores `IsSIW_Strong cleanHostSys` and `IsSIW_Recurrent cleanHostSys`.

### `CE101` (`a2_ce101_operational_vs_descriptive_records_and_ce51_boundary`, `0` axioms `[]`)
- **A2.7 & A2.11c:** `operationalRecSys` and `descriptiveRecSys` hold the exact bit-identical `sharedRecordDatum = (true, true)`; `operationalRecSys` passes `IsSIW_Strong` + `IsSIW_Recurrent`, `descriptiveRecSys` fails `IsSIW_Strong`, while `CE51` (`fromModal (toModal G) = G`, `toModal (fromModal M) = M`) remains completely intact whenever full modal structure is retained.

### `CE102` (`a2_ce102_composite_role_emergence_karoubi_and_boundary_composition`, `['propext']`)
- **A2.8 & A2.11d–e:** Verifies 3-element associative `roleComp` where `1 ∘ 1 = 1` (`stableRoleIdem`) without acting as global identity (`roleComp 1 0 ≠ 1`), composes non-viable halves (`activeMod`, `derivMod`, each failing `IsSIW_Strong`) via `interface_compatible_gluing_preserves_siw_strong` into viable `GluedModuleRel`, and links `a2_simon_stable_intermediate_forms_advantage`.

### `CE103` (`a2_ce103_endogenous_vs_external_reset_and_four_reciprocal_directions`, `0` axioms `[]`)
- **A2.6 & A2.11i–j:** Separates closed `closedDecaySys` / `extResetSys false` (`¬ IsSIW_Recurrent`) from externally rescued `extResetSys true` (`IsSIW_Recurrent`) and genuinely autonomous `endoRenewalSys` (`IsSIW_Recurrent`), and realizes all four directional activation laws independently (`dirActiveToDeriv`, `dirDerivToActive`, `dirDerivToDeriv`, `dirMutualCoAct`).

### `CE104` (`a2_ce104_cross_scale_quotient_derivative_lifting_vs_erasure`, `['propext', 'Quot.sound']`)
- **A2.11h:** Applies `cross_scale_quotient_preserves_and_reflects_siw_strong` (`flip2Rel → cycle4Rel`) alongside `CE94` non-collapsing forward preservation vs. total quotient erasure (`πUnit4 → unitCollapseRel`, where `hSurj, hPres, hRefl` hold yet `¬ IsSIW_Strong unitCollapseRel`).

### `CE105` (`a2_ce105_phase_t_inverse_blindspot_and_three_component_wisdom_split`, `['propext', 'Quot.sound']`)
- **A2.9 & A2.12:** Refutes both inverse epistemological extremes (`substantivalSnapReduce` `a = b` and `pureFluxForgetDeriv` `True`) against `coConstitutedDerivRel`, and independently separates uniform coherence without differentiation (`silentUniformLoop`), one-shot differentiation without continuation (`conseqOnlyOneShot`), and trap-branched continuation (`branchIntoSink3`) vs. open recursion (`openDerivStep`).

### `CE106` (`a2_ce106_honest_state_augmentation_equivalence_and_substance_rival`, `0` axioms `[]`)
- **A2.13 & A2.14:** Establishes exact `rfl` round-trip bijection between derivative-augmented dynamics `DerivAugmentedRel W D` and ordinary state-space augmentation `PlainStateAugRel W D := (W × D) → (W × D) → Prop`, constructs a strong enduring-object rival (`substFirstTransition` on `SubstObject`) satisfying BOTH `IsSIW_Strong` and `IsSIW_Recurrent`, and preserves the `CE51` equivalence boundary honestly.
