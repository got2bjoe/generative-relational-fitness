# Phase A2 — Mathematical Proof Companion: The Generative Participation of Derivative Ontology (`A2.1–A2.14`, `CE97–CE110`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Formal Verification:** Core Lean 4 (`leanprover/lean4:v4.36.0`, `-DwarningAsError=true`, `0` `Classical.choice` across all `18` Phase A2 theorems/counterexamples) + Pure-Stdlib Python (`experiments/phase_a2_derivative_participation.py`).  

---

## 1. Preserved Charter Definitions (Untouched)

- **Information:** Consequential differentiation.
- **Intelligence:** The organization of information.
- **Wisdom:** The relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.

---

## 2. Independent Primary Source Proofs (`GRF/A2SourceFoundations.lean`)

### Theorem A2-S1 & A2-S4: Hordijk–Steel–Dittrich (2018) Theorem 2(iii) Fig. 3 (`['propext', 'Quot.sound']`)
- **`a2_hordijk_steel_dittrich_raf_cot_and_catalyzed_expansion` (`hsdCrs`, 8 species):** Proves `IsRAF hsdCrs hsdAllRx`, `IsCOTClosed hsdCrs hsdOrg2`, `IsCOTSelfMaintaining hsdCrs hsdOrg2 hsdFluxOrg2`, and `¬ IsFGenerated hsdCrs hsdSubRx`. *(Scope note: `hsdFluxOrg2 = (0,0,4,3,2)` has `0` net surplus on `110` before outflows, fixed at full Fig. 3 fidelity in A2-S4 below.)*
- **`a2_hsd_full_food_strict_flux_and_bootstrap_interventions` (`hsdFullCrs`, full 10 species including Fig. 3 `F = {0, 1, 00, 01, 10, 11}`):**
  1. **No CAF from Food Alone:** For every step bound `n : Nat`, catalyst-aware reachability `cafClosure hsdFullCrs hsdAllRx hsdFullFoodOnly n` produces neither `1100` nor `110` (`¬ IsCAF`).
  2. **Formation → Availability Chain:** Starting from seed `1100`, `cafClosure` derives `110` (`step 1`) and `110110` (`step 3`).
  3. **Strict Expanded Flux Balance (`(0, 0, 5, 4, 3)`):** Satisfies strict `2*v5 > v3 > v4 > v5` (`6 > 5 > 4 > 3 > 0`), disabled flux `v0 = v1 = 0`, positive inflows `(4, 5)` on consumed food `0, 11`, positive outflows `(+1, +1, +1)` on `{110, 11011, 110110}`, zero outflow on absent `1100`, and balanced `HasExpandedFluxBalance` across all 10 species.
  4. **Matched Interventions:** Removing seed `1100` or restricting `hsdSubRx` from food blocks `110` (`molClosure ... 6 ⟨7, _⟩ = false`).

### Theorem A2-S2: Simon (1962) p. 470 Watchmaker Subassemblies (`['propext']`)
- Proves `∀ q D k m : Nat, 0 < q → q < D → 0 < k → 2 ≤ m → q^(m*k) < q^k * D^((m-1)*k)` and concrete `9 * 100^10 < 10 * 99^10` alongside `20000 * (99^10)^100 < (100^10)^100`.
- **Expected Assembly Time vs. Attempt Survival Ratio (`phase_a2_derivative_participation.py`):** Distinguishes the single-attempt survival ratio `(99/100)^10 / (99/100)^1000 ≈ 20,948.71` from Simon p. 470's full expected assembly-time ratio `(1/111) * (100/5) * (p10/p1000) ≈ 3,774.54` (`~4,000×`).

### Theorem A2-S3: Turing (1952) Linearization & Gross–Blasius (2008) (`0` axioms `[]`)
- Matrix `[[2, -3], [3, -4]]` flips from homogeneously stable (`tr = -2 < 0, det = 1 > 0`) to diffusively unstable at `k² = 1, Du = 1, Dv = 6` (`tr = -9 < 0, det = -1 < 0`), paired with Prigogine's Brusselator window check in Python and finite `adaptiveCoevStep`. Continuous PDE & mean-field bifurcations remain isolated (`A2_TURING_PDE`, `A2_GB_BIFURC`).

---

## 3. Historical Witnesses (`CE97–CE106`) & Corrective Amendments (`CE107–CE110`)

- **`CE97` (`0` axioms `[]`):** Supplemental `SubstCat` taxonomy + identical-origin `DivState` divergence (`derivGenBranch` vs `derivDeadBranch` vs `derivDeadTerminal`). *(Restored original 8 categories in `CE108`.)*
- **`CE98` (`['propext', 'Quot.sound']`):** `emergWithoutDeriv` (`¬ IsSIW_Strong`) vs `emergWithDeriv` (`IsSIW_Recurrent`), stipulated inclusion `ConstPrior (derivFundFam 0) (derivFundFam 1)`, linked `hsdCrs` (`¬ IsFGenerated`), and unbounded `openDerivStep`. *(Note: `derivFundFam 0 := s.val < 4` is stipulated inclusion, not derived ontological primacy.)*
- **`CE99` (`['propext']`):** Non-biological `ReciprocalPol` vs `AbsorbingPol`, supplemental 6 modes, and scoped negative results against those predicates on `triModeStep` & `noPolarityStep`. *(Amended in `CE107`: does NOT refute general internal polarity.)*
- **`CE100` (`0` axioms `[]`):** High-contrast poisoning graph `poisonSys` (`¬ IsSIW_Recurrent`) vs restored `cleanHostSys`.
- **`CE101` (`0` axioms `[]`):** Bit-identical initial datum `sharedRecordDatum = (true, true)` under `operationalRecSys` (`IsSIW_Recurrent`) vs `descriptiveRecSys` (`¬ IsSIW_Strong`), preserving `CE51` modal round-trip.
- **`CE102` (`['propext']`):** Associative `roleComp` (`roleComp 1 1 = 1`), boundary gluing of `activeMod`/`derivMod` (reusing `CE88`), and Simon scaling. *(Non-identity witness & explicit Karoubi split corrected in `CE109`.)*
- **`CE103` (`0` axioms `[]`):** `closedDecaySys` vs `extResetSys false` / `true` vs `endoRenewalSys`, plus 4 Boolean coordinate steps. *(Foundational A2.6 capacity directions tested in `CE110`.)*
- **`CE104` (`['propext', 'Quot.sound']`):** Cross-scale `MicroDerivRel` (`cycle4Rel`) / `MacroDerivQuot` (`pi4to2`) instantiation of `CE89` / `CE94` vs `πUnit4` collapse.
- **`CE105` (`['propext', 'Quot.sound']`):** Phase T inverse blind spots (`substantivalSnapReduce`, `pureFluxForgetDeriv`) vs `coConstitutedDerivRel`, plus finite separation of `silentUniformLoop`, `conseqOnlyOneShot`, and `branchIntoSink3`.
- **`CE106` (`0` axioms `[]`):** Exact `rfl` state-augmentation bijection `DerivAugmentedRel W D ↔ PlainStateAugRel W D`, enduring-object `substFirstTransition` (`IsSIW_Strong` + `IsSIW_Recurrent`), and preserved `CE51`.
- **`CE107` (`['propext', 'Quot.sound']` — Corrective Audit):** Proves `projPol : Nat × Bool → Bool` (`Prod.snd`) projects `noPolarityStep` surjectively onto `flip2Rel` (transition-preserving & preimage-lifting; target passes `IsSIW_Strong` + `IsSIW_Recurrent`), contrasts with `natSuccRel`, separates `Fin 3 vs Fin 2` cardinality from polarity, and restores all **6 original A2.5 modes** (`OrigDerivMode`: fixation, termination, persistence, availability, reactivation, generativeTransformation) separated by derived `evalOrigModeOps`.
- **`CE108` (`['propext', 'Quot.sound']` — Corrective Audit):** Restores all **8 original A2.2 categories** (`OrigSubstCat` + explicit non-equivalent mapping `origToSuppSubstCat`) paired with the single source-derived `hsdFullCrs` bootstrap/strict-flux/intervention chain.
- **`CE109` (`0` axioms `[]` — Corrective Audit):** Proves valid non-identity witness `roleComp ⟨1,_⟩ ⟨2,_⟩ = ⟨1,_⟩ ∧ roleComp ⟨1,_⟩ ⟨2,_⟩ ≠ ⟨2,_⟩` and constructs explicit Karoubi split `(karoubiRetr, karoubiSect)` satisfying `r (s y) = y` and `s (r x) = roleComp ⟨1,_⟩ x`.
- **`CE110` (`0` axioms `[]` — Corrective Audit):** Evaluates A2.6's actual operational capacities `HasInfoContrast3` and `HasContCore3` across all 4 asymmetric regimes (`regBothActive3`, `regNeitherActive3`, `regInfoWithoutCont3`, and gated `regFitGatedStep false/true`) without forcing symmetry.
