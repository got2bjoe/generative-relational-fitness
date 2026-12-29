# Cycle-2 Mathematical Consolidation & Foundational Hardening Report

**Date:** `2026-12-29`  
**Repository:** `got2bjoe/generative-relational-fitness` (`main`)  
**Toolchain:** Lean 4 `v4.36.0` (`-DwarningAsError=true`, `0` `sorry`/`admit`/`axiom`/`opaque`/`constant`)  
**Verification:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **103** Lean files clean *(up from 98)*
- **464** audited theorems *(exact `+49` from 415)*:
  - `pure_constructive_0_axioms`: **239** (`+21`)
  - `intuitionistic_quotient_no_choice`: **222** (`+28`)
  - `classical_choice`: **3** *(unchanged — all 49 new theorems are 100% choice-free)*
- **Dependency registry:** **2,829** declarations (**886** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated (`C2_NON_EXTENSIONAL_COMPOSITION` honestly remains open)
- **Secular scan:** `0` Hebrew characters, `0` theological/scriptural terms, `0` Living Calculus / private-program identifiers across all 5 new modules.

---

## 1. Plain-English Summary of What Was Added

Following the comprehensive corpus and primary-source audit, five new domain-agnostic Core Lean 4 modules strengthen the public GRF library **without** reopening Living Calculus, inventing new phase letters, or weakening open mathematical problems:

| Module | Source Lineage | Theorems | Axiom Profile (`[]` / `[propext|Quot]` / `choice`) | Core Contribution |
| --- | --- | :---: | :---: | --- |
| [`lean/GRF/RelationalProfunctorsAndOpenFibers.lean`](../lean/GRF/RelationalProfunctorsAndOpenFibers.lean) *(Stage 1, `ZERO GRF.*`)* | Popoff & Andreatta (2023), Lewin (1987), Bénabou (1973), Meyer & Dickinson (2016), McCarthy (1981) | **17** | `8` / `9` / `0` | Rigid GIS cannot obstruct; lax `∫_C S` preserves base arrows; `EvidenceFiber` separates `unknown` vs. `obstructed`; 3-layer CT-Nets; 3-valued Heyting sieve `Ω(0)`; relational profunctors; Noisy-OR bipartite composition; discontinuous single-node preservation; singleton-map composition impossibility vs. multi-state shared-fiber noncommutation; multiple-cause underdetermination. |
| [`lean/GRF/ReciprocalInductionAndCadence.lean`](../lean/GRF/ReciprocalInductionAndCadence.lean) *(Stage 1, `ZERO GRF.*`)* | Khaliq & Carroll (2013), Kleinberg (1999), Toussaint (2005), Bjorklund (2003), Ellis et al. (2003) | **16** | `1` / `15` / `0` | Bipartite reciprocal scoring (average-refinement boundedness, monotonicity, isolated-coincidence floor, blacklist-free hub demotion, exponential `K_{2,2}` blow-up, period-2 oscillation of undamped exchange); constructive Euclidean cadence generator `E(k, n)` (exact length/pulse preservation, rotation invariance, `E(3,8)`, `E(5,8)`, `E(5,13)`, Euclidean rhythm vs. Euclidean string separation). |
| [`lean/GRF/ProbabilisticExpectationVsFitness.lean`](../lean/GRF/ProbabilisticExpectationVsFitness.lean) | Temperley (2004, 2008, 2009), Pearce & Wiggins (2012) (`IDyOM`), GRF `FormalHardening` | **5** | `5` / `0` / `0` | Exact integer-weighted Bayesian model showing MAP preference can pick stagnant traps over viable toggles; zero-surprise deadlock vs. higher-surprise renewal; zero prior cannot generate unrepresented support (universal `{H O : Type}`); posterior equivalence does not preserve `IsSIW_Strong`; commuting scalar likelihood products cannot capture non-commuting relational composition. |
| [`lean/GRF/DynamicInterfaceAndNonExtensionalAudit.lean`](../lean/GRF/DynamicInterfaceAndNonExtensionalAudit.lean) *(Stage 1, `ZERO GRF.*`)* | GRF `SubstanceConstitution` (`CE121–CE127`), `ExplanatoryAsymmetry` (`CE51`), Popoff & Andreatta (2023), Bénabou (1973) | **5** | `2` / `3` / `0` | Open `List Nat` dynamic interfaces escape every fixed `Fin k` arity ceiling; no global bound `K` covers unbounded spawning; profunctor join preserves multi-branch openness; provenance-retaining derivation trees separate extensional twins; **universal extensional quotient obstruction** proving why `C2_NON_EXTENSIONAL_COMPOSITION` remains genuinely open without provenance or non-extensional foundations. |
| [`lean/GRF/ArbitraryCarrierGeneralizations.lean`](../lean/GRF/ArbitraryCarrierGeneralizations.lean) | GRF `E2`, `F2`, `D2`, `FormalHardening` | **6** | `5` / `1` / `0` | Upgrades key finite-witness results from `E2`, `F2`, and `D2` to universal polymorphic `{... : Type}` theorems: no context-free binary classifier; antitonic counterfactual necessity; pointwise preorder & incomparability; surjective non-collapsing fiber lifting of `IsSIW_Strong`; additive scalar masking of arbitrary participant harm on any `[DecidableEq I]`; universal anti-self-certification. |

---

## 2. Two Subtle `Classical.choice` Dependencies Caught and Eliminated

During `audit_lean.py` verification, two ported `LC-31b` definitions/proofs initially triggered `Classical.choice`:
1. `activateCause` in `RelationalProfunctorsAndOpenFibers.lean` used `j == k` on `Fin nC` (which resolves through `DecidableEq`/`Classical.choice` in Lean 4.36.0's `BEq` chain). Replacing with `j.val == k.val` eliminated `Classical.choice` cleanly.
2. `euclideanRhythm_length_and_pulses` in `ReciprocalInductionAndCadence.lean` used `omega` on the final arithmetic identity. Replacing with `exact ⟨Nat.add_sub_of_le h, Nat.add_zero k⟩` eliminated `Classical.choice` cleanly.

All **49** newly added audited theorems are now strictly choice-free (`21` pure `0`-axiom, `28` intuitionistic `[propext]`/`[Quot.sound]`).

---

## 3. Honest Status of Open Conjectures & Boundaries

- **`C2_NON_EXTENSIONAL_COMPOSITION` remains OPEN** (not falsely closed): `DynamicInterfaceAndNonExtensionalAudit.lean` shows dynamic open-arity lists and provenance-retaining trees handle unbounded spawning and `CE127` twin separation, while `extensional_interface_quotient_obstruction` proves that *any* purely extensional quotient `ext : H → B` identifying distinct histories irreversibly prevents downstream separation.
- **No empirical claims added:** All results are formal structural invariants, countermodels, and universal constructive theorems.
- **Living Calculus remains suspended**; public/private repository boundaries are preserved.
- **`13` non-kernel pending/open items** in `lean/dependency_registry.json` remain unchanged and cleanly isolated.

---

## 4. Stage-2 Deepening — Wiring Recovered Sources Into Existing GRF Phases (`+19` Choice-Free Theorems; `107` Files Clean, `483` Audited Theorems)

**Final Verification (`python3 lean/scripts/audit_lean.py`):** **PASSED**
- **107** Lean files clean *(up from 103)*
- **483** audited theorems *(exact `+19` from 464; `+68` total in Cycle-2 consolidation)*:
  - `pure_constructive_0_axioms`: **250** (`+11`)
  - `intuitionistic_quotient_no_choice`: **230** (`+8`)
  - `classical_choice`: **3** *(unchanged — all 68 new theorems are 100% choice-free)*
- **Dependency registry:** **2,914** declarations (**919** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits across all 4 Stage-2 Lean modules.

| Stage-2 Module | Target GRF Phases | Source Lineage | Theorems | Axiom Profile (`[]` / `[propext|Quot]` / `choice`) | Core Contribution |
| --- | :---: | --- | :---: | :---: | --- |
| [`lean/GRF/CTNetMorphismsAndTransfer.lean`](../lean/GRF/CTNetMorphismsAndTransfer.lean) | **X, W+, F2** | Popoff & Andreatta (2023 Def. 6 & §4 p. 11), Bénabou (1973), Falkenhainer–Forbus–Gentner (1986 SME) | **5** | `4` / `1` / `0` | Commuting `CTNetMorphism` preserves class equivalence; collapsing local shifts destroy `IsSIW_Strong`; universal associativity of profunctor composition `P ⋄ Q`; fiber-widening 1→2→4 composition; SME systematicity vs. surface matching. |
| [`lean/GRF/OpenFiberAndReciprocalBridges.lean`](../lean/GRF/OpenFiberAndReciprocalBridges.lean) | **B2, C2, E2, F2, W+** | Meyer & Dickinson (2016), Khaliq & Carroll (2013), Kleinberg (1999) | **5** | `2` / `3` / `0` | Single unmutated cause with dual contextual role (`E2`); composite realization without single carrier (`C2`); distributed hub demotion without central controller (`B2`); asymmetric left-vs-right bipartite disclosure (`F2`); exact reciprocal fixed point insufficient for `IsSIW_Strong` (`W+` boundary). |
| [`lean/GRF/HierarchicalBayesAndFullCostMDL.lean`](../lean/GRF/HierarchicalBayesAndFullCostMDL.lean) | **W+, F2** | Temperley (2009), Wiseman & Gefner (2007 §4.1), Rissanen (1978 MDL) | **5** | `5` / `0` / `0` | Two-level joint Bayesian ranking inversion over single-level MAP; joint MAP still separated from `IsSIW_Strong`; lossless split-stream codec even under arbitrary wrong split; full-cost MDL codebook illusion; minimal MDL ≠ `IsSIW_Strong`. |
| [`lean/GRF/EuclideanCadenceVsRenewal.lean`](../lean/GRF/EuclideanCadenceVsRenewal.lean) | **X, V2, W+, F2** | Toussaint (2005), Bjorklund (2003) | **4** | `0` / `4` / `0` | `E(3, 8)` tresillo cycle satisfies `IsSIW_Strong`; uniform `E(0, n)`/`E(n, n)` lack onset contrast; universal `n`-step periodicity ceiling; strictly monotone open renewal escapes every periodic ceiling. |
