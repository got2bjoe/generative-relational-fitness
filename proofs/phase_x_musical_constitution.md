# Phase X Formal Proofs & Provenance Audit (`X1–X10`, `CE57–CE62`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Lean 4 Kernel Modules (`15` audited theorems: `8` zero-axiom `[]`, `7` `['propext']`, `0` `Classical.choice`):**
- **Stage 1 (Independent Mathematical Music Theory — ZERO `GRF.*` Imports):**
  - [`lean/GRF/MusicTransformationalTheory.lean`](../lean/GRF/MusicTransformationalTheory.lean) (`X1–X2`, `3` theorems, all `0` axioms `[]`)
  - [`lean/GRF/HarmonicProportionsAndClosure.lean`](../lean/GRF/HarmonicProportionsAndClosure.lean) (`X1–X2`, `3` theorems: `1` `0`-axiom `[]`, `2` `['propext']`)
- **Stage 2 (GRF Correspondence, Information/Noise & Adversarial Refutations `CE57–CE62`):**
  - [`lean/GRF/MusicalInformationAndNoise.lean`](../lean/GRF/MusicalInformationAndNoise.lean) (`X3–X4`, `3` theorems: `2` `0`-axiom `[]`, `1` `['propext']`, `CE57–CE58`)
  - [`lean/GRF/MusicalCompoundingAndIsomorphism.lean`](../lean/GRF/MusicalCompoundingAndIsomorphism.lean) (`X5–X7`, `3` theorems, all `['propext']`, `CE59–CE60`)
  - [`lean/GRF/HarmonicSelectivityAndObstruction.lean`](../lean/GRF/HarmonicSelectivityAndObstruction.lean) (`X8–X9`, `3` theorems: `2` `0`-axiom `[]`, `1` `['propext']`, `CE61–CE62`)
- **Pure-Stdlib Companion Suite:** [`experiments/phase_x_musical_constitution.py`](../experiments/phase_x_musical_constitution.py) → [`experiments/phase_x_results.json`](../experiments/phase_x_results.json).

---

## 1. Epistemic Provenance Table (Stage 1 Established Math vs. Stage 2 Original Extensions)

| Result / Theorem | Epistemic Status | Primary Scholarly Source (`DGX Corpus`) | Exact Axiom Footprint |
|---|---|---|---|
| `x2_lewin_theorem_2_3_2_identity_and_inverse` | **Repro (New Lean 4 Proof)** | Lewin (1987), *Generalized Musical Intervals and Transformations* (*GMIT*), Def. 2.3.1 & Thm. 2.3.2 (p. 26) | `[]` (`0` axioms) |
| `x2_crans_fiore_dihedral_plr_commutativity` | **Repro (New Lean 4 Proof)** | Crans, Fiore & Satyendra (2008 / arXiv:0711.1873v2, `X-F10`), *Musical Actions of Dihedral Groups* | `[]` (`0` axioms) |
| `x2_euclidean_rhythm_complementarity_and_rotation` | **Repro (New Lean 4 Proof)** | Toussaint (2005), *The Euclidean Algorithm Generates Traditional Musical Rhythms* (`X-F14` context) | `[]` (`0` axioms) |
| `x2_mcclain_reciprocal_means_and_invariance` | **Repro (New Lean 4 Proof)** | McClain (1976), *The Myth of Invariance* (`X-F1`), Ch. 3 (pp. 26–29) | `['propext']` |
| `x2_pythagorean_and_syntonic_comma_obstructions` | **Repro (New Lean 4 Proof)** | McClain (1976) (`X-F1`); Barbour (1951), *Tuning and Temperament* (`X-F5`) | `['propext']` |
| `x2_mcclain_five_limit_expansion_and_comma_crowding` | **Repro + Constructive Extension** | McClain (1976) `60`-frame (`X-F1`) & McClain (1978), *The Pythagorean Plato* (`720, 5040`, `X-F2`) | `[]` (`0` axioms) |
| `x3_contextual_pitch_role_constitution` | **New Formal Result** | Original GRF Phase X3 test over `pitch12GIS` | `['propext']` |
| `x4_ce57_equal_entropy_underdetermines_musical_organization` | **New Refutation (`CE57`)** | Original GRF refutation contrasting Shannon marginal uniformity with `Differentiates` + Pearce & Wiggins (2012) `IDyOM` | `[]` (`0` axioms) |
| `x4_ce58_fixed_reproduction_fails_generative_transposition` | **New Refutation (`CE58`)** | Original GRF refutation testing transposition covariance `T_k` | `[]` (`0` axioms) |
| `x5_ce59_musical_compounding_requires_boundary_compatibility` | **New Refutation (`CE59`)** | Original GRF synthesis connecting `Phase L2` `PartialOpCompat` `(C1)` to voice-leading boundaries | `['propext']` |
| `x6_ce60_gis_embeds_in_grf_but_symmetry_causes_permissive_triviality` | **New Obstruction (`CE60`)** | Original GRF functor `gisToGRF` proving `GIS` symmetry induces universal `100%` saturation (`IsSIW_Strong` failure) | `['propext']` |
| `x7_musical_expectation_presupposes_relational_quotient_vs_modal_equiv` | **New Equivalence & Test** | Pearce & Wiggins (2012), *Auditory Expectation: Information Dynamics of Music*, `IDyOM` vs `CE51` | `['propext']` |
| `x8_ce61_comma_loop_holonomy_and_generative_dissonance` | **New Refutation (`CE61`)** | Original synthesis combining syntonic comma holonomy (`81/80`) with generative dissonance trajectories | `['propext']` |
| `x9_ce62_permissiveness_selectivity_collapse_unification` | **New Unifying Theorem (`CE62`)** | Original Phase X9 structural collapse theorem unifying `GIS`, McClain crowding, `IsSIW_Strong`, & `GRFSpace` | `[]` (`0` axioms) |
| `x9_living_calculus_gis_vs_voice_modulation_bridge` | **New Comparative Bridge** | Phase T8 `RootModulationAlgebra` (`CE41`) vs `GIS` invertible intervals | `[]` (`0` axioms) |

---

## 2. Summary of Stage-1 Independent Music-Theory Proofs (`X2`)

1. **`x2_lewin_theorem_2_3_2_identity_and_inverse` (`[]`):** Proves purely from `SimpleGroup` and Lewin's Conditions `(A)` & `(B)` (without probabilities, metrics, tuning assumptions, or `Nat` clocks) that `int s s = one` and `int t s = inv (int s t)`, plus constructs finite `pitch12GIS` (`12` pitch classes).
2. **`x2_crans_fiore_dihedral_plr_commutativity` (`[]`):** Establishes over all `24` consonant triads (`Triad := P12 × Bool`) that Neo-Riemannian involutions `P, L, R` commute with dihedral transposition `T_1` and inversion `I_0` (realizing the `D_24` centralizer duality).
3. **`x2_euclidean_rhythm_complementarity_and_rotation` (`[]`):** Proves across all `256` `Bar8` patterns that bitwise complement sums to `8` and cyclic rotation `rot8` preserves onset count and has order `8`, anchored on *tresillo* `E(3,8)` (`3` onsets) and *cinquillo* `E(5,8)` (`5` onsets).
4. **`x2_mcclain_reciprocal_means_and_invariance` (`['propext']`):** Proves `A * H = a * b`, `H ≤ A`, and `H = A ↔ a = b` strictly inside integer `Nat` arithmetic (`(6, 12) → A = 9, H = 8`).
5. **`x2_pythagorean_and_syntonic_comma_obstructions` (`['propext']`):** Proves `∀ a b, 1 ≤ a → 3^a ≠ 2^b` and `∀ a b c, 1 ≤ c → 2^a * 5^c ≠ 3^b` (with concrete witness `3^4 = 81 ≠ 80 = 2^4 * 5`).
6. **`x2_mcclain_five_limit_expansion_and_comma_crowding` (`[]`):** Verifies the `60`-frame and Plato canon (`60, 720, 3600, 5040, 216000`) and proves constructively that strictly shrinking tuning defects (`80^k < 81^k`) and strictly monotonic fifth chains (`3^m < 3^n`) prevent finite just-intonation closure without deliberate temperament selection.

---

## 3. Summary of Stage-2 Correspondence & Counterexamples (`CE57–CE62`)

- **X3 Contextual Constitution (`x3_contextual_pitch_role_constitution`):** Pitch `P12.p0` acts as `.tonic` in `.key0` and `.dominant` in `.key5`, refuting any context-free intrinsic classifier `IsIntrinsicTonic : P12 → Prop`.
- **CE57 Equal-Entropy Noise vs. Organization (`x4_ce57_equal_entropy_underdetermines_musical_organization`):** Uniform-marginal `noise4GRF` and cyclic `cadence4GRF` share marginal count `(1, 1, 1, 1)` (`2.0` bits), while separating `0/4` vs `4/4` differentiating states and diverging in conditional / `IDyOM` transition entropy (`2.0` bits vs `0.0` bits).
- **CE58 Reproduction vs. Generative Transposition (`x4_ce58_fixed_reproduction_fails_generative_transposition`):** Fixed memorization reproduces `[0, 4, 7]` identically at `T_0` yet fails `T_2` covariance, whereas `pitch12GIS` preserves exact intervals across all `12` transpositions.
- **CE59 Musical Compounding Boundary (`x5_ce59_musical_compounding_requires_boundary_compatibility`):** `voiceLeadComp` satisfies `(C2)` value congruence universally (`0` mismatches) yet breaks `(C1)` domain compatibility (`16` mismatches on `(false, false)` vs `(true, true)`), refuting `PartialOpCompat harmClass voiceLeadComp`.
- **CE60 `GIS → GRF` Permissive Saturation (`x6_ce60_gis_embeds_in_grf_but_symmetry_causes_permissive_triviality`):** Every invertible `GIS` embeds canonically into `GRFSpace` via `gisToGRF`, forcing `100%` carrier-wide `ViableKernel` saturation (`12/12`) and destroying `IsSIW_Strong`; imposing selective cadential boundary `pitch12CadenceGRF` restores both `IsSIW_Strong` and `TrajectorySustainedInfo` (`3/12` viable).
- **X7 Weighted Expectation Equivalence (`x7_musical_expectation_presupposes_relational_quotient_vs_modal_equiv`):** Full `WeightedExp` tables are `rfl`-bi-interpretable with `WeightedGRF`, whereas actual expectation weights (`ctxExpWeight`) vanish (`0 = 0`) unless factored through a relational `KeyContext` quotient (`2 ≠ 0`).
- **CE61 Comma Holonomy & Generative Dissonance (`x8_ce61_comma_loop_holonomy_and_generative_dissonance`):** Local consonant fifths return after `4` steps with a `81 ≠ 80` comma defect (`+21.506` cents); breaking out of stagnant consonant equilibrium `.consLoop` via dissonant `.tritone` irreversibly unlocks a 3-state differentiating `TrajectorySustainedInfo` cycle.
- **CE62 Permissiveness–Selectivity Collapse & Living Calculus Bridge (`x9_ce62_permissiveness_selectivity_collapse_unification`, `x9_living_calculus_gis_vs_voice_modulation_bridge`):** Proves universally across arbitrary types `X` and `GRFSpace W P` that total permissiveness collapses both `IsSIW_Strong` and `Differentiates` to zero, uniting Phase V1, X2 comma crowding, and `CE60`; contrasts invertible `GIS` intervals with Phase T8's non-commutative `GenVoice` operators (`CE41`).

---

## 4. Phase X Hardening Addendum (`X9.1–X9.4`, `CE69–CE70`)

- **Stage 1 (`ZERO GRF.*` Imports) — [`lean/GRF/AncientHarmonicMatrices.lean`](../lean/GRF/AncientHarmonicMatrices.lean):**
  - `xplus_mcclain_reciprocal_yantra_and_atlantis_octaves`: McClain (1976) Chart 3 `30:60` ratios, universal `3^p * 5^q` reciprocal corner law, Chart 25 `144,000 = 2^7 * 3^2 * 5^3`, & Chart 44–45 Atlantis sexagesimal octave doubles (`30:60` through `6480000:12960000`).
  - `xplus_octave_reduced_fifth_powers_distinct`: Explicit `octExp3 n` bracket `2^k ≤ 3^n < 2^(k+1)` & universal distinctness `m ≠ n → 3^m * 2^a ≠ 3^n * 2^b`.
  - `xplus_universal_arbitrary_small_harmonic_gaps`: Choice-free pigeonhole theorem proving distinct octave-reduced fifth pairs share a `1/M` bin for EVERY `M ≥ 1` (replaces bounded `N = 1..6` crowding extrapolation).
- **Stage 2 — [`lean/GRF/PhaseXHardening.lean`](../lean/GRF/PhaseXHardening.lean):**
  - **`CE69` (`xplus_ce69_labeled_gis_preserves_differentiation_vs_unlabeled_collapse`):** Unlabelled `gisRel` fails `IsSIW_Strong`, whereas labelled `gisToGRF` preserves `Differentiates` for all `i ≠ j` (correcting `CE60` scope wording & contradictory docstring in `MusicalCompoundingAndIsomorphism.lean`).
  - **`CE70` (`xplus_ce70_crowded_pitch_space_retains_selective_wisdom`):** Proves arbitrary `< 1/M` fifth crowding coexists with full `IsSIW_Strong` under selective `fifthStepRel` (density ≠ automatic loss of selectivity).
  - **`xplus_ce61_all_step_nonreturn_and_harmonic_synthesis`:** Upgrades `.tritone` non-return to `.consLoop` from `1` step to ALL step counts `∀ n : Nat`.
- **Pure-Stdlib Companion Suite:** [`experiments/phase_x_plus_hardening.py`](../experiments/phase_x_plus_hardening.py) → [`experiments/phase_x_plus_results.json`](../experiments/phase_x_plus_results.json).


---

## 5. Phase X Source-Grounded Hardening Proofs (`ToposOfTriadsAndTimbreDuality.lean`, `PhaseXSourceHardening.lean`, `KappraffHarmonicLaw.lean`)

1. **`xpp_noll_triadic_stabilizer_monoid_and_discordance` (`X-F9`):** Exhaustive $144$-map classification over `Fin 12 × Fin 12` establishing the $8$-element closed non-commutative, non-invertible stabilizer monoid `A({0,1,4})`, overtone orbit `0 ↦ 1 ↦ 4 ↦ 1`, and unique fifth-pair violator `(1,11)` mapping `4 ↦ 9`.
2. **`xpp_sethares_timbre_scale_role_reversal` (`X-F4` §6.3):** Formal stability role reversal between `.fifth` and `.tritone` across `.harmonic` and `.tritonic` spectral contexts.
3. **`xpp_plato_timaeus_leimma_and_atlantis_diaschisma` (`X-F2`):** Exact integer identities clearing *Timaeus* `(4/3)/(9/8)^2 = 256/243` (`3^5 < 2^8`) and Atlantis *diaschisma* `2025 : 2048` (`45^2 < 2^11`).
4. **`CE73` (`xpp_ce73_consonance_not_intrinsic_to_interval_or_timbre_alone`, `0` axioms `[]`):** Proves BOTH `0` interval-only AND `0` timbre-only intrinsic classifiers match `setharesStable`, while coupled `timbreResolveStep` realizes `IsSIW_Strong`.
5. **`CE74` (`xpp_ce74_noll_noninvertible_monoid_vs_gis_group_selectivity`):** Realizes triad-selective `IsSIW_Strong` via Noll's non-invertible monoid `mkAff 1 3`, refuting group-invertibility necessity alongside `GenVoice` (`CE41`).
6. **`x_berry_fiore_hexatonic_smoothness_and_duality` + `x_berry_fiore_group_closure_and_exact_centralizer` (`X-F13` Thm 3.9, both `0` axioms `[]`) & `CE75` (`0` axioms `[]`):** Maximal 1-semitone smoothness across `HexTriad`, `PL × T/I` closed composition + exact unique centralizer (`C_{End(Hex)}(PL) = TIStab`), and multidimensional fitness separation (`experiments/phase_xy_hexatonic_and_braids.py`, `experiments/phase_x_kappraff_and_audit_fixes.py`).
7. **Kappraff (2006 & 2007 Bridges) Independent Reconstruction ([`lean/GRF/KappraffHarmonicLaw.lean`](../lean/GRF/KappraffHarmonicLaw.lean), `ZERO GRF.*` imports):**
   - `x9_kappraff_nicomachus_triple_mean_table` (`['propext', 'Quot.sound']`): Universal geometric, arithmetic, and harmonic triple-mean identities for all `p q : Nat` in Nicomachus's `2^p * 3^q` matrix.
   - `x9_kappraff_spiral_fifths_vs_just_numerosity_and_triads` (`0` axioms `[]`): Contrasts `3^12 = 531441` spiral fifths (`> 2^19 = 524288`) against the `14`-entry `360 ≤ v < 720` Just lattice + exact `4:5:6` and `10:12:15` triadic proportions.
   - `x9_kappraff_tritone_bracket_49_50_and_pythagorean_enclosure` (`0` axioms `[]`): Proves `35 * 70 = 49 * 50 = 2450`, `49² < 2*35² < 50²`, and `7/5 < 729/512 < 10/7` (`25088 < 25515 < 25600`).
