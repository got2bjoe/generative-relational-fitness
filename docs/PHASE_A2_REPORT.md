# Phase A2 — Technical Report: The Generative Participation of Derivative Ontology (`A2.1–A2.14`, `CE97–CE106`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Machine-Checked in Core Lean 4 (`v4.36.0`, `-DwarningAsError=true`, `0` `Classical.choice` across all `13` new Phase A2 theorems/counterexamples) + Pure-Stdlib Python Verification Suite (`experiments/phase_a2_derivative_participation.py`).  
**Scope Note:** Strictly secular mathematical, scientific, and philosophical investigation adhering to established public/private separation boundaries.

---

## Plain-English Summary

Phase A2 asks a concrete, grounded question: **once stable things ("records," "forms," "structures," or "identities") come into existence as derivatives of ongoing relational processes, can those derivative structures turn around and actively help generate, sustain, or transform future possibilities—without reversing what is constitutively prior?**

Across Phases A–Z+, we preserved three exact foundational propositions:
- **Information** is consequential differentiation.
- **Intelligence** is the organization of information.
- **Wisdom** is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.

Earlier phases concentrated heavily on guarding against *reification* (mistaking stable snapshots for primary substances). Phase A2 turns the lens around: if derivative forms are treated *only* as passive shadows or inert waste, we miss half of how real complex systems actually work—and we create an *inverse* blind spot. At the same time, if we overclaim what a derivative form does, we collapse back into either naive substance metaphysics or ordinary state-space augmentation `(W × D)`.

Phase A2 tests this question rigorously in Lean 4 and pure-stdlib Python:
1. **Authentic Independent Mechanisms (`A2.10`):** Reconstructs Hordijk–Steel–Dittrich (2018) Theorem 2(iii) (`hsdCrs`, where a catalytic sub-cycle `{r3, r4, r5}` is **not origin-generated** from food `F` yet self-maintains `S·v = [0, +1, +1] ≥ 0` once molecule `110` already exists), Simon (1962) Watchmaker exponential stability (`(99/100)^10 > 0.9` vs `((99/100)^10)^100 < 1/20000`), Turing (1952) / Prigogine (1977) diffusion-driven symmetry breaking, and Gross–Blasius (2008) adaptive rewiring.
2. **Derivative Necessity Without Fundamentality Reversal (`CE97–CE98`):** Proves formally that a derivative can be strictly necessary for ongoing viability (`emergWithoutDeriv` fails while `emergWithDeriv` passes `IsSIW_Recurrent`), while relational constitution strictly retains `ConstPrior` over realized derivative viability. Also shows bit-identical origins diverge purely from wider context (`CE97`).
3. **Two Distinct Polarities & Non-Universality of Binary Opposition (`CE99`):** Keeps foundational reciprocity strictly separate from internal persistence/dissolution modes (without biological life/death assumptions, honoring the Dec 8 clarification). Verifies all `6` A2.5 derivative modes cleanly, AND **proves binary internal polarity is NOT universal**: both a non-binary 3-mode cycle (`triModeStep`) and a sink-free monotonic system (`noPolarityStep`) satisfy `IsSIW_Strong`.
4. **Records, Roles, Activation, Pathology & Scale (`CE100–CE105`):** Formalizes high-consequence poisoning derivatives (`poisonSys`, `CE100`), operational vs. descriptive bit-identical records preserving `CE51` (`CE101`), Karoubi idempotent roles + boundary-compatible composition (`CE102`), external reset vs. endogenous renewal + all `4` activation directions independently (`CE103`), cross-scale derivative quotient lifting vs. collapse erasure (`CE104`), and the Phase T inverse blind spot + 3-way separation of wisdom's components (`CE105`).
5. **Strict Methodological Honesty (`CE106`):** Proves extensionally by exact `rfl` isomorphism that `(W × D) → (W × D) → Prop` equals ordinary state-space augmentation, and constructs a strong substance-first rival (`substFirstTransition`) satisfying `IsSIW_Strong` + `IsSIW_Recurrent`—proving any ontological asymmetry must rest on genuine origin/intervention structure (`A2.4`, `CE98`), not bare transition-graph impossibility.

---

## Complete Section Coverage Ledger (`A2.1–A2.14`)

| Section | Core Inquiry | Artifact & Primary Witness | Epistemic Status |
|---|---|---|---|
| **A2.1** | Archaeology across Phases A–Z of implicit derivative ontology assumptions | Ledger in §4 below + [GRF/PhaseZHardening.lean](../lean/GRF/PhaseZHardening.lean) (`CE85–CE86`, `CE96`) | **Interpretive + Verified Links** |
| **A2.2** | Taxonomy of 8 substantival / stabilized forms | `SubstCat` (8 constructors) + `a2_ce97_substantival_taxonomy_and_identical_origin_divergence` | **Machine-Checked (`0` axioms)** |
| **A2.3** | Mechanisms of derivative becoming (context-dependence & structural stabilization) | `hsdCrs`, `simon_1962`, `adaptiveCoevStep`, `operationalRecSys`, `GluedModuleRel` | **Machine-Checked + Python** |
| **A2.4** | Derived necessity without fundamentality reversal (`ConstPrior`) | `a2_ce98_derivative_necessity_without_fundamentality_reversal` (`ConstPrior`, `hsdCrs`, `openDerivStep`) | **Machine-Checked (`['propext', 'Quot.sound']`)** |
| **A2.5** | Two distinct polarities (non-biological) + 6 modes + plurality/no-polarity check | `a2_ce99_two_polarities_six_modes_and_plurality_test` (`DerivMode`, `triModeStep`, `noPolarityStep`) | **Machine-Checked (`['propext']`)** |
| **A2.6** | Active/derivative reciprocal activation (4 directions) & endogenous vs. external reset | `a2_ce103_endogenous_vs_external_reset_and_four_reciprocal_directions` | **Machine-Checked (`0` axioms)** |
| **A2.7** | Operational vs. descriptive records + `CE51` modal equivalence boundary | `a2_ce101_operational_vs_descriptive_records_and_ce51_boundary` | **Machine-Checked (`0` axioms)** |
| **A2.8** | Composite roles, Karoubi idempotents & Simon/boundary composition | `a2_ce102_composite_role_emergence_karoubi_and_boundary_composition` | **Machine-Checked (`['propext']`)** |
| **A2.9** | Recursive Phase T inverse blind spot (snapshot vs. raw flux) | `a2_ce105_phase_t_inverse_blindspot_and_three_component_wisdom_split` | **Machine-Checked (`['propext', 'Quot.sound']`)** |
| **A2.10** | Independent reconstruction of Hordijk, Simon, Turing/Prigogine, Gross–Blasius | `GRF/A2SourceFoundations.lean` + `experiments/phase_a2_derivative_participation.py` | **Machine-Checked + Python (`A2_TURING_PDE`, `A2_GB_BIFURC` isolated)** |
| **A2.11** | Constructive mathematical investigations (`a–j` minimum-test matrix) | `CE97–CE106` (detailed matrix in §3 below) | **Machine-Checked (`0` `Classical.choice`)** |
| **A2.12** | Pathology (high-consequence poisoning) & 3-way wisdom component split | `CE100` (`poisonSys`) + `CE105` (`silentUniformLoop`, `conseqOnlyOneShot`, `branchIntoSink3`) | **Machine-Checked** |
| **A2.13** | Honest equivalence vs. ordinary state augmentation `(W × D)` | `a2_ce106_honest_state_augmentation_equivalence_and_substance_rival` (`rfl` isomorphism) | **Machine-Checked (`0` axioms)** |
| **A2.14** | Strongest rivals (substance-first & `CompleteModalInfo` underdetermination) | `substFirstTransition` (`IsSIW_Strong` + `IsSIW_Recurrent`) & preserved `CE51` | **Machine-Checked (`0` axioms)** |

---

## Constructive Minimum-Test Matrix (`A2.11a–j`, Derived vs. Witness Separation)

| Test | Criterion Tested | Lean / Python Evidence | Derived vs. Witness & Limitations |
|---|---|---|---|
| **A2.11a** | Identical origin `(origin0 → derivShared)`, divergent global continuation | `CE97` (`derivGenBranch` vs `derivDeadBranch` vs `derivDeadTerminal`) | **Constructed consistency witness** establishing logical non-determination |
| **A2.11b** | Necessary-without-primary catalysis (`¬ F-gen` or dead origin + viable catalyst) | `CE98` (`emergWithoutDeriv` vs `emergWithDeriv` + `ConstPrior`) + **derived `hsdCrs`** (`v=(0,0,4,3,2)`) | **Derived algebraic closure** (`hsdCrs`) + finite witness (`emergWithDeriv`) |
| **A2.11c** | Bit-identical records (`(true, true)`), divergent operational vs. passive agency | `CE101` (`operationalRecSys` vs `descriptiveRecSys` + `CE51` preserved) | **Constructed separation** scoped to static records vs. full `CompleteModalInfo` |
| **A2.11d** | Composite role emergence absent from isolated atomic parts | `CE102` (`roleComp 1 1 = 1` Karoubi idempotent + `activeMod`/`derivMod` halves failing alone) | **Constructed semigroup + gluing** (`CompatibleGluing` supplies interface) |
| **A2.11e** | Simon modular survival advantage (`q^(mk) < q^k D^((m-1)k)`) | `a2_simon_stable_intermediate_forms_advantage` + `verify_simon_1962()` (`Fraction`) | **Derived universal arithmetic theorem** |
| **A2.11f** | High-consequence destructive poisoning vs. restored clean carrier | `CE100` (`poisonSys` vs `cleanHostSys`) | **Constructed pathological witness** |
| **A2.11g** | Finite bounded vs. open unbounded derivative recursion | `CE98` (`emergWithDeriv` 2-cycle vs `openDerivStep` `k ↦ k+1`) | **Constructed unbounded witness** (does not invent new rules `ruleEmergGRF` endogenously) |
| **A2.11h** | Cross-scale derivative lifting vs. forward collapse under quotient | `CE104` (`flip2Rel → MicroDerivRel` via `CE89`, `πUnit4 → unitCollapseRel` fails `CE94`) | **Derived theorem (`CE89`/`CE94`)** instantiated on derivative states |
| **A2.11i** | External cofactor reset vs. genuinely autonomous endogenous renewal | `CE103` (`extResetSys false` vs `extResetSys true` vs `endoRenewalSys`) | **Constructed three-way control** |
| **A2.11j** | All 4 reciprocal activation directions independently (`A→D, D→A, D→D, A↔D`) | `CE103` (`dirActiveToDeriv`, `dirDerivToActive`, `dirDerivToDeriv`, `dirMutualCoAct`) | **Four constructed witnesses**; shows universal reciprocity is unnecessary |

---

## Phase A–Z Retrospective Epistemological Archaeology (`A2.1`)

1. **Phases A–P (Quantum & Informational Baselines):** Reified finite probability distributions and channel transitions into discrete outcome sets/relations without modeling how stabilized tokens become active scaffolds (`E`, `G`, `H`, `L`, `M`).
2. **Phases Q–U (GRF World & Endogenous Boundaries):** Introduced `Fit : W → P → W → Prop`, temporarily reproducing classical subject–verb–object ontology (`U` boundaries partially endogenized transitions while retaining discrete states).
3. **Phase T (Epistemological Interruption):** Exposed linguistic reification via Process-D/Occurrence-B/Exclusion-C worlds (`CE35–CE38`), creating the methodological rule to audit both object-bias and anti-object blind spots.
4. **Phases V–W+ (Constitution, Fundamentality & Hardening):** Proved `ConstPrior`, `MutConst`, `CE51` modal equivalence, and hardened `IsSIW_Strong` (`CE53–CE56`), leaving open how derivative records re-enter becoming.
5. **Phases X–Z & Corrective Audit (`CE57–CE96`):** Identified inert scaffold reuse (`CE85`), unified origin/genesis/post-genesis separation (`CE86`, `CE96`), conditional `MutConst` (`CE92`), and non-stagnant core `IsSIW_Recurrent` (`CE87`, `CE93`)—setting the exact starting boundary for Phase A2.

---

## Primary Source Provenance & Availability Ledger (`18` Items)

- **Extracted & Locally Verified in Session:**
  - `A2-F1` Hordijk, Steel & Dittrich (2018) *New J. Phys.* 20:015011 — **full text extracted (`52 KB`), Theorem 2(iii) Fig. 3 mechanized in Lean (`hsdCrs`) & Python**.
  - `A2-F4` Simon (1962) *Proc. Am. Philos. Soc.* 106(6):467–482 — **full text extracted (`74 KB`), p. 470 watchmaker math mechanized in Lean & Python**.
  - `A2-F5` Prigogine (1977) Nobel Lecture — **full text extracted (`44 KB`), §§2–4 Brusselator instability checked in Python**.
  - `A2-F8` Gross & Blasius (2008) `arXiv:0709.1858` — **full text extracted (`70 KB`), adaptive rewiring vs. frozen topology checked in Lean & Python**.
  - `A2-F6` Turing (1952) *Phil. Trans. R. Soc. B* 237 — **PDF retrieved (`5.3 MB`, 1952 scan); discrete `2×2` instability proved in Lean (`A2_TURING_PDE` isolated)**.
  - `A2-F2 / A2-F7` Montévil & Mossio (2015) and Baez & Pollard (2017) — previously extracted under multiscale corpus and reused from verified modules.
- **Blocked / Unavailable Externally (Explicitly Recorded):**
  - `A2-P1 / A2-P2` Kauffman (1993, book), Jain & Krishna (2001 PNAS `96.18.10242`), England (2013 *J. Chem. Phys.*), Eigen & Schuster (1979, book), Scott & Nelson (`arXiv:1304.2442` resolved to an unrelated nuclear physics paper and was excluded; PNAS DOIs `96.18.10242` / `1314922110` returned HTTP `403` and EuropePMC returned `500` — left unretrieved without bypassing access controls).
  - Remaining book references (`Whitehead`, `Bateson`, `Deacon`, `Jonas`, `Prigogine–Stengers`, `Polanyi`, `Stiegler`, `Latour`) cited structurally from verified secondary/conceptual context without fabricating page proofs.

---

**Cumulative Repository Verification (`audit_lean.py`):** `86` Lean 4 files clean (`0` `sorry`/`admit`/`axiom`/`opaque`/`constant`, `-DwarningAsError=true`), `304` audited theorems (`171` pure `0`-axiom `[]`, `130` intuitionistic choice-free, **`3` legacy `Classical.choice` unchanged**), `1,784` exported declarations (`548` kernel theorems), `CE1–CE106`, `10` isolated non-kernel Stage-2/open items (`A2_TURING_PDE` and `A2_GB_BIFURC` added).
