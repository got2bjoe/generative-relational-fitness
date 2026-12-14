# Phase A2 — Technical Report (A2+ Corrected): The Generative Participation of Derivative Ontology (`A2.1–A2.14`, `CE97–CE110`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Machine-Checked in Core Lean 4 (`v4.36.0`, `-DwarningAsError=true`, `0` `Classical.choice` across all `18` Phase A2 & A2+ theorems/counterexamples) + Pure-Stdlib Python Verification Suite ([phase_a2_derivative_participation.py](../experiments/phase_a2_derivative_participation.py)).  
**Scope Note:** Strictly secular mathematical, scientific, and philosophical investigation adhering to established public/private separation boundaries.

---

## Plain-English Summary

Phase A2 investigates a clear, grounded question: **once stable patterns, records, or forms emerge as derivatives of relational processes, can those derivative structures actively help generate, sustain, or unlock future possibilities—without reversing what is constitutively prior?**

We preserve the three charter propositions verbatim:
- **Information** is consequential differentiation.
- **Intelligence** is the organization of information.
- **Wisdom** is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.

Following ChatGPT's independent review (`36eb6c5`) of candidate `57632f5`, **Phase A2+ (`CE107–CE110` + `a2_hsd_full_food_strict_flux_and_bootstrap_interventions`)** corrects mathematical witnesses, restores the exact original A2.2 (8 categories) and A2.5 (6 modes) taxonomies, fixes literature DOI attributions against `SOURCE_MANIFEST.md`, and strictly marks partially met objectives honestly rather than overclaiming:

1. **Full Fig. 3 Autocatalytic & Strict COT Reconstruction (`A2.10`, `A2SourceFoundations.lean`):** Alongside the 8-species `hsdCrs`, `hsdFullCrs` reconstructs all 6 Fig. 3 food molecules (`0, 1, 00, 01, 10, 11`), proves for *every* iteration bound `n` that `F` alone has **zero CAF** bootstrap (`1100, 110 ∉ cafClosure`), derives availability `1100 → 110 → 110110` when `1100` is present, and verifies expanded steady-state balance under **strict `v = (0, 0, 5, 4, 3)`** (`2v₅ > v₃ > v₄ > v₅`, positive `outflow = (1,1,1)` on `{110, 11011, 110110}`, zero on absent `1100`, zero on disabled `r1, r2`), with matched seed-removal failure.
2. **Watchmaker Scaling & Physical Reconstructions:** Simon's theorem proves `q^(mk) < q^k D^((m-1)k)` for all `0 < q < D`, while Python separates single-attempt survival ratio (`(99/100)^10 / (99/100)^1000 ≈ 20,948.71`) from Simon p. 470's expected total assembly-time estimate (`(1/111) · (100/5) · (p10/p1000) ≈ 3,774.54`, `~4,000×`). Turing's 2×2 linearization and Gross–Blasius finite `adaptiveCoevStep` are verified in scope, while continuous PDEs/mean-field bifurcations remain isolated in `UNPROVED_OR_EXTERNAL_ITEMS` (`A2_TURING_PDE`, `A2_GB_BIFURC`).
3. **Corrected Polarity Scope & Restored Taxonomies (`CE107`, `CE108`):**
   - `CE99`'s `noPolarityStep` `(n, b) → (n+1, !b)` carries an explicit **binary alternating quotient factor** (`projPol (n, b) = b` surjecting and lifting onto `flip2Rel`, proved in `CE107`), and `Fin 3 ≄ Fin 2` is a cardinality obstruction. Universal binary internal polarity therefore remains **open** (neither forced nor refuted), keeping Dec 8's non-biological rule intact.
   - `CE107` restores the **original 6 A2.5 modes** separated by derived graph-operational signatures (`evalOrigModeOps`), and `CE108` restores the **original 8 A2.2 categories** (`OrigSubstCat` with explicit non-equivalent mapping `origToSuppSubstCat`) linked to `hsdFullCrs`.
4. **Corrected Karoubi Split & A2.6 Activation Matrix (`CE109`, `CE110`):** `CE109` replaces `CE102`'s invalid non-identity witness with `roleComp 1 2 = 1 ≠ 2` and explicitly constructs the Karoubi retraction/section `(karoubiRetr, karoubiSect)`. `CE110` tests all four directional regimes between informational discrimination (`HasInfoContrast3`) and continuing relational core (`HasContCore3`) without forcing symmetry.
5. **Honest Rival Boundary (`CE106`):** Derivative-augmented transition dynamics `(W × D) → (W × D) → Prop` is strictly bi-interpretable (`rfl`) with ordinary state-space augmentation, and a strong substance-first model (`substFirstTransition`) passes both `IsSIW_Strong` and `IsSIW_Recurrent`. Thus, any explanatory contrast lies in asymmetric formation/intervention structure (`hsdFullCrs`, `CE98`), not extensional transition-graph impossibility.

---

## Complete Section Coverage Ledger (`A2.1–A2.14`) — Honest Status Classification

| Section | Objective | Status | Verified Basis & Exact Scope / Gaps |
|---|---|---|---|
| **A2.1** | Archaeology across Phases A–Z of derivative ontology | **Partly Met** | Summary ledger below anchored to `CE35–CE96`; not an exhaustive declaration-by-declaration archaeology |
| **A2.2** | Taxonomy of 8 original substantival / stabilized forms | **Satisfied (Restored `CE108`)** | Exact 8 original categories in `OrigSubstCat` + explicit mapping to supplemental `SubstCat` |
| **A2.3** | Mechanisms of derivative becoming | **Partly Met** | Derived finite autocatalytic mechanism (`hsdFullCrs`), Simon scaling, Turing 2×2, Karoubi split (`CE109`); continuous dynamical laws stay open |
| **A2.4** | Necessary-without-primary catalysis (`ConstPrior`) | **Partly Met** | Derived on `hsdFullCrs` (not F-generated cycle self-maintaining once formed) + witness `CE98`; `derivFundFam 0 := s.val < 4` is stipulated inclusion, universal primacy remains open |
| **A2.5** | Two polarities (non-biological) + original 6 modes | **Partly Met (`CE107`)** | `ReciprocalPol` vs `AbsorbingPol` non-biological; original 6 A2.5 modes separated operationally (`evalOrigModeOps`); general binary internal polarity left **open** (`projPol` quotient shows `noPolarityStep` had hidden binary factor) |
| **A2.6** | Directional activation (4 regimes) & external reset vs. endogenous | **Satisfied (`CE103`, `CE110`)** | `CE103` separates reset vs endogenous; `CE110` tests `HasInfoContrast3` vs `HasContCore3` across all 4 regimes (both, neither, info-only, boundary-gated) without forced symmetry |
| **A2.7** | Operational vs. descriptive records + `CE51` equivalence | **Satisfied (Scoped, `CE101`)** | Bit-identical initial datum diverges in two-cycle vs fixed display while preserving `CE51` `CompleteModalInfo` |
| **A2.8** | Composite roles & Karoubi stabilization | **Partly Met (`CE102`, `CE109`)** | Explicit associative semigroup + valid `roleComp 1 2 = 1 ≠ 2` + explicit Karoubi split `(karoubiRetr, karoubiSect)`; `activeMod`/`derivMod` inherit `CompatibleGluing` (`CE88`) |
| **A2.9** | Recursive Phase T inverse blind spot | **Partly Met (`CE105`)** | Formalized snapshot vs pure flux finite proxies; broader phenomenological/grammatical inquiry stays interpretive |
| **A2.10** | Independent reconstruction of 18 literature items | **Partly Met** | Full HSD Fig. 3, Simon p. 470, Turing 2×2, Gross–Blasius core + earlier Montévil–Mossio & Baez–Pollard; 1 unread free PDF, 2 paywalled, 7 books, and `A2_TURING_PDE` / `A2_GB_BIFURC` remain open |
| **A2.11** | Constructive minimum-test matrix (`a–j`) | **Satisfied (`CE97–CE110`)** | See exact breakdown below separating derived consequences from consistency witnesses |
| **A2.12** | Pathology (poisoning) & 3-way wisdom component split | **Satisfied (Finite Proxies, `CE100`, `CE105`)** | High-contrast absorbing trap (`poisonSys`) vs `cleanHostSys`; independent finite separation of coherence, contrast, and non-trap continuation |
| **A2.13** | Honest equivalence vs. ordinary state augmentation `(W × D)` | **Partly Met (`CE106` Honest Negative)** | Exact `rfl` bijection proves extensional equivalence to `W × D`; asymmetric formation/intervention contrasts (`CE108`) documented without overclaiming |
| **A2.14** | Strongest rivals (substance-first & `CompleteModalInfo`) | **Partly Met (`CE106` Honest Negative)** | Enduring-object `substFirstTransition` satisfies `IsSIW_Strong` + `IsSIW_Recurrent`; exact origin-matched rival vs GRF explanatory gain stays an open boundary |

---

## Constructive Minimum-Test Matrix (`A2.11a–j`, Derived vs. Witness)

| Test | Criterion | Identifier | Epistemic Basis & Scope |
|---|---|---|---|
| **A2.11a** | Identical initial step, divergent global continuation | `CE97` (`derivGenBranch` vs `derivDeadBranch` / `derivDeadTerminal`) | **Constructed witness** establishing logical non-determination |
| **A2.11b** | Necessary derivative without fundamentality reversal | `a2_hsd_full_food_strict_flux_and_bootstrap_interventions` + `CE98` + `CE108` | **Derived algebraic bootstrap/flux theorem (`hsdFullCrs`)** + finite witness `CE98` |
| **A2.11c** | Bit-identical initial record, operational vs. passive agency | `CE101` (`sharedRecordDatum`, `operationalRecSys` vs `descriptiveRecSys`) | **Constructed separation** preserving `CE51` |
| **A2.11d** | Composite role emergence & Karoubi split | `CE102` + `CE109` (`karoubiRetr`, `karoubiSect`, `roleComp 1 2 = 1 ≠ 2`) | **Partly Met**: exact Karoubi split + glued modules inheriting `CompatibleGluing` (`CE88`) |
| **A2.11e** | Simon modular survival & assembly-time contrast | `a2_simon_stable_intermediate_forms_advantage` + `verify_simon_1962` / `verify_a2_plus_corrective_extensions` | **Partly Met**: universal derived survival inequality (`~20,949×` attempt ratio vs `~3,775×` p. 470 assembly-time estimate; not total compounding wisdom proof) |
| **A2.11f** | Destructive high-contrast sink vs. removal | `CE100` (`poisonSys` vs `cleanHostSys`) | **Constructed finite pathological witness** |
| **A2.11g** | Finite cycle vs. unbounded open progression | `CE98` (`emergWithDeriv` vs `openDerivStep`) | **Partly Met**: unbounded generation counter (not open-ended rule invention) |
| **A2.11h** | Cross-scale quotient lifting vs. erasure collapse | `CE104` (`flip2Rel → MicroDerivRel` vs `πUnit4 → unitCollapseRel`) | **Derived theorem (`CE89`/`CE94`)** instantiated on `cycle4Rel` |
| **A2.11i** | External cofactor reset vs. autonomous endogenous renewal | `CE103` (`extResetSys false` / `true` vs `endoRenewalSys`) | **Constructed three-way control** |
| **A2.11j** | Directional activation independence & asymmetry | `CE103` + `CE110` (`HasInfoContrast3` × `HasContCore3` 4-regime matrix) | **Constructed 4-regime proof** without forced symmetry |

---

## Reconciled Primary Source Ledger (`SOURCE_MANIFEST.md` — 18 Items Verified)

1. **Reconstructed & Executed Locally:**
   - `#5` **Hordijk, Steel & Dittrich (2018)** *New J. Phys.* 20:015011 (FREE, `52 KB` extracted) — full Fig. 3 `hsdFullCrs` mechanized in Lean (`A2-S1`, `A2-S4`) & Python (`no-CAF`, `(5,4,3)` strict flux).
   - `#15` **Simon (1962)** *Proc. Am. Philos. Soc.* 106(6):467–482 (FREE, `74 KB` extracted) — universal survival inequality in Lean (`A2-S2`) & p. 470 `~3,775×` expected assembly-time calculation in Python.
   - `#8` **Prigogine (1977/1978)** Nobel Lecture / *Science* 201 (FREE, `44 KB` extracted) — Brusselator diffusion-instability window checked in Python.
   - `#14` **Gross & Blasius (2008)** *J. R. Soc. Interface* 5(20):259–271 (FREE, `70 KB` extracted) — finite coevolutionary state-topology witness `adaptiveCoevStep` in Lean & Python (`A2_GB_BIFURC` open).
   - `#9` **Turing (1952)** *Phil. Trans. R. Soc. B* 237(641):37–72 (FREE, `5.3 MB` scanned PDF, partial OCR) — 2×2 diffusion-instability linearization proved in Lean (`A2_TURING_PDE` open).
   - `#1` **Montévil & Mossio (2015)** *J. Theor. Biol.* 372:179–191 (FREE, previously extracted in multiscale sources & reconstructed in `OpenNetworksAndConstraintClosure.lean`).
2. **Unread Free / Blocked / Paywalled / Book Items (Honestly Flagged, Zero Fabricated Reconstructions):**
   - `#4` **Pattee (2001)** *BioSystems* 60(1–3):5–21 (FREE URL listed in manifest, PDF not downloaded/read locally — informational vs dynamical separation treated structurally via `CE101`/`CE51`, not verbatim Pattee extraction).
   - `#12` **Laland, Odling-Smee & Feldman (1999)** *PNAS* 96(18):10242–10247 (`DOI:10.1073/pnas.96.18.10242`, PMC/PNAS access returned HTTP `403` directly — *prior report's misattribution to Jain & Krishna (2001) corrected here*).
   - `#16` **Hoel, Albantakis & Tononi (2013)** *PNAS* 110(49):19790–19795 (`DOI:10.1073/pnas.1314922110`, direct access returned HTTP `403` — *prior report's misattribution to Scott & Nelson corrected here*; multiscale coarse-graining addressed separately via `CE104`/`CE94`).
   - `#2` **Mossio, Saborido & Moreno (2009)** and `#6` **Kauffman (1986)** — PAYWALLED (unretrieved; organizational closure and RAF theory covered through `#1` Montévil & Mossio 2015 and `#5` Hordijk et al. 2018).
   - `#3` **Rosen (1991)**, `#7` **Feinberg (2019)**, `#10` **Waddington (1957)**, `#11` **Kauffman (1993)**, `#13` **Odling-Smee, Laland & Feldman (2003)**, `#17` **Ashby (1956)**, `#18` **Holland (1998)** — BOOK entries (unretrieved full monographs; referenced conceptually as context only).

---

**Cumulative Repository Verification (`audit_lean.py`):** `87` Lean 4 files clean (`0` `sorry`/`admit`/`axiom`/`opaque`/`constant`, `-DwarningAsError=true`), `309` audited theorems (`173` pure `0`-axiom `[]`, `133` choice-free intuitionistic, **`3` legacy `Classical.choice` unchanged**), `1,829` exported declarations (`555` kernel theorems), `CE1–CE110`, `10` isolated non-kernel Stage-2/open items (`A2_TURING_PDE`, `A2_GB_BIFURC` isolated).
