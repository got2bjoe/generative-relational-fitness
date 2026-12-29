# GRF Ontological Foundations & First Real-World Empirical Synthesis

**Date:** `2026-12-29`  
**Repository:** `got2bjoe/generative-relational-fitness` (`main`)  
**Toolchain:** Lean 4 `v4.36.0` (`-DwarningAsError=true`, `0` `sorry`/`admit`/`axiom`/`opaque`/`constant`)  
**Audit Status:** `python3 lean/scripts/audit_lean.py` **PASSED**  
- **110** Lean files clean *(up from 107)*
- **497** audited theorems *(exact `+14` from 483)*:
  - `pure_constructive_0_axioms`: **260** (`+10`)
  - `intuitionistic_quotient_no_choice`: **234** (`+4`)
  - `classical_choice`: **3** *(unchanged — all 14 new theorems are 100% choice-free)*
- **Dependency registry:** **2,964** declarations (**939** theorems), **127** formal refutations (`CE1–CE127`), **13** non-kernel pending/open items cleanly isolated.
- **Secular scan:** `0` hits across all 3 new Lean modules.
- **Living Calculus:** remains suspended; public/private publication boundaries preserved intact.

---

## 1. Plain-English Answer to the Original Thesis Question

The Foundational Research Charter asks whether GRF advances the **original ontology**—not merely theorem counts—across four distinct kinds of accomplishment: *mathematical verification*, *mathematical discovery*, *ontological discovery*, and *empirical discovery*.

This pass directly attacks the two biggest remaining gaps in the original thesis:
1. **Explanatory priority against the strongest rivals under novel composition, intervention, and endogenous change** (Workstream 1 — 3 new Core Lean 4 modules, `14` choice-free theorems).
2. **Real-world empirical testing across two independently established natural domains** (Workstream 2 — BiGG *E. coli* core metabolism + two Web of Life plant-pollinator mutualistic networks).

---

## 2. Workstream 1 — Ontological Advances Against Strongest Rivals (`14` Choice-Free Theorems)

| Module | Theorems | Axiom Profile (`[]` / `[propext|Quot]` / `choice`) | Strongest Rival / Question Confronted | What Is Established (and What Remains Open) |
| --- | :---: | :---: | --- | --- |
| [`lean/GRF/ProcessFirstVsStrongestRivals.lean`](../lean/GRF/ProcessFirstVsStrongestRivals.lean) | **5** | `4` / `1` / `0` | **Substance-attribute ontology**, **Pearl (2009) `do`-calculus**, **Montévil–Mossio (2015) constraint closure**, **Kolchinsky–Wolpert (2018) semantic information** | (1) No intrinsic-property map reflecting individual viability combined by *any* monotone binary rule (`AND`, `OR`, constants, projections) can predict pairwise composite viability when nonviable parts compose viably while viable parts compose nonviably. (2) Preserves `CE51` on closed isolated tables while proving two open couplings of identical closed tables yield opposite fitness (`IsSIW_Strong` vs. stagnant trap). (3) Fixed structural-equation `do`-clamping stays inside `range f`, while relational reconditioning unlocks outputs outside `range f`. (4) A strictly closed self-maintaining constraint loop stays trapped inside `C`, whereas a generative dissolution bridge escapes `C` to wider `IsSIW_Strong`. (5) A constant-state homeostat preserving Kolchinsky–Wolpert viability indefinitely fails `IsSIW_Strong` due to zero differentiation. |
| [`lean/GRF/UnifiedRelationalObstruction.lean`](../lean/GRF/UnifiedRelationalObstruction.lean) | **5** | `3` / `2` / `0` | **Unifying GRF's local-to-global obstructions** (Abramsky–Brandenburger 2011; Vorob'ev 1962; Fine 1982; `CE15`, `CE37`, `CE40`, `CE44`, `CE46`) | Unifies Borromean 3-way incompatibility (`CE37`), Möbius/deictic holonomy (`CE40`), and contextual ambivalence (`CE44`) under **one** `LocalCoverSystem` schema (locally satisfiable, zero global section); proves universal monotonicity under constraint refinement; proves the exact **algebraic boundary** separating possibilistic global sections from integer-weighted additive conservation deficits (`CE15`); proves universal `CE46` hitting-cut elimination; and proves the dual positive theorem: two subsystems failing `IsSIW_Strong` individually glue via a shared port into an `IsSIW_Strong` composite. |
| [`lean/GRF/EndogenousConstraintRewriting.lean`](../lean/GRF/EndogenousConstraintRewriting.lean) | **4** | `3` / `1` / `0` | **Endogenous rule rewriting**, **non-bijective coarse-graining**, and **relation–process co-constitution** (`CE7`, `CE27`, `CE32`, `CE43`, `CE56`, `f2_t6`) | (1) Clock-free endogenous rewriting `(s, R) ⇝ (s', R')` unlocks a previously inadmissible transition. (2) **Honest pathology:** endogenous rewriting can equally self-lock into a dead end failing `IsSIW_Strong` (self-modification ≠ wisdom). (3) A non-bijective lossy coarse-graining `Fin 3 → Bool` hides a real deadlock by projecting a dying sink onto an apparent `IsSIW_Strong` toggle, unlike relation-reflecting quotients. (4) Neither pure unconstrained process (zero differentiation) nor pure frozen static constraint (zero transition) satisfies `IsSIW_Strong`; both co-constitute viable becoming. |

*(Honest scope note: Theorem 1 in `ProcessFirstVsStrongestRivals.lean` explicitly restricts the refutation to **monotone** intrinsic-property combiners—leaving non-monotone combinatorial functions like XOR honestly acknowledged rather than overclaimed.)*

---

## 3. Workstream 2 — First Real-World Empirical Tests Across Two Natural Domains

Reproducible code: [`experiments/grf_empirical_natural_systems.py`](../experiments/grf_empirical_natural_systems.py)  
Exact machine-readable outputs: [`experiments/grf_empirical_results.json`](../experiments/grf_empirical_results.json) *(executed on Spark with `scipy.optimize.linprog` HiGHS solver)*.

### Domain A — *E. coli* Core Metabolism (BiGG `e_coli_core.json`, Orth et al. 2010)
- **Provenance:** `https://bigg.ucsd.edu/static/models/e_coli_core.json` · SHA-256 `7bedec10576cfe935b19218dc881f3fb14f890a1871448fc19a9b4ee15b448d8`
- **Model Scale:** `72` metabolites · `95` reactions · `137` genes · Wild-type aerobic glucose FBA biomass flux = **`0.873922`** *(exact textbook Orth et al. 2010 value)* · `7` FBA-essential single genes (`b0720`, `b1136`, `b1779`, `b2415`, `b2416`, `b2779`, `b2926`).

#### Empirical Finding A1 — Real-World `¬CAF` Bootstrap Barrier (`Phase A2` / `InvariantConstitution`)
In real *E. coli* core metabolism under standard aerobic glucose minimal medium:
- **Raw external food metabolites only (`CAF` test):** **`1 / 16`** biomass precursors reachable.
- **Food + intracellular cofactor pool (`ATP/ADP/AMP/NAD+/NADH/NADP+/NADPH/CoA/Pi/H₂O/H⁺`):** **`4 / 16`** biomass precursors reachable.
- **Food + cofactors + 1 trace derivative intermediate (`pep_c`, phosphoenolpyruvate):** **`16 / 16`** biomass precursors reachable!

Because glucose import (`GLCpts`) requires `pep_c` to produce `g6p_c` and `pyr_c`, real *E. coli* central metabolism exhibits the exact **derivative-intermediate bootstrap barrier** proved abstractly in Phase A2 (`110` in Hordijk–Steel–Dittrich Fig. 3) and `GRF.InvariantConstitution` (`bool_rpcs_bootstrap_barrier_iff`).

#### Empirical Finding A2 — Single-Gene Essentiality (`137` genes, `7` FBA-essential, base rate `5.11%`)
| Method | TP / FP / FN | Precision | Recall | F1 | Enrichment vs. Random |
| --- | :---: | :---: | :---: | :---: | :---: |
| **GRF bootstrapped qualitative reachability (`CE46`)** | `2 / 2 / 5` | **`0.5000`** | `0.2857` | **`0.3636`** | **`9.79×`** |
| Substance: max metabolite degree `@k=7` | `1 / 6 / 6` | `0.1429` | `0.1429` | `0.1429` | `2.80×` |
| Substance: gene reaction degree `@k=7` | `0 / 7 / 7` | `0.0000` | `0.0000` | `0.0000` | `0.00×` |
| GRF local sole-producer proxy (`CE47` local test) | `0 / 6 / 7` | `0.0000` | `0.0000` | `0.0000` | `0.00×` |

**Honest Negative / `CE15` & `CE47` Confirmation:** The exact `5` essential genes missed by qualitative reachability (`b1779` `gapA`, `b2415` `ptsH`, `b2416` `ptsI`, `b2779` `eno`, `b2926` `pgk`) are **quantitative steady-state stoichiometric mass-balance conservation bottlenecks**. Qualitative reachability predicts `9.79×` better than random (and beats both substance-degree baselines), yet **cannot replace quantitative conservation laws**—confirming `CE15` and `CE47` directly on real metabolism.

#### Empirical Finding A3 — Pairwise Synthetic Lethality (`8,385` non-essential gene pairs, `53` true SL pairs, base rate `0.632%`)
*Biological realization of collective viability from individually dispensable parts (`B2`/`C2`).*

| Method | TP / FP / FN | Precision | Recall | F1 | Enrichment vs. Random |
| --- | :---: | :---: | :---: | :---: | :---: |
| **GRF shared-reaction GPR 2-cut** | `9 / 20 / 44` | **`0.3103`** | `0.1698` | **`0.2195`** | **`49.10×`** |
| GRF union (`GPR ∪ sole-producer` 2-cut) | `10 / 79 / 43` | `0.1124` | `0.1887` | `0.1408` | `17.78×` |
| GRF bootstrapped qualitative reachability 2-cut | `13 / 248 / 40` | `0.0498` | **`0.2453`** | `0.0828` | `7.88×` |
| GRF sole-producer 2-cut | `2 / 61 / 51` | `0.0317` | `0.0377` | `0.0345` | `5.02×` |
| Substance: degree-sum / degree-product `@k=53` | `1 / 52 / 52` | `0.0189` | `0.0189` | `0.0189` | `2.99×` |
| Substance: degree-product `@k=89` | `1 / 88 / 52` | `0.0112` | `0.0189` | `0.0141` | `1.78×` |

**Honest Qualification:** **`43 / 53` (`81.1%`)** of true synthetic-lethal pairs are **not** captured by local 1-step GPR or sole-producer 2-cuts (e.g., TCA/anaplerosis `b0721–b0724 + b3956`, PPP/glycolysis `b0767 + b3919/b4025`). Local relational cuts deliver **huge precision enrichment (`17.8–49.1×`)**, while global flux-conservation coupling accounts for the majority of synthetic lethality—consistent with `UnifiedRelationalObstruction.possibilistic_section_exists_while_additive_conservation_fails`.

---

### Domain B — Empirical Plant-Pollinator Mutualistic Networks (Web of Life)
- **`M_PL_001`:** `84` plants · `101` pollinators · `361` weighted links · SHA-256 `93cd25de9a90065aaedeac4e0ce690f2d2cf6bf2fe9d0243d82b229ac724e0bf`
- **`M_PL_044`:** `110` plants · `609` pollinators · `1,125` weighted links · SHA-256 `836f6be2cde5d28bc5709132d1e5e0ce70295bd84b3766c2f2d9b50bb9728675`

| Network / Task | Truth Count (Pairs) | GRF Minimal Cut (`1-cut` / `2-cut`) | Substance Degree Baseline | Substance Weight Baseline |
| --- | :---: | :---: | :---: | :---: |
| `M_PL_001` single-keystone (`2A`) | `14 / 101` | **`F1 = 1.000`** (`7.21×`) | `F1 = 0.4286` (`3.09×`) | `F1 = 0.4286` (`3.09×`) |
| `M_PL_001` pairwise synthetic (`2B`) | `1 / 3,741` | **`F1 = 1.000`** (`3,741×`) | `F1 = 0.000` (`0×`) | `F1 = 0.000` (`0×`) |
| `M_PL_044` single-keystone (`2A`) | `23 / 609` | **`F1 = 1.000`** (`26.48×`) | `F1 = 0.3478` (`9.21×`) | `F1 = 0.1739` (`4.60×`) |
| `M_PL_044` pairwise synthetic (`2B`) | `3 / 171,405` | **`F1 = 1.000`** (`57,135×`) | `F1 = 0.000` (`0×`) | `F1 = 0.000` (`0×`) |

**Honest Interpretation:** On static bipartite secondary-extinction rules, the minimal enabling cut (`CE46`) equals the exact structural dependency rule, so `F1 = 1.000` is a **structural exactness sanity check** rather than a surprising statistical discovery—the meaningful scientific contrast is *against* intrinsic node-level substance properties (degree and interaction weight), which miss **100%** (`0/4`) of the synthetic-extinction pairs across both real ecological webs!

---

## 4. Updated Assessment of the Original GRF Thesis

| Original Thesis Objective | Status After This Pass |
| --- | --- |
| Distinguish information, intelligence, and wisdom | **Strongly established** (constructive Lean + arbitrary-carrier generalizations + Bayesian/MDL separation). |
| Explanatory priority under novel composition & intervention | **Substantially strengthened** (`ProcessFirstVsStrongestRivals.lean` breaks the closed-table tie against monotone substance aggregation, Pearl `do`-clamping, Montévil–Mossio closure, and Kolchinsky–Wolpert viability—while preserving `CE51` honestly). |
| Unifying local-to-global relational obstructions | **Structurally unified** (`LocalCoverSystem` captures `CE37`, `CE40`, `CE44`, and `CE46`, while preserving the exact `CE15` additive-vs-possibilistic boundary). |
| Complementary relation–process co-constitution & endogenous rewriting | **Established constructively** (including honest self-lock pathology and lossy coarse-graining deadlock masking). |
| Empirical grounding in independently established natural systems | **First real-data grounding achieved** (*E. coli* `pep_c` bootstrap barrier `1/16 → 4/16 → 16/16`, `49.1×` synthetic-lethality enrichment, `CE15`/`CE47` conservation boundary `81.1%`, and two real plant-pollinator webs). |
| **Still Honestly Open** | (1) `C2_NON_EXTENSIONAL_COMPOSITION` (purely extensional quotient obstruction proved; non-extensional foundation remains open); (2) non-monotone intrinsic combiners; (3) dynamic/weighted ecological cascades (beyond static bipartite extinction) and genome-scale metabolic models (`iML1515`); (4) `8` continuous Stage-2 Mathlib theorems & `3` legacy `Classical.choice` theorems. |

---

## 5. Foundational Ontological Investigation — Pre-`IsSIW_Strong` Complementarity, Compositional Novelty & Compositional Black-Box Rivals (`+10` Choice-Free Theorems; `111` Files Clean, `507` Audited Theorems)

Per Joseph's and ChatGPT's foundational priority decision, further applied wet-lab bioinformatics benchmarking (e.g., Keio Collection *in vivo* survival) is **intentionally deferred** in favor of directly advancing the core ontological thesis. [`lean/GRF/FoundationalOntologicalInvariants.lean`](../lean/GRF/FoundationalOntologicalInvariants.lean) (`10` theorems: **`5`** pure `[]`, **`3`** `[propext]`, **`2`** `[propext, Quot.sound]`, **`0`** `Classical.choice`; secular scan `0` hits) establishes:

- **Part A — Relation–Process Complementarity Without Presupposing `IsSIW_Strong` (Theorems 1–3, all `[]`):**
  - `pure_unconstrained_process_erases_consequential_distinction`: Universal `{S O : Type}` proof that unconstrained process (`∀ x y, R x y`) erases all reachable observational distinction—zero `IsSIW_Strong` assumed.
  - `pure_static_relation_without_actualizing_transition_is_operationally_inert`: Universal `{S : Type}` proof that any two static relations generate identical (empty) state changes under an inert identity process.
  - `metaphysical_fork_static_platonism_not_refuted_by_logic_alone`: **Honest boundary**—static relations remain mathematically distinct even under an inert process, so logic alone refutes static Platonism only given the ontological premise of actualized consequential differentiation.
- **Part B — Ontological Novelty Through Composition (Theorems 4–6):**
  - `compositional_superadditive_affordance_emergence`: Neither part admits `()` alone, yet `compose a b` admits `()`.
  - `compositional_subadditive_constraint_emergence`: Both parts admit `()` alone, yet `compose a b` forbids `()` (new operative constraints emerge alongside new enabling capacities).
  - `unbounded_compositional_novelty_escapes_every_finite_catalog`: Universal proof that unboundedly generated affordance levels escape every finite static `Fin K` catalog.
- **Part C — Invariant Ontology vs. Newman Vacuity & Compositional Black-Box Rivals (Theorems 7–10):**
  - `shallow_redescription_vacuity_newman_bound` (Newman 1928): Transport along any bijection reproduces relational structure trivially—shared notation across equinumerous domains proves nothing ontologically without independent constraints.
  - `non_isomorphic_substrate_invariant_forcing`: Constructive `Fin 4 ↛ Fin 3` proof paired with identical minimal enabling-cut collapse across non-isomorphic substrates.
  - `smc_blackbox_equivalence_hides_interior_participatory_vulnerability` (**head-to-head vs. Baez & Pollard 2017 open-network black-boxing**): Two open networks (`netFragile`, `netRedundant`) with **identical** external input-to-output black-box relations behave **oppositely** when interior node `1` is surgically removed (`netRedundant` survives, `netFragile` collapses).
  - `co_constitutive_triad_irreducibility_without_circularity`: Separates ordering without fitting (`orderedDeadEnd`), compatibility without differentiation (`totalCompat`), and joint selective participation (`selectiveToggle`).

**Updated Repository Verification (`python3 lean/scripts/audit_lean.py`):** **PASSED** — **`111`** Lean files clean (`0` `sorry`/`admit`/`axiom`/`opaque`/`constant`), **`507`** audited theorems (`265` `[]`, `239` intuitionistic-no-choice, `3` legacy `Classical.choice`), **`2,997`** declarations (**`953`** theorems), `127` formal refutations (`CE1–CE127`), `13` non-kernel pending/open items isolated.
