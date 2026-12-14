# Generative Relational Fitness (GRF)

[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24891864.svg)](https://doi.org/10.5281/zenodo.24891864)

**An open, developing research program in relational ontology, systems theory, and quantum foundations.**

**Research direction and human author:** Joseph Michael Garrity (Independent Scholar, [ORCID: 0009-0001-7569-1964](https://orcid.org/0009-0001-7569-1964))  
**Status:** Working manuscripts / preprints; **not peer reviewed**.  
**Assistance:** Substantial literature research, mathematical exploration, adversarial counterexample critique, Core Lean 4 / Python coding, and manuscript drafting have been assisted by OpenAI ChatGPT and Google Antigravity (Gemini) under the author's direction. Deductive proofs under [`lean/`](lean/) are checked by the Core Lean 4 (`v4.36.0`) kernel, which is still **not peer review**; human verification and external scholarly review remain required prior to formal publication. See [`docs/AI_DISCLOSURE.md`](docs/AI_DISCLOSURE.md).

> **Wisdom is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.**

The central **philosophical and formal research program** investigates three distinct secular definitions without chronological or substance dualism: **information** (consequential differentiation), **intelligence** (the organization of information, without adaptive-regulation or consciousness prerequisites), and **wisdom** (the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming). The systems and quantum papers explore whether a narrower technical framework called **generative relational fitness (GRF)** can formalize parts of this proposal.

**We do not claim to have derived quantum mechanics, discovered new quantum laws, or proved that wisdom is a measurable physical quantity.** The currently supplied quantum calculations reproduce established Bell/CHSH results and articulate research limits and counterexamples. A new physical theory would require independently justified axioms plus new mathematical results and/or distinct, confirmed predictions.

## Active Public Scientific & Philosophical Collection

| Sequence | Study | Status | Files |
|---|---|---|---|
| 1 | Primal Metaphysics | Philosophical foundation; working treatise *(pending v2 secular/terminology revision — see audit)* | [`papers/philosophy/`](papers/philosophy/) |
| 2 | Wisdom as Relational Fitness | Core philosophical definition; working paper *(pending v2 revision; submitted v1 frozen)* | [`papers/philosophy/`](papers/philosophy/) |
| 2c | Before Information: Wisdom, GRF, and the Limits of Mathematical Representation | Foundational reorientation; working philosophical document (not for submission) | [`papers/philosophy/before-information-wisdom-grf-and-limits-of-math.md`](papers/philosophy/before-information-wisdom-grf-and-limits-of-math.md) |
| 2d | Primacy Without Separation: Wisdom, Information, and Invariant Ontology | Foundational priority-without-division thesis; working manuscript (not for submission) | [`papers/philosophy/primacy-without-separation-wisdom-information-invariant-ontology.md`](papers/philosophy/primacy-without-separation-wisdom-information-invariant-ontology.md) |
| 2e | Intelligence: An Invariant Ontology of Informational Organization | Revised public working manuscript (canonical Markdown; substrate-independent organization of information) | [`papers/philosophy/intelligence-invariant-ontology-informational-organization.md`](papers/philosophy/intelligence-invariant-ontology-informational-organization.md) |
| 2f | Wisdom Beyond Substrate | Post-Phase W foundational synthesis (*working manuscript; not peer reviewed*) | [`papers/philosophy/wisdom-beyond-substrate.md`](papers/philosophy/wisdom-beyond-substrate.md) |
| 5 | Wisdom as Generative Relational Fitness | Systems-theory formulation; working paper | [`papers/systems/`](papers/systems/) |
| 6 | Generative Relational Fitness Before Information | Contextuality and pregeometry; working paper *(pending v2 alignment)* | [`papers/quantum/`](papers/quantum/) |
| 7 | Can GRF Ground Quantum Correlations? | Candidate framework; working paper *(pending v2 alignment)* | [`papers/quantum/`](papers/quantum/) |
| 8 | Relational Admissibility and the Quantum Middle | Boundary tests and counterexamples; working paper | [`papers/quantum/`](papers/quantum/) |

**Companion Public Research Program (Methodological Separation):** **Generative Relational Fitness** (`generative-relational-fitness`) develops formal mathematics, scientific investigations, and foundational philosophy, while the complementary public repository **[Spirituality and Process Ontology](https://github.com/got2bjoe/spirituality-and-process-ontology)** investigates relational reality, becoming, and spirituality on its own epistemological and ontological terms outside the assumptions of substance ontology—rather than as a derivative of Western theology, psychology, or supernatural belief. Both programs are intellectually complementary, equally legitimate, and publicly accessible; prior to `v0.3.0-foundation`, the eight companion manuscripts (`divine-as-primordial-wisdom.*`, `spirit-is-not-a-thing.*`, `wisdom-and-logos-unity-of-generative-differentiation.*`) were moved there cleanly without rewriting research history (retained in pre-`v0.3.0` git history and `v0.1.1-audited` / `v0.2.0-workbench` Zenodo archives; see [`docs/CORRECTIVE_AUDIT_AND_BOUNDARY_REVIEW.md`](docs/CORRECTIVE_AUDIT_AND_BOUNDARY_REVIEW.md)).

For a guided reading map, standing charter, open research agenda, and Lean 4 machine-checked proofs (`lean/`), see [`docs/RESEARCH_MAP.md`](docs/RESEARCH_MAP.md), [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](docs/FOUNDATIONAL_RESEARCH_CHARTER.md), [`docs/GRF_OPEN_PROBLEMS_AND_FUTURE_RESEARCH.md`](docs/GRF_OPEN_PROBLEMS_AND_FUTURE_RESEARCH.md), [`docs/LEAN4_FORMALIZATION_REPORT.md`](docs/LEAN4_FORMALIZATION_REPORT.md), and [`docs/CORRECTIVE_AUDIT_AND_BOUNDARY_REVIEW.md`](docs/CORRECTIVE_AUDIT_AND_BOUNDARY_REVIEW.md).

## Verified Formal Corpus Snapshot (`Phases A–Z, A2, B2, AA`)

- **Core Lean 4 Kernel Audit (`audit_lean.py`, `-DwarningAsError=true`):** **`93`** clean `.lean` files (`0` `sorry`/`admit`/`axiom`/`opaque`/`constant`), **`2,108`** exported kernel declarations (**`616`** kernel theorems), **`342`** `#print axioms`-audited theorems (**`183`** at `0` additional axioms `[]`, **`156`** intuitionistic choice-free, **`3`** legacy `Classical.choice` with **`0` across Phases L–Z, A2, B2, and AA**), **`128`** formal counterexample entries (**`CE1–CE128`**, distinguishing illustrative constructions from substantive refutations), and **`12`** cleanly isolated Stage-2 / open entries (`lean/dependency_registry.json`).
- **Latest Working Research Checkpoint (Pending Independent Review):** **Phase AA — Foundational Feasibility of Artificial Wisdom** ([`docs/PHASE_AA_REPORT.md`](docs/PHASE_AA_REPORT.md), [`proofs/phase_aa_artificial_wisdom.md`](proofs/phase_aa_artificial_wisdom.md), [`experiments/phase_aa_artificial_wisdom.py`](experiments/phase_aa_artificial_wisdom.py), `CE121–CE128`). Feasibility investigation only; prototype construction, Living Calculus integration, and human-participant trials remain deferred.
- **Frozen Publication Snapshot (`v0.3.0-foundation`, [`a946efb`](https://github.com/got2bjoe/generative-relational-fitness/tree/a946efb), [CI run `47763715388`](https://github.com/got2bjoe/generative-relational-fitness/actions/runs/47763715388) `4/4` green):** `52` files, `886` declarations (`331` theorems), `202` audited theorems (`137` `0`-axiom, `62` choice-free, `3` `Classical.choice`), `CE1–CE56`, archived permanently at [Zenodo `10.5281/zenodo.24918564`](https://doi.org/10.5281/zenodo.24918564).
- **Specialist Mathematical Notes (`papers/math/`):** Four technical working notes document Phase G/H results (`four-setting-nonlocality-and-observational-blindness.md`, `recursive-compositional-obstructions-in-ghostworld.md`, `dynamical-symmetry-and-limits-of-strong-self-duality.md`, `generative-unity-operational-quotients-and-compositional-identity.md`), held explicitly distinct from empirical physics claims until independent mathematical review.

## Independent checking is central

- **Established:** Bell–CHSH classical / quantum / nonsignalling bounds, standard vector/Gram bounds, and previously published contextuality mathematics.
- **Proposed:** the GRF interpretation, primordial wisdom ontology and a hoped-for independent compositional admissibility principle.
- **Open:** a theorem deriving quantum restrictions from distinct GRF axioms; full quantum reconstruction; emergent spacetime; physical predictions.

Please open an issue with a specific proof error, counterexample, missing prior-art reference, or constructive mathematical extension. Failed approaches and corrections are research outputs, not defects to conceal.

## Reproducing the computations

The Python scripts are in [`experiments/`](experiments/), with corresponding output snapshots. Dependencies vary by script; the simple CHSH scripts use ordinary Python and/or NumPy. Inspect individual files before running them. Re-running a previously known numerical example **does not** establish a new theory.

## Publication and citation

This GitHub repository is an active working archive, **not a journal and not peer-reviewed**.
- **Zenodo Concept DOI (resolves to the latest release across all versions):** [10.5281/zenodo.24891864](https://doi.org/10.5281/zenodo.24891864)
- **`v0.1.1-audited` Version DOI:** [10.5281/zenodo.24891865](https://doi.org/10.5281/zenodo.24891865)
- **`v0.2.0-workbench` Version DOI:** [10.5281/zenodo.24894955](https://doi.org/10.5281/zenodo.24894955) (Certified Phase A/B/C mathematical verification workbench)
- **`v0.3.0-foundation` Version DOI:** [10.5281/zenodo.24918564](https://doi.org/10.5281/zenodo.24918564) (Phases A–W+ verified corpus, *Wisdom Beyond Substrate* & Open Problems).

Individual papers should be reviewed separately; approved versions can be deposited in Zenodo or a subject repository, and submitted to suitable journals in compliance with their preprint policies. See [docs/PUBLICATION_PLAN.md](docs/PUBLICATION_PLAN.md).

## Reuse and contribution policy

This repository uses a **dual-scope licensing model** (not a repo-wide MIT license):
- **Original verification code in [`experiments/`](experiments/) and [`lean/`](lean/):** Licensed under the **MIT License** (`Copyright (c) 2026 Joseph Michael Garrity`; see [experiments/LICENSE](experiments/LICENSE) and [lean/LICENSE](lean/LICENSE)).
- **Scholarly manuscripts, proofs, reports, submission packages, and prose (`papers/`, `submissions/`, `docs/`, `proofs/`, `axioms/`, `counterexamples/`, `literature/`, `research-log/`, and root prose):** **All Rights Reserved**; see [LICENSE_PENDING.md](LICENSE_PENDING.md). Public visibility does not grant permission to reuse or redistribute manuscripts or prose without the author's permission.
