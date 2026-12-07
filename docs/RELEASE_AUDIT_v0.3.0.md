# Release Audit for `v0.3.0-foundation`

**Date:** 2026-12-07  
**Repository:** `https://github.com/got2bjoe/generative-relational-fitness`  
**Zenodo Concept DOI (All Versions):** [`10.5281/zenodo.24891864`](https://doi.org/10.5281/zenodo.24891864)  
**Previous Version DOIs:** [`v0.1.1-audited`](https://doi.org/10.5281/zenodo.24891865) (`10.5281/zenodo.24891865`), [`v0.2.0-workbench`](https://doi.org/10.5281/zenodo.24894955) (`10.5281/zenodo.24894955`)  
**Release Tag:** `v0.3.0-foundation` *(author-approved after separating the 8 out-of-scope spiritual/theological-linguistic drafts from the public tree; release published on GitHub for Zenodo archival)*  
**Author & Steward:** Joseph Michael Garrity (ORCID [`0009-0001-7569-1964`](https://orcid.org/0009-0001-7569-1964))

---

## 1. Dual-Scope Licensing & Metadata Alignment

Under explicit author policy (`LICENSE_PENDING.md`), software verification code and scholarly prose remain strictly separated (**the repository as a whole is NOT MIT-licensed**):

1. **Verification Code (`experiments/` and `lean/`):** Licensed under the **MIT License** (`Copyright (c) 2026 Joseph Michael Garrity`), governed by [`experiments/LICENSE`](../experiments/LICENSE) and [`lean/LICENSE`](../lean/LICENSE). External Python runtime dependencies remain MIT-compatible (BSD-3-Clause, Apache-2.0, MIT) with zero vendored code.
2. **Scholarly Manuscripts, Proofs, Reports, Submission Packages & Prose:** All texts under `papers/`, `submissions/`, `docs/`, `proofs/`, `axioms/`, `counterexamples/`, `literature/`, `research-log/`, and root prose remain **All Rights Reserved** ([`LICENSE_PENDING.md`](../LICENSE_PENDING.md)).
3. **`CITATION.cff` Compliance:** [`CITATION.cff`](../CITATION.cff) carries `version: v0.3.0-foundation` (`date-released: 2026-12-07`), lists the Zenodo Concept DOI (`10.5281/zenodo.24891864`) plus `v0.1.1-audited` and `v0.2.0-workbench` version DOIs, and deliberately omits an unqualified root `license:` key so neither CFF metadata nor Zenodo validation mislabels manuscripts as MIT-licensed.

---

## 2. Corpus Integrity, Preservation & Boundaries

- **Preserved Earlier Manuscripts & Submissions:** Zero edits to `papers/philosophy/primal-metaphysics.*`, `wisdom-as-relational-fitness.*`, `before-information-*`, `primacy-without-separation-*`, `intelligence-invariant-ontology-*`, `papers/systems/`, `papers/quantum/`, or `submissions/process-studies/`.
- **Strict Public/Private Boundary (Separated Without History Rewrite):** All eight earlier spiritual and theological-linguistic files (`papers/spirituality/divine-as-primordial-wisdom.{md,docx,pdf}`, `papers/spirituality/spirit-is-not-a-thing.{md,docx}`, and `papers/philosophy/wisdom-and-logos-unity-of-generative-differentiation.{md,docx,pdf}`) were copied to a private local archive (`/Users/joseph/antigravity/grf-private-spiritual-archive/`), verified `8/8` for exact SHA-256 parity against commit `7344358`, and removed cleanly from the active `main` tree prior to tagging `v0.3.0-foundation`. No git history was rewritten; earlier snapshots (`v0.1.1-audited`, `v0.2.0-workbench`) remain in historical records while `v0.3.0-foundation` and subsequent releases contain strictly the secular mathematical, scientific, and philosophical GRF corpus (`docs/FOUNDATIONAL_RESEARCH_CHARTER.md` §2.4).
- **Verified Formal Corpus Baseline (`Phases A–W+`, Commit [`a946efb`](https://github.com/got2bjoe/generative-relational-fitness/tree/a946efb)):**
  - **Core Lean 4 (`v4.36.0`, `-DwarningAsError=true`):** `52` clean `.lean` files (`0` `sorry`/`admit`/`axiom`/`opaque`/`constant`), `886` kernel declarations (`331` theorems), `202` `#print axioms`-audited theorems (`137` at `0` additional axioms `[]`, `62` intuitionistic choice-free, `3` legacy `Classical.choice` with `0` across Phases L–W+), `56` formal counterexample refutations (`CE1–CE56`), and `3` cleanly isolated non-kernel Stage-2 / open conjectures (`E2.1–E2.2`, `C1`, `H3_open`).
  - **GitHub Actions CI ([Run `47763715388`](https://github.com/got2bjoe/generative-relational-fitness/actions/runs/47763715388)):** `4/4` jobs `completed | success` (`verify-lean4-proofs`, `verify-pure-stdlib-certificates`, `verify-phases-e-to-h`, `verify-legacy-phases-a-to-d`).

---

## 3. Staged Publication Assets (`Track B`)

1. **Canonical Foundational Synthesis & Open Agenda:** [`papers/philosophy/wisdom-beyond-substrate.md`](../papers/philosophy/wisdom-beyond-substrate.md) (~5,110 words) and [`docs/GRF_OPEN_PROBLEMS_AND_FUTURE_RESEARCH.md`](GRF_OPEN_PROBLEMS_AND_FUTURE_RESEARCH.md) (~2,730 words), with separated formal evidence ledgers vs. scholarly bibliographies and verified zero-404 cross-reference links.
2. **Modular Three-Track Publication Roadmap:** Documented in [`docs/PUBLICATION_PLAN.md`](PUBLICATION_PLAN.md) (Track 1: flagship philosophy synthesis *Wisdom Beyond Substrate*; Track 2: Lean 4 formal-methods artifact paper; Track 3: specialist quantum-foundations working notes held pending independent mathematical review).
3. **Staged Submission Package ([`submissions/wisdom-beyond-substrate/`](../submissions/wisdom-beyond-substrate/)):**
   - Preprint PDF & DOCX (`wisdom-beyond-substrate-preprint.pdf`, `.docx`)
   - Double-blind anonymized MD, PDF & DOCX (`wisdom-beyond-substrate-blind.md`, `.pdf`, `.docx` — verified zero author/GitHub/ORCID leaks)
   - Separate Title Page & Multi-Agent AI / Lean 4 Disclosure (`title-page-and-disclosure.md`, `.pdf`, `.docx`)
   - Journal / PhilArchive cover-letter template (`cover-letter-template.md`)

---

## 4. SHA-256 Certificate & Audit Checksums

| File | SHA-256 | Role |
|---|---|---|
| `experiments/aq_exact_certificate.json` | `d13ad8dc39e5335ae93a621b1f5e32052a0c9cc841b78d2d407e88d6cbc19252` | Preserved Phase A exact certificate (unchanged vs. `v0.2.0`) |
| `experiments/verify_aq_certificate.py` | `7e9d74c16b395cdb77c90ddfc8bdc4547ab9f96d0c1e8b289740961d4af2aacc` | Preserved Phase A exact verifier (unchanged vs. `v0.2.0`) |
| `experiments/aq_ic_certificate.json` | `c5042b397e00999d9eef4001274a271e0033c9534b1a62cedf0ae29868e59861` | Preserved Phase C exact certificate (unchanged vs. `v0.2.0`) |
| `experiments/verify_aq_ic_certificate.py` | `0294784f403b8014813f4862fb6f94a505f03165c32e8f12b087812cc3c95aa8` | Preserved Phase C exact verifier (unchanged vs. `v0.2.0`) |
| `experiments/phase_w_plus_hardening.py` | `d1b3c1aa38716a227a9a080dadcc134c7ed5feb7fd6ac173df2fae820e004d61` | Phase W+ pure-stdlib hardening verifier |
| `experiments/phase_w_plus_results.json` | `f611733f115f85e2da8046f3e384e65bc9b380f8f7ecc0b7809afa19d04d5f6f` | Phase W+ verified JSON output (`CE53–CE56`) |
| `lean/GRF/FormalHardening.lean` | `b58c730b869d395983d272cb391bf6f79dc3c05e7de26f5637f71c8d5c4ba59c` | Phase W+ Core Lean 4 module (`5` theorems, `0` axioms `[]`) |
| `lean/axiom_audit.json` | `518a771f6b8fb8f1e14c2c59d5125d695f5c7c5c9769c16f9f84de0959b46e98` | Exhaustive `202`-theorem `#print axioms` audit output |
| `lean/dependency_registry.json` | `9d1a7276b713386b88e6b394e5a0510866cb6dc37158df6dca2e67f2c539dedb` | Kernel dependency graph (`886` declarations, `331` theorems, `CE1–CE56`) |
| `papers/philosophy/wisdom-beyond-substrate.md` | `e7232aaef710795773fda53fa77154d4b6a4568e15c9e40b6b285a314f1333b4` | Canonical *Wisdom Beyond Substrate* manuscript |
| `docs/GRF_OPEN_PROBLEMS_AND_FUTURE_RESEARCH.md` | `fa4cb5574077489985439dc6dd40910ff7601a9476c1ebbb40f1a97e45a20037` | Canonical *Open Problems & Future Research Directions* agenda |

---

## 5. Author Approval & Release Tagging Record

Per [`docs/REVIEW_CHECKLIST.md`](REVIEW_CHECKLIST.md), the author approved Option 2 separation followed by tagging **`v0.3.0-foundation`** on `2026-12-07`:

```bash
git tag -a v0.3.0-foundation -m "Release v0.3.0-foundation: Phases A-W+ verified corpus, Wisdom Beyond Substrate & Open Problems"
git push origin v0.3.0-foundation
```

---

## 6. Post-Release Archival & Companion Repository Record

*(Recorded on `main` after `v0.3.0-foundation` published; the `v0.3.0-foundation` release tag and Zenodo record remain preserved unmodified as released.)*

- **Published GitHub Release:** [`v0.3.0-foundation`](https://github.com/got2bjoe/generative-relational-fitness/releases/tag/v0.3.0-foundation) (tagged at commit `fafc704`, HTTP `201`)
- **Confirmed Zenodo Permanent DOI (`v0.3.0-foundation`):** [`10.5281/zenodo.24918564`](https://doi.org/10.5281/zenodo.24918564) (indexed `2026-12-07T06:58:27Z`; Concept DOI [`10.5281/zenodo.24891864`](https://doi.org/10.5281/zenodo.24891864))
- **Public Companion Repository Created:** [`got2bjoe/spirituality-and-process-ontology`](https://github.com/got2bjoe/spirituality-and-process-ontology) (initial commit `23511d0`), preserving all eight process-spiritual manuscripts (`8/8` verified SHA-256 parity) on their own epistemological and ontological terms alongside `generative-relational-fitness` as complementary, equally legitimate public research programs.
