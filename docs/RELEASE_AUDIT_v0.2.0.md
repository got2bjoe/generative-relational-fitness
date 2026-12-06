# Release Audit for `v0.2.0-workbench`

**Date:** 2026-12-06  
**Repository:** `https://github.com/got2bjoe/generative-relational-fitness`  
**Zenodo Concept DOI (All Versions):** [`10.5281/zenodo.24891864`](https://doi.org/10.5281/zenodo.24891864)  
**Previous Version DOI (`v0.1.1-audited`):** [`10.5281/zenodo.24891865`](https://doi.org/10.5281/zenodo.24891865)  
**Target Release Tag:** `v0.2.0-workbench` (pending CI verification on release commit & Zenodo webhook indexing)  
**Author & Steward:** Joseph Michael Garrity (ORCID [`0009-0001-7569-1964`](https://orcid.org/0009-0001-7569-1964))

---

## 1. Approved Dual-Scope Licensing (Option A) & Third-Party Audit

Under explicit author approval (Option A), this repository separates code licensing from scholarly manuscript protection (**the repository as a whole is NOT MIT-licensed**):
1. **Original Verification Source Code (`experiments/*.py`):** Licensed under the **MIT License**, `Copyright (c) 2026 Joseph Michael Garrity`, in [`experiments/LICENSE`](../experiments/LICENSE) with explicit scope notice restricting it strictly to code in `experiments/`.
2. **Scholarly Manuscripts, Proofs, Reports, Submission Packages & Prose:** All files under `papers/`, `submissions/`, `docs/`, `proofs/`, `axioms/`, `counterexamples/`, `literature/`, `research-log/`, and root prose remain **All Rights Reserved** ([`LICENSE_PENDING.md`](../LICENSE_PENDING.md)).
3. **`CITATION.cff` Compliance:** [`CITATION.cff`](../CITATION.cff) preserves Concept vs. Version DOI metadata (`10.5281/zenodo.24891864` / `10.5281/zenodo.24891865`) and deliberately omits an unqualified `license: MIT` (or `NOASSERTION`) key so neither CFF metadata nor Zenodo validation mislabels prose as MIT-licensed.  
   - *Zenodo UI note:* On `v0.1.1-audited`, Zenodo's automated GitHub webhook defaulted the Zenodo API `metadata.license` field to `cc-by-4.0` because no root SPDX license was supplied; check/adjust the Zenodo record's Rights notice in the Zenodo web UI after `v0.2.0-workbench` mints if All Rights Reserved display for texts is preferred.
4. **Third-Party Code & Dependency Compatibility Check:** All 10 Python scripts in `experiments/` were audited and contain zero vendored third-party code. All external runtime dependencies are MIT-compatible:
   - `numpy` (`>=1.24`, tested `2.4.6`) — BSD-3-Clause
   - `scipy` (`>=1.10`, tested `1.17.1`) — BSD-3-Clause
   - `sympy` (`>=1.12`, tested `1.14.0`) — BSD-3-Clause
   - `mpmath` (`>=1.3`, tested `1.3.0`) — BSD-3-Clause
   - `cvxpy` (`>=1.5`, tested `1.9.4`) — Apache-2.0
   - `clarabel` (tested `0.11.1`) — Apache-2.0
   - `scs` (tested `3.3.2`) — MIT
   - `highspy` (tested `1.16.1`) — MIT

---

## 2. Milestone Integrity, Preservation & Novelty Audit

- **Preserved Phase A/B Artifacts:** Zero changes to `experiments/grf_workbench.py`, `experiments/grf_workbench_results.json`, `experiments/aq_exact_certificate.json`, `experiments/verify_aq_certificate.py`, `experiments/phase_b_composition.py`, `experiments/phase_b_results.json`, or `docs/PHASE_B_REPORT.md`.
- **Preserved Manuscripts & Submissions:** Zero changes to `papers/` or `submissions/` (*Wisdom as Relational Fitness* submitted package untouched; *The Divine as Primordial Wisdom* untouched pending separate *Zygon* review; no confidential correspondence exposed).
- **Phase C Directional Scope & Novelty Gate:** See [`docs/NOVELTY_AUDIT_IC_2026.md`](NOVELTY_AUDIT_IC_2026.md). $P_{\text{AQ-IC}}$ is strictly certified in $\tilde{\mathcal{Q}}^{(2,2,2,2)} \setminus \mathcal{Q}_2^{(2,2,2,2)}$ and in **one-way Alice $\to$ Bob** $\mathrm{IC}_\infty$ (`row0 <= 0.999596 < 1`, `row1 <= 0.906685 < 1`); reverse Bob $\to$ Alice contraction is `1.016622 > 1` (no bidirectional or universal IC compliance claimed).

---

## 3. Independent Clean-Environment & GitHub Actions Verification

- **Clean Local Reproduction (`repro_venv_v020`, Python 3.11.15, installing strictly from `experiments/requirements.txt`):** All **10/10** scripts executed sequentially and exited `0` (exact versions pinned in [`experiments/requirements-lock.txt`](../experiments/requirements-lock.txt)).
- **GitHub Actions CI (`Verify Numerical Experiments`):** Passed cleanly on Phase C commit [`a08b78a`](https://github.com/got2bjoe/generative-relational-fitness/commit/a08b78a) ([run `47666240489`](https://github.com/got2bjoe/generative-relational-fitness/actions/runs/47666240489), `completed / success`), and re-verified on the final licensing/release commit prior to tagging `v0.2.0-workbench`.

---

## 4. SHA-256 Certificate Checksums

| File | SHA-256 | Role |
|---|---|---|
| `experiments/aq_exact_certificate.json` | `d13ad8dc39e5335ae93a621b1f5e32052a0c9cc841b78d2d407e88d6cbc19252` | Phase A exact $\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$ rational certificate (preserved untouched) |
| `experiments/verify_aq_certificate.py` | `7e9d74c16b395cdb77c90ddfc8bdc4547ab9f96d0c1e8b289740961d4af2aacc` | Solver-free exact verifier for Phase A (preserved untouched) |
| `experiments/aq_ic_certificate.json` | `c5042b397e00999d9eef4001274a271e0033c9534b1a62cedf0ae29868e59861` | Phase C exact $(\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2) \cap \mathrm{IC}_\infty^{A \to B}$ certificate |
| `experiments/verify_aq_ic_certificate.py` | `0294784f403b8014813f4862fb6f94a505f03165c32e8f12b087812cc3c95aa8` | Solver-free SymPy + 30-digit `mpmath.iv` verifier for Phase C |
