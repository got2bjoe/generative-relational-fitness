# Release Audit for `v0.2.0-workbench`

**Date:** 2026-12-06  
**Repository:** `https://github.com/got2bjoe/generative-relational-fitness`  
**Previous Zenodo Release:** `v0.1.1-audited` (`https://doi.org/10.5281/zenodo.24891865`)  
**Target Next Tag (Pending User Approval):** `v0.2.0-workbench`  
**Author & Steward:** Joseph Michael Garrity (ORCID [`0009-0001-7569-1964`](https://orcid.org/0009-0001-7569-1964))

---

## 1. Milestone Integrity & Preservation Check

All completed Phase A/B computational artifacts and all manuscripts in `papers/` and `submissions/` are verified **unmodified** (`git diff --stat` empty on these paths):
- **Preserved Phase A/B artifacts:**
  - `experiments/grf_workbench.py`
  - `experiments/grf_workbench_results.json`
  - `experiments/aq_exact_certificate.json`
  - `experiments/verify_aq_certificate.py`
  - `experiments/phase_b_composition.py`
  - `experiments/phase_b_results.json`
  - `docs/PHASE_B_REPORT.md`
- **Preserved Philosophical Track:** `papers/` and `submissions/` (including *Wisdom as Relational Fitness* submitted to *Process Studies*, and *The Divine as Primordial Wisdom* held as an independent *Zygon* candidate without unsolicited revisions).

---

## 2. Independent Clean-Environment Reproduction

Tested from scratch in an isolated clean Python 3.11.15 virtual environment (`repro_venv_v020`) outside the repository, installing strictly from `experiments/requirements.txt` (`numpy>=1.24`, `scipy>=1.10`, `sympy>=1.12`, `mpmath>=1.3`, `cvxpy>=1.5`) and executing all 10 verification scripts sequentially:

1. `experiments/chsh_reproduction.py` — **PASS** (11.23 s incl. cold import)
2. `experiments/contextual_fraction.py` — **PASS** (0.31 s)
3. `experiments/quantum_candidate.py` — **PASS** (0.05 s)
4. `experiments/quantum_middle_verify.py` — **PASS** (0.05 s)
5. `experiments/grf_workbench.py` — **PASS** (exact rational & MILP + cross-solver NPA check)
6. `experiments/verify_aq_certificate.py` — **PASS** (solver-free SymPy exact $LDL^\top$)
7. `experiments/phase_b_composition.py` — **PASS** (sequential updates E4d-1/E4d-2, 128-symmetry IC, dual probe)
8. `experiments/phase_c_ic_2026.py` — **PASS** (reproduces `arXiv:2610.41444` & `arXiv:2610.06604`, builds $P_{\text{AQ-IC}}$)
9. `experiments/verify_aq_ic_certificate.py` — **PASS** (solver-free SymPy $LDL^\top$ + 30-digit `mpmath.iv` interval check)
10. `experiments/phase_c_nrh_tripartite.py` — **PASS** (cross-solver tripartite NRH obstruction + strict PSD witness)

GitHub Actions workflow [`.github/workflows/verify-experiments.yml`](../.github/workflows/verify-experiments.yml) is updated to run all 10 scripts on every push/PR to `main`.

---

## 3. SHA-256 Certificate Checksums

| File | SHA-256 | Role |
|---|---|---|
| `experiments/aq_exact_certificate.json` | `d13ad8dc39e5335ae93a621b1f5e32052a0c9cc841b78d2d407e88d6cbc19252` | Phase A exact $\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$ rational certificate (preserved untouched) |
| `experiments/verify_aq_certificate.py` | `7e9d74c16b395cdb77c90ddfc8bdc4547ab9f96d0c1e8b289740961d4af2aacc` | Solver-free exact verifier for Phase A (preserved untouched) |
| `experiments/aq_ic_certificate.json` | `c5042b397e00999d9eef4001274a271e0033c9534b1a62cedf0ae29868e59861` | Phase C exact $(\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2) \cap \mathrm{IC}_\infty^{A \to B}$ certificate |
| `experiments/verify_aq_ic_certificate.py` | `0294784f403b8014813f4862fb6f94a505f03165c32e8f12b087812cc3c95aa8` | Solver-free SymPy + 30-digit `mpmath.iv` verifier for Phase C |

---

## 4. Dependency Pinning

- **CI / Compatible Floor ([`experiments/requirements.txt`](../experiments/requirements.txt)):**
  - `numpy>=1.24`, `scipy>=1.10`, `sympy>=1.12`, `mpmath>=1.3`, `cvxpy>=1.5`
- **Exact Tested Versions ([`experiments/requirements-lock.txt`](../experiments/requirements-lock.txt)):**
  - `numpy==2.4.6`, `scipy==1.17.1`, `sympy==1.14.0`, `mpmath==1.3.0`, `cvxpy==1.9.4`, `clarabel==0.11.1`, `scs==3.3.2`, `highspy==1.16.1`

---

## 5. License Selection Options (Action Required Before Tagging)

Current repository file [`LICENSE_PENDING.md`](../LICENSE_PENDING.md) states **All rights reserved unless otherwise stated**, and `CITATION.cff` deliberately omits a `license:` field (recall `license: NOASSERTION` caused Zenodo `v0.1.0` metadata validation failure).

Before creating GitHub release `v0.2.0-workbench`, choose one option:
- **Option A (Recommended — Dual License):** Apply an OSI-approved license (e.g., **MIT** or **Apache-2.0**) specifically to code under `experiments/` (creating `experiments/LICENSE`), while keeping `papers/`, `docs/`, `submissions/`, and prose texts under **All Rights Reserved** (or CC BY 4.0 once published/accepted). Note: to preserve Zenodo CFF compatibility without invalid strings, either keep `license` omitted from `CITATION.cff` or set `license: MIT` only if repo-wide / matching Zenodo's expectations.
- **Option B (Status Quo):** Retain `LICENSE_PENDING.md` (**All Rights Reserved** repo-wide) with no `license:` key in `CITATION.cff`. Zenodo accepts releases without a `license:` key in `CITATION.cff` (proven in `v0.1.1-audited`) and assigns Zenodo's default archive display metadata per GitHub release settings.

---

## 6. Zenodo & `CITATION.cff` Metadata Audit

Current [`CITATION.cff`](../CITATION.cff):
- `cff-version: 1.2.0` (valid)
- `authors[0]`: Joseph Michael Garrity, `orcid: "https://orcid.org/0009-0001-7569-1964"` (valid)
- `repository-code`: `"https://github.com/got2bjoe/generative-relational-fitness"` (valid)
- `doi`: `10.5281/zenodo.24891865` (valid Concept / `v0.1.1-audited` DOI — Zenodo automatically creates a new version DOI linked to the same Concept DOI when a new GitHub Release tag is published)
- Invalid `license: NOASSERTION` remains **absent** (verified).
- **Pre-tag update needed (once license is approved):** bump `version: v0.2.0-workbench` and update `date-released` in `CITATION.cff` immediately before creating GitHub Release `v0.2.0-workbench`.
