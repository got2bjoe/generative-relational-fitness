# Independent-review checklist

- [x] Verify every reference, DOI, quotation, and publication date against primary source. *(44/44 early DOIs verified via Crossref/DataCite; separated external scholarly bibliography from formal repository references in `wisdom-beyond-substrate.md` and `GRF_OPEN_PROBLEMS_AND_FUTURE_RESEARCH.md` on 2026-12-07; final print-edition page check for Goodenough 2003 in earlier manuscripts still recommended before submission.)*
- [x] Check mathematical definitions for hidden assumptions. *(Audited formal schema in wisdom paper, E1/E2/E3 definitions, and Phases L–W+ hardening `CE53–CE56`: `IsSIW_Strong`, `TrajectorySustainedInfo`, output-differentiating `IsCoupledInfoOrg` scope, and deterministic `ruleEmergGRF` caveat.)*
- [x] Re-derive each proof independently; label numerical evidence vs proof. *(Phases A–W+ verified across pure-stdlib certificates and Core Lean 4 `v4.36.0`: `52` clean files, `202` audited theorems with `137` at `[]` and `0` `Classical.choice` across L–W+, `CE1–CE56`, snapshot `a946efb` / CI run `47763715388` `4/4` green.)*
- [x] Check each conjecture against classical, quantum, nonsignalling, PR-box, and almost-quantum examples where applicable.
- [x] Identify previously published theorems and give clear credit.
- [x] Reproduce scripts in a clean environment; record dependencies and versions. *(Python 3.11.15 `experiments/requirements.txt` & `requirements-lock.txt`, GitHub Actions `.github/workflows/verify-experiments.yml`, and automated cross-reference link hygiene check.)*
- [x] Review formal claims involving pregeometry, time emergence, quantum reconstruction assumptions, and local-to-global obstructions for overinterpretation.
- [x] Audit dual-scope licensing alignment (`experiments/LICENSE` and `lean/LICENSE` MIT for code; `LICENSE_PENDING.md` All Rights Reserved for texts; `CITATION.cff` omits root `license:` key; no protected files touched).
- [ ] Confirm final journal target selection and author agreement (`submissions/wisdom-beyond-substrate/` staged for PhilArchive / journal target selection).
- [x] Publish only author-approved releases (`v0.3.0-foundation` approved by author on 2026-12-07 after separating the 8 spiritual/theological-linguistic drafts from `main`).
