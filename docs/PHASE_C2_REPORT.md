# Phase C2 — Working Technical Report: The Constitution of Substance (`C2.1–C2.6`, `CE121–CE127`)

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** **Working Research Checkpoint (Completed & Machine-Verified).** Machine-checked in Core Lean 4 (`v4.36.0`, `-DwarningAsError=true`, `0` `sorry`, `0` new `Classical.choice` across all `8` Phase C2 audited theorems) + Pure-Stdlib Python Exhaustive Search ([phase_c2_substance_constitution.py](../experiments/phase_c2_substance_constitution.py), [phase_c2_results.json](../experiments/phase_c2_results.json)).  
**Scope Note:** Strictly secular mathematical, scientific, and philosophical investigation adhering to established public/private separation boundaries.

---

## Plain-English Summary

Phase C2 investigates one foundational question: **how does the complementary unity of relational fitting and processual articulation constitute a determinate substantial participant—without smuggling in a pre-baked `hasForm` flag, and without assuming that substance must persist, loop back on itself, or act on its own?**

We preserve our three foundational definitions verbatim:
- **Information** is consequential differentiation.
- **Intelligence** is the organization of information.
- **Wisdom** is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.

Neither relational fitting (`fit`) nor processual articulation (`art`) is assumed independently prior to the other. Working inside a single-sorted relation-process frame `RPFrame X` (`fit : X → X → Prop`, `art : X → X → X → Prop`, `sound : art a b s → fit a b`), we define a constituted substantial participant (`IsConstitutedSubstance F s`) purely internally by three conditions:
1. **Relational-Processual Genesis:** some fitting pair `(a, b)` articulates `s` (`fit a b ∧ art a b s`);
2. **Determinate Congruence:** indistinguishable inputs (`RPIndist`) produce indistinguishable outcomes (`RPIndist F s s'`);
3. **Non-Trivial Relational Profile:** `s` is relationally apart (`RPApart`) from at least one element in `F`.

### Key Discoveries & Honest Boundaries

1. **Non-Circular Constitution Without `hasForm` or Persistence (`c2_constituted_substance_quotient_determinacy`, `CE121`, `CE123`):**
   - Determinate substantial identity lifts canonically onto the indistinguishability quotient `RPQuot F` (`[propext, Quot.sound]`, `0` `Classical.choice`), eliminating Phase Z `CE86`'s stipulated `hasForm : Bool` flag.
   - `CE121` (`passiveFrame` on `Fin 3`, `['propext']`) proves that a genuinely constituted substance (`2`) requires **zero** self-idempotence (`¬ art 2 2 2`), zero dynamical recurrence, and zero outgoing or incoming processual activity.
   - `CE123` (`derivPartFrame` on `Fin 4`, `['propext']`) proves that a non-idempotent constituted derivative (`2`) can enter into further relation (`art 0 2 3`) to constitute a new substantial participant (`3`) that `(0, 1)` never directly generates—entirely without `hasForm : Bool`.
   - Exhaustive Python enumeration over all `625 = 5⁴` binary (`n = 2`) `RPFrame`s confirms `348` substantial instances across `238` frames, of which **`222` (`63.8%`) are non-idempotent** and **`16` (`4.6%`) are strictly processually passive** (`0` fit-only, `0` universal-uniform, `0` diagonal counterexamples). Across all `512` `n = 3` `fit` relations, the same zero-counterexample invariants hold (`1,088/1,344` non-idempotent and `28/1,344` passive in the canonical deterministic sweep).
2. **Joint Necessity of Fitting & Articulation (`CE122`, `[]`):**
   - `fitOnlyFrame` proves consequential relational differentiation (`RPApart`) without processual articulation constitutes `0` substances.
   - `unselectiveFrame` proves universal indiscriminate articulation without selective contrast flattens all apartness and constitutes `0` substances.
3. **Foundation Zero Obstructions — What Pure Extensional Mathematics Cannot Derive (`CE124–CE127`):**
   - **Two-Sorted Re-Entry Obstruction (`CE124`, `['propext']`):** If occurrences live in a separate sort `O` with no map `O → P`, arbitrary relabelings of `O` leave `fit` and existential articulation invariant, and cardinality mismatches (`Fin 3 ↛ Fin 2`, all `8/8` maps failing injectivity) obstruct faithful re-entry.
   - **Single-Sorted Congruence Obstruction (`CE125`, `['propext']`):** Even inside a single shared type `X`, unifying outcomes and participants does not automatically confer substantial determinacy (`ambigFrame` articulates apart outcomes `2` and `3` from `(0, 1)`). Merely saying "an occurrence can enter other relations" relocates the ambiguity unless congruence closes over indistinguishability.
   - **Universal Lawvere/Cantor Diagonal Non-Totality (`CE126`, `[]`):** For **every** carrier `X` and relation `R`, `D x := ¬ F.fit x x` fails to be represented as `F.fit s` for any `s : X`. Consequential differentiation (`X → Prop`) is universally strictly wider than substantial manifestation (`X`).
   - **Substance-First Extensional Underdetermination (`CE127`, `[]`):** Extending `CE12`, `CE51`, and `CE106`, `RPFrame X` stands in an exact `rfl` bijection with static `SubstFirstFrame X`. Extensional single-sorted mathematics gives exact intrinsic criteria for constituted substance inside `X`, while underdetermining extra-formal ontological priority without a non-extensional/process-native foundation (`C2_NON_EXTENSIONAL_REENTRY` isolated as open).

---

## Verification Ledger & Theorem Summary (`CE121–CE127`)

| Theorem / ID | Lean Declaration & Module | Axioms | Verified Result |
|---|---|---|---|
| **C2.1** | `c2_constituted_substance_quotient_determinacy` (`GRF.SubstanceConstitution`) | `['propext', 'Quot.sound']` | Canonical quotient determinacy on `RPQuot F` + well-defined `liftFit` |
| **CE121** | `c2_ce121_substance_without_persistence_recurrence_or_activity` (`GRF.SubstanceConstitution`) | `['propext']` | `IsConstitutedSubstance passiveFrame 2` with zero persistence, recurrence, or activity |
| **CE122** | `c2_ce122_joint_necessity_of_fitting_and_articulation` (`GRF.SubstanceConstitution`) | `[]` | `fitOnlyFrame` vs. `unselectiveFrame` both yield `0` substantial participants |
| **CE123** | `c2_ce123_non_circular_derivative_participation_without_hasForm` (`GRF.SubstanceConstitution`) | `['propext']` | Non-idempotent `2` participates with `0` to constitute `3` without `hasForm : Bool` |
| **CE124** | `c2_ce124_two_sorted_reentry_obstruction` (`GRF.SubstanceObstructions`) | `['propext']` | `O`-relabeling invariance + `Fin 3 ↛ Fin 2` injective re-entry impossibility |
| **CE125** | `c2_ce125_single_sorted_congruence_obstruction` (`GRF.SubstanceObstructions`) | `['propext']` | Shared carrier `Fin 4` fails congruence on `ambigFrame` (`2` vs. `3`) |
| **CE126** | `c2_ce126_diagonal_non_totality_of_substance` (`GRF.SubstanceObstructions`) | `[]` | Universal diagonal proof that `D x := ¬ F.fit x x` escapes substantial manifestation |
| **CE127** | `c2_ce127_substance_first_extensional_underdetermination` (`GRF.SubstanceObstructions`) | `[]` | Exact `rfl` round-trip bijection `RPFrame X ↔ SubstFirstFrame X` preserving `IsConstitutedSubstance` |

- **Lean 4 Full Audit (`audit_lean.py`):** `93` files clean (`0` `sorry`/`admit`/`axiom`/`opaque`/`constant`); **`333` audited theorems** (`181` `0`-axiom `[]`, `149` intuitionistic choice-free, **`3` legacy `Classical.choice`** — `0` added in Phase C2); `1,995` declarations (`599` theorems); `CE1–CE127` registered; `13` isolated non-kernel items (`C2_NON_EXTENSIONAL_REENTRY` added).
- **Pure-Stdlib Python (`phase_c2_substance_constitution.py`):** All exhaustive `n = 2` (`625` frames), `n = 3` (`512` `fit` relations), and `CE121–CE125` witness checks passed, output saved to [`experiments/phase_c2_results.json`](../experiments/phase_c2_results.json), wired into [`.github/workflows/verify-experiments.yml`](../.github/workflows/verify-experiments.yml).
