# Mathematical Proof Companion — Phase C2: The Constitution of Substance

> **Research Status:** Working research checkpoint (`Phase C2`), machine-checked in Core Lean 4 (`v4.36.0`, `-DwarningAsError=true`, `0` `sorry`, `0` new `Classical.choice`) and verified by exhaustive finite Python enumeration (`experiments/phase_c2_substance_constitution.py`, `experiments/phase_c2_results.json`).

This proof companion documents the mathematical structure, constructive theorems, counterexamples (`CE121–CE127`), Foundation Zero audit, and honest obstructions established in **Phase C2 — The Constitution of Substance**.

All three foundational definitions are preserved verbatim:
- **Information** is consequential differentiation.
- **Intelligence** is the organization of information.
- **Wisdom** is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.

---

## 1. The Structural Question & Non-Circular Framework (`GRF/SubstanceConstitution.lean`)

Phase Z (`CE86`, `lean/GRF/PhaseZHardening.lean`) demonstrated structural consistency of form emergence via `UnifiedState` and `hasForm : Bool`, yet introducing `hasForm` as a primitive Boolean property stipulates substantial manifestation rather than deriving it.

To test whether the complementary unity of **relational fitting** (`fit`) and **processual articulation** (`art`) can characterize constituted substantial participants without stipulating `hasForm`, and without assuming persistence, recurrence, independent generative capacity, or actual subsequent participation, we introduce the complementary relation-process frame `RPFrame X`:

- `fit : X → X → Prop` — relational fitting / compatibility between participants;
- `art : X → X → X → Prop` — processual articulation of outcome `s : X` by `(a, b)`;
- `sound : ∀ a b s : X, art a b s → fit a b` — articulation presupposes relational fitting.

Indistinguishability `RPIndist F x y` requires identical participation across every third context `z : X` in both `fit` (left/right) and `art` (left/right slots over all outcomes `s`). `RPApart F x y` witnesses `∃ z` breaking `RPIndist`.

We define `IsConstitutedSubstance F s` strictly by three intrinsic conditions:
1. **Relational-Processual Genesis:** `∃ a b : X, F.fit a b ∧ F.art a b s`;
2. **Determinate Congruence:** `∀ a b a' b' s', F.art a b s → RPIndist F a a' → RPIndist F b b' → F.art a' b' s' → RPIndist F s s'`;
3. **Non-Trivial Relational Profile:** `∃ y : X, RPApart F s y`.

### Key Theorems (`0` `Classical.choice`)

1. **`c2_constituted_substance_quotient_determinacy` (`[propext, Quot.sound]`):**
   Inside `RPQuot F := Quot (RPIndist F)`, whenever `s` satisfies `IsConstitutedSubstance F s` via `F.art a b s`, any indistinguishable pair `a' ~ a`, `b' ~ b` articulating `s'` yields the identical quotient role `Quot.mk (RPIndist F) s = Quot.mk (RPIndist F) s'`. Furthermore, relational fitting lifts cleanly to `liftFit : RPQuot F → RPQuot F → Prop` satisfying `liftFit [x] [y] ↔ F.fit x y`.
2. **Counterexample `CE121` (`c2_ce121_substance_without_persistence_recurrence_or_activity`, `['propext']`, `0` `Classical.choice`):**
   Constructs `passiveFrame : RPFrame (Fin 3)` where `(0, 1)` fits and articulates `2`, and `fit 0 2` gives `2` a distinct relational profile from `0` and `1`. Proves `IsConstitutedSubstance passiveFrame 2` alongside `¬ art 2 2 2` (fails Karoubi M1 idempotence / persistence) and `∀ z t, ¬ art 2 z t ∧ ¬ art z 2 t` (zero outgoing or incoming processual activity, zero recurrence, zero independent generative capacity).
3. **Counterexample `CE122` (`c2_ce122_joint_necessity_of_fitting_and_articulation`, `0` axioms `[]`):**
   Proves both poles are jointly required:
   - `fitOnlyFrame` (`fit := (· ≠ ·)`, `art := ⊥` on `Bool`) realizes consequential relational apartness (`RPApart`) without constituting any substantial participant (`∀ s, ¬ IsConstitutedSubstance`).
   - `unselectiveFrame` (`fit := ⊤`, `art := ⊤` on `Bool`) realizes universal `art` genesis yet collapses all apartness (`∀ x y, ¬ RPApart`) and constitutes zero substantial participants.
4. **Counterexample `CE123` (`c2_ce123_non_circular_derivative_participation_without_hasForm`, `['propext']`, `0` `Classical.choice`):**
   Constructs `derivPartFrame : RPFrame (Fin 4)` with zero Boolean form tokens: `(0, 1)` constitutes non-idempotent `2`, and `(0, 2)` subsequently constitutes `3` (`IsConstitutedSubstance`), even though `¬ art 2 2 2` and neither `(0, 1)` nor `(1, 0)` directly articulates `3`.

---

## 2. Foundation Zero Audit & Fundamental Obstructions (`GRF/SubstanceObstructions.lean`)

Applying **Foundation Zero** to `RPFrame` itself reveals what single-sorted type theory settles and what it cannot derive without external commitment. All four obstruction theorems hold with `0` `Classical.choice`:

5. **Counterexample `CE124` (`c2_ce124_two_sorted_reentry_obstruction`, `['propext']`):**
   If participants `P` and articulated occurrences `O` live in distinct sorts `TwoSortedRP P O` without a cross-sort re-entry map `O → P`:
   - Every bijection `(σ, σInv)` on `O` leaves `fit` and existential articulation `(∃ o, art a b o)` identically invariant, proving `O`-occurrences carry no internal `P`-participant identity;
   - For `P = Fin 2`, `O = Fin 3`, all `2³ = 8` maps `Fin 3 → Fin 2` fail injectivity (`¬ ∃ ι, Injective ι`), showing even with `O → P` available, cardinality bottlenecks obstruct faithful re-entry.
6. **Counterexample `CE125` (`c2_ce125_single_sorted_congruence_obstruction`, `['propext']`):**
   Merely unifying participants and outcomes inside one shared carrier `X` does **not** automatically constitute substantial participants: in `ambigFrame : RPFrame (Fin 4)`, pair `(0, 1)` articulates both `2` and `3`, while `fit 0 2` holds and `fit 0 3` fails (`RPApart 2 3`). Thus single-sorted re-entry violates congruence and yields zero substantial participants at `2` or `3`.
7. **Counterexample `CE126` (`c2_ce126_diagonal_non_totality_of_substance`, `0` axioms `[]`):**
   Universal Lawvere/Cantor diagonal impossibility: across **every** carrier `X : Type u` and **every** relation `R : X → X → Prop`, there is NO map `re : (X → Prop) → X` representing every predicate `D : X → Prop` as `R (re D)`. Inside every `RPFrame X`, the explicit predicate `D x := ¬ F.fit x x` is strictly unrealized by any substantial participant `s : X`. Thus **consequential differentiation is universally wider than constituted substantial manifestation**.
8. **Counterexample `CE127` (`c2_ce127_substance_first_extensional_underdetermination`, `0` axioms `[]`):**
   `RPFrame X` stands in an exact definitional (`rfl`) round-trip bijection with static object-first `SubstFirstFrame X` (`compat`, `interact`, `compat_guard`), preserving `IsConstitutedSubstance` identically. Extending `CE12`, `CE51`, and `CE106`, single-sorted extensional mathematics resolves structural conditions *within* `X` while underdetermining whether relation-process or static substance is extra-formally prior.
