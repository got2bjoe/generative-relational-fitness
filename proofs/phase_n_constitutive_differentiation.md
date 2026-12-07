# Phase N — Formal Proofs & Counterexamples: Constitutive Differentiation and Relational Nonseparability

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Canonical Research Proof Archive (Markdown — Machine-Checked in Core Lean 4 `v4.36.0`).  
**Governing Charter & Context:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](../docs/FOUNDATIONAL_RESEARCH_CHARTER.md) (strictly secular mathematical & philosophical scope; zero spiritual, theological, or speculative classical terminology).  
**Lean 4 Formal Modules:**
- [`lean/GRF/ConstitutiveDifferentiation.lean`](../lean/GRF/ConstitutiveDifferentiation.lean) (**N1**)
- [`lean/GRF/RelationalNonseparability.lean`](../lean/GRF/RelationalNonseparability.lean) (**N2**)
- [`lean/GRF/ConstitutiveDependence.lean`](../lean/GRF/ConstitutiveDependence.lean) (**N3**)
- [`lean/GRF/ExplanatoryPowerLimits.lean`](../lean/GRF/ExplanatoryPowerLimits.lean) (**N4**)

---

## Plain-English Summary of Phase N Proofs

Phase N investigates the constitution of **distinguishability itself**, **relational nonseparability**, **constitutive dependencies**, and **foundational explanatory power** relative to competing object-first, information-first, and law-first ontologies. Every theorem in Phase N is machine-verified in Core Lean 4 `v4.36.0` with **zero `Classical.choice` (`10` theorems at `0` axioms `[]`, `4` at `[propext]`/`[propext, Quot.sound]`)**:

1. **N1 — Constitutive Differentiation Without Individual Labels:** Passing once to the relational-indistinguishability quotient `ExtQuot R` produces an already separated role space in a single quotient step (`n1_quotient_is_already_separated`). Any consequential apartness strictly requires both carrier size $\ge 2$ (`n1_subsingleton_zero_differentiation`) and selective compatibility boundaries (`n1_trivial_relation_zero_differentiation`). Counterexample **`CE10`** proves constructively (Quine–Saunders weak discernibility) that symmetric irreflexive opposition `K2Rel` (`x ≠ y` on `Bool`) differentiates `false` from `true` even though a swap automorphism maps `false ↦ true` and leaves zero unary invariant properties to tell them apart.
2. **N2 — Intrinsic vs. Cut-Relative Nonseparability:** Over any product $X \times Y$, independent factorization (`P x ∧ Q y`) holds **if and only if** `R` obeys Boolean rectangularity (`n2_separable_iff_rectangular`, `0` axioms). Cut-preserving bijections preserve nonseparability (`n2_nonseparability_iso_invariant`). Counterexample **`CE11`** proves that diagonal equality `R_diag` (`a = b`) is nonseparable only *relative to a coordinate cut*—a reversible `cnotSwap` map turns it into `True ∧ (v = false)`. By contrast, `R_nand` (`¬ (a = true ∧ b = true)`, holding on `3` of `4` pairs) is **absolutely nonseparable across all global bijections of `Bool × Bool`** (`n2_absolute_nonseparability_r_nand`, `0` axioms).
3. **N3 — Asymmetric vs. Underdetermined Dependencies:** Nonseparability witnesses force simultaneous consequential differentiation in both participants (`n3_nonseparable_entails_mutual_differentiation`), whereas differentiation does **not** force nonseparability (`n3_differentiation_does_not_entail_nonseparability`) or organizing composition (`n3_diff_without_nontrivial_organization`). Crucially, Counterexample **`CE12`** demonstrates honestly that on a fixed closed compatible system (`G_id` vs. `opId`), admissibility-first and law-first descriptions are inter-definable (`G_from_org ↔ G_id`), leaving priority formally underdetermined on closed equilibrium systems.
4. **N4 — Exact Explanatory Scope Against Rivals:** Every information probe (`ConsequentialDiff`) necessarily induces a selective binary compatibility relation (`n4_info_probe_presupposes_selective_compatibility`). Furthermore, even identical 1-step admissibility (`Adm`) *plus* an identical non-empty organizing composition (`op01`) fail to distinguish an open continuing system (`G_loop`) from a dead-end collapse (`G_dead`) (`n4_law_alone_underdetermines_continuation`).

---

## Established Literature & Honest Novelty Boundaries

- **Standard Literature Incorporated:**
  - Leibniz's Identity of Indiscernibles; Quine (1976) and Saunders (2003) / Muller–Saunders (2008) weak discernibility in symmetric irreflexive relations ($K_2$).
  - Brouwer–Heyting–Bishop constructive apartness relations; quotient/extensionality in intuitionistic type theory.
  - Boolean matrix rank-1 / rectangularity characterization (Kim 1982; Chu spaces / Formal Concept Analysis).
  - Tensor-product / subsystem factorization relativity (Zanardi 2001).
  - Newman (1928) triviality limit for structure without selective constraints; Fine (2012) grounding vs. formal equivalence; Ladyman (1998), Floridi (2008), Bateson (1972), Montévil–Mossio (2015), Kolchinsky–Wolpert (2018).
- **Phase N Structural Contributions & Refutations:**
  - Machine-checked kernel unification of weak discernibility (`CE10`) and single-step quotient role constitution (`n1_quotient_is_already_separated`) exposing exact unavoidable cardinality/selectivity prerequisites without `Classical.choice`.
  - Clean type-theoretic separation between cut-relative nonseparability (`CE11` on `R_diag`) and global bijection-invariant nonseparability (`n2_absolute_nonseparability_r_nand`) proved uniformly over arbitrary inverses `(f, g)`.
  - Explicit formal negative boundary (`CE12`) accepting underdetermination on closed compatible systems, paired with `n4_law_alone_underdetermines_continuation` proving continuation / non-exhaustion separates relational fitness from both bare 1-step admissibility and sequential organizing laws.

---

## 1. N1 — Constitution of Differentiation (`GRF.ConstitutiveDifferentiation`)

Define relational indistinguishability and constructive apartness relative to a binary participation relation $R : X \to X \to \mathrm{Prop}$:
$$\mathrm{RelIndist}_R(x, y) :\equiv \forall z,\; \big((R(x, z) \leftrightarrow R(y, z)) \wedge (R(z, x) \leftrightarrow R(z, y))\big),$$
$$\mathrm{RelApart}_R(x, y) :\equiv \exists z,\; \neg\big((R(x, z) \leftrightarrow R(y, z)) \wedge (R(z, x) \leftrightarrow R(z, y))\big).$$

- **Theorem N1.1 (`n1_quotient_is_already_separated`, `[propext, Quot.sound]`, zero `Classical.choice`):** Defining `ExtQuot R := Quot (RelIndist R)` and lifting $R$ onto roles via nested `Quot.lift` (`liftRel_mk : liftRel R [x] [y] = R x y`), we prove $\forall q_1, q_2 : \mathrm{ExtQuot}\, R,\; \mathrm{RelIndist}_{\mathrm{liftRel}\, R}(q_1, q_2) \to q_1 = q_2$. Thus relational differentiation and constituted role identity close in a single quotient step without importing Choice.
- **Theorems N1.2a–b (`n1_subsingleton_zero_differentiation`, `n1_trivial_relation_zero_differentiation`, both `[]` — `0` axioms):** Both subsingleton carriers ($\forall x y, x = y$) and non-selective relations ($(\forall x y, \neg R x y) \vee (\forall x y, R x y)$) force $\forall x y, \neg \mathrm{RelApart}_R(x, y)$. Thus cardinality $\ge 2$ and selective relational exclusion/compatibility are unavoidable minimal formal commitments.
- **Counterexample CE10 (`n1_ce10_weak_discernibility_without_automorphism_individuation`, `[propext]`):** On `K2Rel := (· ≠ ·)` over `Bool`, `RelApart K2Rel false true` holds (via `z = false`), `swapBool := (! ·)` preserves `K2Rel` everywhere and sends `false ↦ true`, and every swap-invariant unary predicate $P$ satisfies $P(\mathrm{false}) \leftrightarrow P(\mathrm{true})$. Differentiation is thus constituted purely by opposition without intrinsic monadic labels.

---

## 2. N2 — Relational Nonseparability (`GRF.RelationalNonseparability`)

Define `IsProductSeparable R := ∃ P Q, ∀ x y, R x y ↔ P x ∧ Q y` and `IsRectangular R := ∀ x₁ x₂ y₁ y₂, R x₁ y₁ → R x₂ y₂ → R x₁ y₂`.

- **Theorem N2.1 (`n2_separable_iff_rectangular`, `[]` — `0` axioms):** `IsProductSeparable R ↔ IsRectangular R`. Forward direction follows from conjunction elimination; backward direction sets $P(x) :\equiv \exists y, R(x,y)$ and $Q(y) :\equiv \exists x, R(x,y)$.
- **Theorem N2.2 (`n2_nonseparability_iso_invariant`, `[]` — `0` axioms):** Any factorized bijection preserving $R$ preserves `IsProductSeparable`.
- **Counterexample CE11 (`n2_ce11_cut_relative_nonseparability_r_diag`, `[]` — `0` axioms):** Diagonal equality `R_diag a b := (a = b)` is non-rectangular (`R_diag false false`, `R_diag true true`, yet `¬ R_diag false true`), hence `¬ IsProductSeparable R_diag`. Yet the global involution `cnotSwap (u, v) := (u, xor u v)` transforms `R_diag ∘ cnotSwap` into the product `(fun _ => True) ∧ (fun v => v = false)`.
- **Theorem N2.3 (`n2_absolute_nonseparability_r_nand`, `[]` — `0` axioms):** For `R_nand a b := ¬ (a = true ∧ b = true)` and **arbitrary** global inverse maps `f, g : Bool × Bool → Bool × Bool` (`f (g p) = p` and `g (f p) = p`), let `bad := f (true, true)`. Since flipping either coordinate of `bad` yields a pair distinct from `bad`, `g` maps both flipped neighbors away from `(true, true)`, forcing $R'(!bad.1, bad.2)$ and $R'(bad.1, !bad.2)$. If $R' = P \wedge Q$, then $Q(bad.2)$ and $P(bad.1)$ both hold, forcing $R'(bad.1, bad.2) = R_{\mathrm{nand}}(\mathrm{true}, \mathrm{true})$, contradiction. Nonseparability of `R_nand` is therefore an intrinsic bijection-invariant structural property.

---

## 3. N3 — Constitutive Dependence (`GRF.ConstitutiveDependence`)

- **N3.1 (`n3_nonseparable_entails_mutual_differentiation`, `[]`):** Every witness to broken rectangularity (`R x₁ y₁ ∧ R x₂ y₂ ∧ ¬ R x₁ y₂`) forces both `X`-differentiation and `Y`-differentiation simultaneously.
- **N3.2 (`n3_differentiation_does_not_entail_nonseparability`, `[]`):** Product-separable `R_sep` still differentiates `false` from `true`.
- **N3.3 (`n3_diff_without_nontrivial_organization`, `[]`):** `inertOrg` (`probe := id`, `op := fun _ _ => none`) exhibits consequential differentiation with zero organizing binary compositions.
- **Counterexample CE12 (`n3_ce12_fitness_vs_organization_underdetermined_on_closed_system`, `[]`):** Defining `G_from_org c e c' := c = e ∧ c' = e ∧ opId e e = some e` recovers `∀ c e c', G_from_org c e c' ↔ G_id c e c'`. Thus on closed compatible equilibria, formal compatibility underdetermines priority between relational fitness predicates and organizing operations.

---

## 4. N4 — Foundational Explanatory Power & Limits (`GRF.ExplanatoryPowerLimits`)

- **Theorem N4.1 (`n4_info_probe_presupposes_selective_compatibility`, `[]` — `0` axioms):** Any `ConsequentialDiff` object (`probe witnessA ≠ probe witnessB`) determines an induced compatibility relation `Compat x y := probe x = probe y` that is necessarily inhabited on reflexive pairs (`Compat a a`) and negated across the witness pair (`¬ Compat a b`).
- **Theorem N4.2 (`n4_law_alone_underdetermines_continuation`, `[propext]`):** On `C = Fin 3, E = Fin 2`, `G_loop` and `G_dead` agree identically on all `Adm` queries and both satisfy `OrgCompatible · op01` for the non-empty sequential operation `op01 0 e₂ = some e₂`, yet `FitProj G_loop 0 1` holds while `¬ FitProj G_dead 0 1` (since `2` has no outgoing transition). Organizing law + 1-step admissibility therefore cannot account for openness to further becoming without an explicit continuation/relational-fitness criterion.
