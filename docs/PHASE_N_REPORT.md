# Phase N Report — Constitutive Differentiation and Relational Nonseparability

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Canonical Research Report (Markdown — Integrated with Core Lean 4 `v4.36.0`).  
**Governing Charter & Context:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](FOUNDATIONAL_RESEARCH_CHARTER.md), [`docs/PHASE_M_REPORT.md`](PHASE_M_REPORT.md), [`docs/CORRECTIVE_AUDIT_AND_BOUNDARY_REVIEW.md`](CORRECTIVE_AUDIT_AND_BOUNDARY_REVIEW.md).  
**Formal Proof Suite & Registries:** [`proofs/phase_n_constitutive_differentiation.md`](../proofs/phase_n_constitutive_differentiation.md), [`lean/axiom_audit.json`](../lean/axiom_audit.json), [`lean/dependency_registry.json`](../lean/dependency_registry.json).

---

## Executive Plain-English Summary

Phase N asks whether **consequential differentiation** (Information), **relational fitness** (Wisdom), and **informational organization** (Intelligence) can account for the **constitution of distinguishability itself** without secretly borrowing pre-made individuals or arbitrary formal artifacts. All **14** Phase N theorems are machine-checked in Core Lean 4 `v4.36.0` with **zero `Classical.choice`** (**10** pure constructive `0`-axiom proofs and **4** `[propext]`/`[propext, Quot.sound]` proofs).

What Phase N actually found—including both sharp positive results and honest negative limits—directly informs the original wisdom proposition (*"Wisdom is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming"*):

1. **N1 — Differentiation Without Standalone Labels (`GRF/ConstitutiveDifferentiation.lean`):**
   - **Strengthens & Extends:** Counterexample **`CE10`** (formalizing Quine 1976 / Saunders 2003 weak discernibility) proves with `0` axioms that two participants can be consequentially distinct (`RelApart K2Rel false true`) purely through irreflexive opposition even when an exact symmetry (`swapBool`) swaps them and wipes out every invariant single-item tag. Quotienting by `RelIndist` constitutes separated roles in a single step (`n1_quotient_is_already_separated`, `[propext, Quot.sound]`, zero choice).
   - **Qualifies:** Unavoidable minimal formal requirements remain: at least two participants (`n1_subsingleton_zero_differentiation`) and selective non-trivial compatibility (`n1_trivial_relation_zero_differentiation`), both proved at `0` axioms.

2. **N2 — When Nonseparability Is Real vs. Coordinate Illusion (`GRF/RelationalNonseparability.lean`):**
   - **Extends & Qualifies:** We prove constructively (`n2_separable_iff_rectangular`, `0` axioms) that a binary relation splits into two independent parts `P x ∧ Q y` **if and only if** it forms a Boolean rectangle. Counterexample **`CE11`** proves that diagonal identity `a = b` (`R_diag`) only *looks* nonseparable in one coordinate cut—a reversible `cnotSwap` rotation turns it into two independent pieces (`True ∧ v = false`). By contrast, `R_nand` (`¬ (a = true ∧ b = true)`, holding on `3` of `4` pairs) is **proved impossible to factorize under every global bijection on `Bool × Bool`** (`n2_absolute_nonseparability_r_nand`, `0` axioms). Genuine relational nonseparability is therefore a real structural fact when grounded in prime/non-factorizable compatibility counts, not merely a trick of notation.

3. **N3 — What Dependencies Hold vs. What Remains Underdetermined (`GRF/ConstitutiveDependence.lean`):**
   - **Strengthens:** Any genuine nonseparability witness forces consequential differentiation in both participants simultaneously (`n3_nonseparable_entails_mutual_differentiation`, `0` axioms), whereas differentiation alone does not guarantee nonseparability (`n3_differentiation_does_not_entail_nonseparability`) or organizing operations (`n3_diff_without_nontrivial_organization`).
   - **Honest Challenge / Qualification (`CE12`):** On closed equilibrium systems with compatible organizing rules (`G_id` and `opId`), admissibility-first relations and law-with-domain rules are mutually inter-definable (`G_from_org ↔ G_id`, `0` axioms). **Formal mathematics on closed static systems cannot by itself force one-way ontological priority between relational fitness and informational organization.**

4. **N4 — What Competing Accounts Presuppose (`GRF/ExplanatoryPowerLimits.lean`):**
   - **Object-First Rivals:** Refuted as indispensable primitives on finite relational networks by **`CE10`** (weak discernibility without monadic labels) and `n1_quotient_is_already_separated` (roles constituted from participation equivalence), while noting that `n1_subsingleton_zero_differentiation` and `m1_empty_participation_no_identities` still require an inhabited carrier of participants/participations.
   - **Information-First Rivals:** `n4_info_probe_presupposes_selective_compatibility` (`0` axioms) proves every `ConsequentialDiff` probe induces a necessarily non-trivial compatibility relation (`Compat` both holds and fails somewhere), showing consequential differentiation cannot float free of selective compatibility.
   - **Law-First Rivals:** `n4_law_alone_underdetermines_continuation` (`[propext]`) proves two ternary systems (`G_loop` and `G_dead`) can share identical 1-step admissibility AND the identical non-empty organizing law `op01` while diverging completely on whether possibilities stay open for further transitions (`FitProj G_loop 0 1` vs. `¬ FitProj G_dead 0 1`). Sequential laws plus static distinctions underdetermine *further becoming*.

---

## 1. Machine-Checked Phase N Ledger (All `14` Theorems)

| Area | Lean Theorem | Axioms | Verdict & Relation to Wisdom Proposition |
|---|---|---|---|
| **N1** | `n1_quotient_is_already_separated` | `['propext', 'Quot.sound']` | Single quotient step over `RelIndist` produces fully extensional role identities (0 Choice). |
| **N1** | `n1_subsingleton_zero_differentiation` | `[]` (`0`) | Minimum cardinality ($\ge 2$) required for any consequential apartness. |
| **N1** | `n1_trivial_relation_zero_differentiation` | `[]` (`0`) | Selective compatibility (neither empty nor total) is unavoidable for differentiation. |
| **N1 / CE10** | `n1_ce10_weak_discernibility_without_automorphism_individuation` | `['propext']` | Refutes individual-label prerequisite: `K2Rel` differentiates via opposition under full swap symmetry. |
| **N2** | `n2_separable_iff_rectangular` | `[]` (`0`) | Exact constructive criterion: product separability $\iff$ Boolean rectangularity. |
| **N2** | `n2_nonseparability_iso_invariant` | `[]` (`0`) | Cut-preserving bijections preserve nonseparability strictly. |
| **N2 / CE11** | `n2_ce11_cut_relative_nonseparability_r_diag` | `[]` (`0`) | Separates coordinate-cut artifacts (`R_diag` factorizes under `cnotSwap`) from intrinsic nonseparability. |
| **N2** | `n2_absolute_nonseparability_r_nand` | `[]` (`0`) | `R_nand` resists product factorization under ALL global bijections `Bool × Bool ↔ Bool × Bool`. |
| **N3** | `n3_nonseparable_entails_mutual_differentiation` | `[]` (`0`) | Nonseparable coupling forces differentiation on both sides of the relation. |
| **N3** | `n3_differentiation_does_not_entail_nonseparability` | `[]` (`0`) | Differentiation occurs even in strictly product-separable `R_sep`. |
| **N3** | `n3_diff_without_nontrivial_organization` | `[]` (`0`) | Differentiation exists even with empty binary composition (`op := none`). |
| **N3 / CE12** | `n3_ce12_fitness_vs_organization_underdetermined_on_closed_system` | `[]` (`0`) | Honest boundary: closed `(G_id, opId)` exhibits exact mutual inter-definability (`G_from_org ↔ G_id`). |
| **N4** | `n4_info_probe_presupposes_selective_compatibility` | `[]` (`0`) | Consequential difference probes necessarily induce selective compatibility/incompatibility. |
| **N4** | `n4_law_alone_underdetermines_continuation` | `['propext']` | Organizing law `op01` + 1-step `Adm` still fails to settle `FitProj` continuation (`G_loop` vs. `G_dead`). |

---

## 2. Aggregate Repository Verification Summary (`Phases A–N`)

- **Core Lean 4 Build & Audit:** `18` `.lean` files clean (`0` `sorry`, `admit`, `axiom`, `opaque`, `constant`, or `ofReduceBool`, `-DwarningAsError=true`), **`87` `#print axioms`-audited theorems**:
  - **`55`** `pure_constructive_0_axioms` (`10` in Phase N)
  - **`29`** `intuitionistic_quotient_no_choice` (`4` in Phase N)
  - **`3`** `classical_choice` (**`0`** in Phases L, M, and N)
- **Dependency Registry ([`lean/dependency_registry.json`](../lean/dependency_registry.json)):** **`323`** kernel declarations (**`140`** theorems), **`12`** formal counterexample refutations (**`CE1–CE12`**), and **`3`** cleanly isolated Stage-2 / open conjecture entries (`E2.1–E2.2`, `C1`, `H3_open`).
- **Scope Boundary Maintained:** Zero spiritual, theological, *Logos*, or *Nous* imports; formal predicates (`FitProj`, `ArticDistinguishes`, `OrgCompatible`, `IsProductSeparable`, `RelApart`) are explicitly distinguished from full philosophical concepts throughout.
