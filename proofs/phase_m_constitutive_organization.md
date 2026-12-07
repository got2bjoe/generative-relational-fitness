# Phase M — Formal Proofs & Counterexamples: Constitutive Organization and Invariant Ontology

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Canonical Research Proof Archive (Markdown — Machine-Checked in Core Lean 4 `v4.36.0`).  
**Governing Charter & Context:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](../docs/FOUNDATIONAL_RESEARCH_CHARTER.md), [`papers/philosophy/intelligence-invariant-ontology-informational-organization.md`](../papers/philosophy/intelligence-invariant-ontology-informational-organization.md). *(Historical note: `GRF/WisdomLogosPolarity.lean` retains its module name for continuity only; all active scientific definitions below use strictly secular mathematical terminology and distinguish provisional formal predicates from the broader philosophical concepts they model.)*  
**Lean 4 Formal Modules:**
- [`lean/GRF/ConstitutivePriority.lean`](../lean/GRF/ConstitutivePriority.lean) (**M1**)
- [`lean/GRF/OrganizationOfOrganization.lean`](../lean/GRF/OrganizationOfOrganization.lean) (**M2**)
- [`lean/GRF/WisdomLogosPolarity.lean`](../lean/GRF/WisdomLogosPolarity.lean) (**M3**)
- [`lean/GRF/FoundationalInvariance.lean`](../lean/GRF/FoundationalInvariance.lean) (**M4**)

---

## Plain-English Summary of Phase M Findings

Phase M places **Lean 4 (`v4.36.0`) inside the investigation itself**—using formal proof construction, axiom tracking (`#print axioms`), and active counterexample hunting (`CE6–CE9`) to test what holds **by structural necessity** versus what sneaks in through hidden mathematical machinery:

1. **M1 — Second Order Arrives First (Constitutive, Not Chronological):** You can build well-behaved operational "identities" without starting from a primitive shelf of pre-existing objects. If you start solely with an associative web of *participations* $(P, \circ)$, only **self-stabilizing participations** ($e \circ e = e$, idempotents) act as invariant roles (`m1_karoubi_identity_emergence`, `0` axioms). Counterexample **`CE6`** proves that non-idempotent participations fail identity laws. Point-free closure operators (`cl(cl(x)) = cl(x)`) likewise constitute stable closed contexts without assuming atomic elements. *Honest limit:* even an objectless carrier still presupposes an inhabited participation domain $P$ (`m1_empty_participation_no_identities`) and equality.
2. **M2 — Organization Reconditioning Itself vs. Finite Cycling:** When informational organization can rewrite its own organizing rule (`EndogenousOrg`), it escapes fixed-rule partitions (`2` classes under frozen rules $\to$ all `4` operative classes under self-reconditioning, `m2_endogenous_constraint_transformation`). Yet Counterexample **`CE7`** proves constructively via finite pigeonhole (`constructive_pigeonhole_fin`, `0` `Classical.choice`) that **any deterministic self-modifying system inside a closed finite $(S \times R)$ carrier of size $N$ must cycle by step $N$**. Truly unbounded novel elaboration requires an open/unbounded medium (`m2_open_carrier_unbounded_novelty`) or ongoing external interaction—confirming `Theorem K4.2`'s bootstrapping boundary at the level of self-modifying rules.
3. **M3 — Single-Occurrence Relational Projections & Formal Predicate Separation (`GRF.WisdomLogosPolarity`):** Starting from **one single primitive occurrence relation** $G \subseteq C \times E \times C$ rather than separate coupled domains, we define three provisional formal predicates over $G$: 1-step admissibility + continuation `FitProj` ($F_G$), 1-step context discrimination `ArticDistinguishes` ($D_G$), and sequential composition compatibility `OrgCompatible` ($O_G$). Three purely mathematical results follow (**zero `Classical.choice` throughout**):
   - Total emptiness ($G = \bot$) OR unconstrained permissiveness ($G = \top$) destroys 1-step discrimination (`m3_total_G_collapses_articulation`): context discrimination strictly presupposes selective admissibility boundaries (`m3_articulation_requires_selective_G`).
   - Counterexample **`CE8`** (formal predicate separation): `G_id` and `G_swap` over `Fin 2` share **identical `Adm`, identical 1-step discrimination `ArticDistinguishes`, and identical 1-step continuation `FitProj`**, yet differ relationally (`G_id ≠ G_swap`) and invert `opId` (`OrgCompatible G_id opId ∧ ¬ OrgCompatible G_swap opId`). *Corrective Note:* Joseph never equated intelligence with *Logos* or wisdom (earlier phrasing conflated an external prompt hypothesis with Joseph's theory), and `CE8` does **not** prove ontological irreducibility; it proves only that the provisional 1-step predicates `(FitProj, ArticDistinguishes)` neither reconstruct $G$ nor determine sequential `OrgCompatible`.
   - 1-step discrimination does not guarantee further continuation (`m3_articulation_does_not_imply_further_becoming`), while selective `G_id` jointly satisfies all three formal predicates simultaneously without chronological hierarchy (`m3_triad_co_instantiated_without_hierarchy`).
4. **M4 — Representational Equivalence vs. Ontological Invariance:** Any substrate isomorphism `RelIso G₁ G₂` transports `Adm`, `FitProj`, `ArticDistinguishes` / `HasArticulation`, and `OrgCompatible` strictly (`m4_full_triad_transport_invariance`, `[propext]` only—zero metrics, clocks, probability, or choice), whereas lossy `Unit` coarse-graining destroys 1-step discrimination. Counterexample **`CE9`** proves that lossless isomorphism alone (`StaticIncidence ↔ DynamicTransition`) cannot dictate which interpretation is ontologically prior. Finally, Lean's `#print axioms` stratifies all `73` audited GRF theorems cleanly across constructive `0`-axiom (`45`), choice-free quotient/arithmetic (`25`), and `Classical.choice` (`3`).

---

## Established Mathematics vs. Phase M Structural Contributions

To keep attribution rigorous and avoid relabeling known theorems as new discoveries:
- **Standard Mathematical Constructions Used:**
  - *Idempotent splitting / Karoubi envelope* of a semigroup $(P, \circ)$ (Karoubi 1968; Freyd & Scedrov *Categories, Allegories*).
  - *Point-free Tarski / Galois closure operators* $(\le, \mathrm{cl})$ and fixed points $\mathrm{cl}(x) = x$.
  - *Finite Pigeonhole Principle* on `Fin (N + 1) → Fin N` (constructive decidable search variant).
  - *Transport of predicates and partial operations* along two-sided structure-preserving bijections (`RelIso`).
- **Original Phase M Results, Refutations, and Philosophical Separations:**
  - Formal separation of emergent identity roles from non-idempotent participations (**`CE6`**) and proof of carrier non-emptiness boundary in dependent type theory (`m1_empty_participation_no_identities`).
  - Quantitative finite self-reconditioning witness (`2 → 4` operative classes) paired constructively with the closed-carrier recurrence theorem (**`CE7`**) and open-carrier contrast (`m2_open_carrier_unbounded_novelty`).
  - Formalization of single-occurrence ternary relation `GenRel C E` deriving provisional 1-step continuation `FitProj`, 1-step context discrimination `ArticDistinguishes`, and sequential compatibility `OrgCompatible`: trivial total permissiveness collapses 1-step discrimination, `(FitProj, ArticDistinguishes)` underdetermines `G`, and 1-step discrimination does not determine `OrgCompatible` (**`CE8`** — formal predicate separation only).
  - Choice-free invariance of the entire triad under `RelIso`, formal separation of lossless equivalence from ontological priority (**`CE9`**), and exact kernel-verified `0`-axiom vs. `Quot.sound` vs. `Classical.choice` archaeology across `73` audited GRF theorems.

---

## 1. M1 — Constitutive Priority (`GRF.ConstitutivePriority`)

### 1.1 Objectless Participation Semigroup (Karoubi Idempotent Splitting)

Let $(P, \circ)$ be a `ParticipationSemigroup`: an associative binary composition on a type $P$ of participations, with **no primitive sort or type of objects/entities**. Define:
- **Emergent Role / Identity:** $\mathrm{IsIdempotent}(e) :\equiv (e \circ e = e)$.
- **Invariant Morphism `EmergentMorph e₁ e₂`:** a participation $f \in P$ invariant under left composition by $e_2$ and right composition by $e_1$: $e_2 \circ f = f$ and $f \circ e_1 = f$.

**Theorem M1.1 (`m1_karoubi_identity_emergence`, `[]` — 0 axioms).** For any idempotent participations $e_1, e_2, e_3, e_4$ and invariant morphisms $f : e_1 \to e_2$, $g : e_2 \to e_3$, $h : e_3 \to e_4$, emergent composition is associative and each idempotent acts as exact two-sided identity (`emergentComp g (emergentId e₂) = g`, etc., on `.val`).

*Proof.* Immediate from the invariance equations `g.right_inv`, `f.left_inv`, `f.right_inv`, and associativity `S.assoc`. $\square$

### 1.2 Counterexample CE6 (`m1_ce6_non_idempotent_fails_identity_role`, `[]` — 0 axioms)

- **Refuted Unqualified Claim:** *Every participation inside an objectless associative composition constitutes an emergent operational identity.*
- **Formal Witness:** Over `Bool` with `comp := xor` (`xorSemigroup`, associative by exhaustive check over $2^3 = 8$ triples), `false` satisfies `false ^^ false = false` (`IsIdempotent`), whereas `true` satisfies `true ^^ true = false ≠ true`.
- **Restored Assumption & Consequence:** Operational identity requires **self-stabilizing idempotence** ($e \circ e = e$), separating enduring relational roles from transient reversing participations.

### 1.3 Point-Free Closure Constitution & Carrier Boundary

Given any `PointFreeClosure` $(L, \le, \mathrm{cl})$ without atomic elements:
- **Theorem M1.2 (`m1_pointfree_closed_fixed_points`, `[]`):** $\forall x \in L,\; \mathrm{cl}(x) = x \iff \exists y \in L,\; x = \mathrm{cl}(y)$.
- **Concrete 3-Context Witness (`m1_pointfree_concrete_three_context`, `[propext, Quot.sound]`):** Over `Fin 3` ordered by $\le$, `cl3 : 0 ↦ 0, 1 ↦ 2, 2 ↦ 2` is extensive, monotone, and idempotent; contexts `0` and `2` stabilize while unstable `1` (`cl3 1 ≠ 1`) does not.
- **Foundational Boundary (`m1_empty_participation_no_identities`, `[]`):** Over $P = \mathrm{Empty}$, $\neg \exists e,\; \mathrm{IsIdempotent}\, S\, e$. Thus eliminating *first-order primitive objects* in type theory still presupposes an *inhabited relational carrier* $P$ and built-in equality $=$.

---

## 2. M2 — The Organization of Organization (`GRF.OrganizationOfOrganization`)

### 2.1 Endogenous Constraint Transformation vs. Fixed-Rule Recursion

Model a reflexive organizing system as `EndogenousOrg S R O` with probe $p : S \times R \to O$, rule application $\alpha : R \times S \to S$, and endogenous rule reconditioning $\rho : R \times S \to R$, stepping $(s, r) \mapsto (\alpha(r, s), \rho(r, s))$. Compare against `fixedRuleOrg` where $\rho(r, s) := r$.

For the explicit `Fin 4 × Bool` system `recondOrg`:
- When $r = \mathrm{false}$, `probe` measures parity ($s \bmod 2 < 2$) and `applyRule` toggles $0 \leftrightarrow 1$; encountering $s = 1$ reconditions $r \mapsto \mathrm{true}$.
- When $r = \mathrm{true}$, `probe` resolves all $4$ states (`Fin 4`) and `applyRule` drives the $4$-cycle $0 \to 1 \to 2 \to 3 \to 0$.

**Theorem M2.1 (`m2_fixed_rule_bounded_two_classes` & `m2_endogenous_constraint_transformation`, both `[]` — 0 axioms).**
1. Starting from $(0, \mathrm{false})$, `fixedRuleOrg recondOrg` keeps $r = \mathrm{false}$ for every $n \in \mathbb{N}$ (by induction on $n$) and therefore never reaches operative probe class $\ge 2$.
2. Under `recondOrg`, the same initial state endogenously switches $r : \mathrm{false} \to \mathrm{true}$ at step $2$ and visits all four distinct probe classes $\{0, 1, 2, 3\}$ at steps $0, 1, 4, 5$.

### 2.2 Constructive Pigeonhole & Counterexample CE7 (`[propext, Quot.sound]` — zero `Classical.choice`)

- **Refuted Unqualified Claim:** *Endogenous rule-modification inside a finite closed carrier can sustain unbounded novel organizational elaboration.*
- **Constructive Finite Pigeonhole (`constructive_pigeonhole_fin`):** For every $n \in \mathbb{N}$ and $f : \mathrm{Fin}(n+1) \to \mathrm{Fin}\, n$, a constructive decidable scan `findMatchAux` + injective `punchOut` removes `Classical.choice` completely and returns explicit indices $i < j$ with $f(i) = f(j)$.
- **Theorem CE7 (`m2_ce7_finite_closed_endogenous_must_cycle`):** For *any* closed finite carrier `Fin N` (encoding any finite $S \times R$ product of cardinality $N$), *any* deterministic transition `step : Fin N → Fin N`, and *any* initial condition $x_0$, there exist $i < j \le N$ such that $\mathrm{iterStep}(\mathrm{step}, i, x_0) = \mathrm{iterStep}(\mathrm{step}, j, x_0)$ and $\forall d,\; \mathrm{iterStep}(\mathrm{step}, j+d, x_0) = \mathrm{iterStep}(\mathrm{step}, i+d, x_0)$.
- **Open-Carrier Contrast (`m2_open_carrier_unbounded_novelty`, `[propext, Quot.sound]`):** Over unbounded $\mathbb{N}$ (extending `K3.1` / `K4.2`), $\forall i < j,\; i \neq j$ yields strictly non-repeating elaboration. *Philosophical consequence:* genuine endogenous reconditioning escapes predetermined partitions locally, yet strictly unbounded novelty cannot bootstrap inside a closed finite carrier.

---

## 3. M3 — Single-Occurrence Relational Projections (`GRF.WisdomLogosPolarity`)

> **Corrective Scope Note:** This section uses strictly secular mathematical definitions and distinguishes formal predicates from broader philosophical concepts:
> - `Adm(G, c, e)` = provisional 1-step admissibility;
> - `FitProj(G, c, e)` = provisional 1-step continuation-admissibility predicate (a narrow formal analogue only, **not** an exhaustive definition of Wisdom);
> - `ArticDistinguishes(G, e, c₁, c₂)` = provisional 1-step context-discrimination predicate (a narrow formal analogue of consequential distinction, **not** synonymous with Intelligence, Wisdom, or philosophical *Logos*);
> - `OrgCompatible(G, op)` = provisional sequential composition compatibility on $E$ (a narrow formal analogue, **not** an exhaustive definition of Intelligence).

Starting from **one primitive ternary occurrence relation** $G : C \to E \to C \to \mathrm{Prop}$:
- $\mathrm{Adm}_G(c, e) :\equiv \exists c',\; G(c, e, c')$;
- $\mathrm{FitProj}_G(c, e) :\equiv \mathrm{Adm}_G(c, e) \wedge \forall c',\; G(c, e, c') \to \exists e' c'',\; G(c', e', c'')$;
- $\mathrm{ArticDistinguishes}_G(e, c_1, c_2) :\equiv \neg(\mathrm{Adm}_G(c_1, e) \leftrightarrow \mathrm{Adm}_G(c_2, e))$;
- $\mathrm{OrgCompatible}_G(\mathrm{op}) :\equiv \forall e_1 e_2 e_3,\; \mathrm{op}(e_1, e_2) = \mathrm{some}\, e_3 \to \forall c,\; \left(\mathrm{Adm}_G(c, e_3) \leftrightarrow \exists c_1,\; G(c, e_1, c_1) \wedge \mathrm{Adm}_G(c_1, e_2)\right)$.

### 3.1 Degenerate Collapse & Selective Compatibility (`0` axioms)

- **Empty $G := \bot$ (`m3_empty_G_collapses_both_poles`, `[]`):** Zero `FitProj` everywhere and $\neg \mathrm{HasArticulation}(G_0)$.
- **Total Permissive $G := \top$ (`m3_total_G_collapses_articulation`, `[]`):** Every pair vacuously satisfies `FitProj`, yet $\neg \mathrm{HasArticulation}(G_{\mathrm{tot}})$—unconstrained permissiveness annihilates all 1-step context discrimination.
- **Selective Compatibility Necessity (`m3_articulation_requires_selective_G`, `[]`):** $\mathrm{HasArticulation}(G) \to (\neg \forall c e c', \neg G(c,e,c')) \wedge (\neg \forall c e c', G(c,e,c'))$ (proved constructively without Choice).

### 3.2 Counterexample CE8 — Formal Predicate Separation & Non-Reconstruction (`[propext]`)

Define over `Fin 2 × Fin 2 × Fin 2`:
- $G_{\mathrm{id}}(c, e, c') :\equiv (c=0 \wedge e=0 \wedge c'=0) \vee (c=1 \wedge e=1 \wedge c'=1)$,
- $G_{\mathrm{swap}}(c, e, c') :\equiv (c=0 \wedge e=0 \wedge c'=1) \vee (c=1 \wedge e=1 \wedge c'=0)$,
- $\mathrm{opId}(e_1, e_2) := \text{if } e_1 = e_2 \text{ then } \mathrm{some}\, e_1 \text{ else } \mathrm{none}$.

**Theorem CE8 (`m3_ce8_articulation_not_equivalent_to_organization`, `[propext]`):**
1. $\forall c, e,\; \mathrm{Adm}_{G_{\mathrm{id}}}(c, e) \leftrightarrow \mathrm{Adm}_{G_{\mathrm{swap}}}(c, e)$;
2. $\forall e, c_1, c_2,\; \mathrm{ArticDistinguishes}_{G_{\mathrm{id}}}(e, c_1, c_2) \leftrightarrow \mathrm{ArticDistinguishes}_{G_{\mathrm{swap}}}(e, c_1, c_2)$ (identical 1-step discrimination $D_G$);
3. $\forall c, e,\; \mathrm{FitProj}_{G_{\mathrm{id}}}(c, e) \leftrightarrow \mathrm{FitProj}_{G_{\mathrm{swap}}}(c, e)$ (identical 1-step continuation $F_G$);
4. $\neg (\forall c e c',\; G_{\mathrm{id}}(c,e,c') \leftrightarrow G_{\mathrm{swap}}(c,e,c'))$ (`(F_G, D_G)` underdetermines $G$);
5. $\mathrm{OrgCompatible}_{G_{\mathrm{id}}}(\mathrm{opId}) \wedge \neg \mathrm{OrgCompatible}_{G_{\mathrm{swap}}}(\mathrm{opId})$ (at $(0,0)$, $G_{\mathrm{swap}}$ transitions $0 \xrightarrow{0} 1$, from which $e_2 = 0$ is inadmissible; hence 1-step discrimination $D_G$ does not determine sequential `OrgCompatible`).

*Interpretive Boundary:* `CE8` is a formal predicate-separation theorem on finite ternary relations `GenRel`. Joseph never proposed equating intelligence with *Logos* or wisdom, and this mathematical separation does **not** deduce ontological irreducibility.

### 3.3 Additional Predicate Separations (`0` axioms / `[propext]`)

- **Discrimination $\nRightarrow$ Continuation (`m3_articulation_does_not_imply_further_becoming`, `[]`):** Over `Fin 3 × Fin 2`, $G_{\mathrm{cont}} = \{(0,0,0)\}$ and $G_{\mathrm{term}} = \{(0,0,2)\}$ yield identical 1-step discrimination at $e=0$ between contexts $0$ and $1$, yet only $G_{\mathrm{cont}}$ preserves continuation (`FitProj`).
- **Simultaneous Co-Instantiation (`m3_triad_co_instantiated_without_hierarchy`, `[propext]`):** Single relation $G_{\mathrm{id}}$ simultaneously satisfies `FitProj`, `HasArticulation`, and `OrgCompatible` without chronological ordering.

---

## 4. M4 — Foundational Invariance & Logical Stratification (`GRF.FoundationalInvariance`)

### 4.1 Representation Transport vs. Counterexample CE9 vs. Lossy Collapse

- **Pure Transport (`m4_full_triad_transport_invariance`, `[propext]`):** Across ANY `RelIso G₁ G₂` (two-sided bijection on $C$ and $E$ preserving $G$), all four formal predicates—`Adm`, `FitProj`, `ArticDistinguishes` / `HasArticulation`, and `OrgCompatible G₁ op₁ ↔ OrgCompatible G₂ (transportOp iso op₁)`—hold invariantly with **zero metrics, zero probability, zero clocks, and zero `Classical.choice`**.
- **Counterexample CE9 (`m4_ce9_representational_equiv_not_ontological_uniqueness`, `[]`):** Wrappers `StaticIncidence` (timeless relation) and `DynamicTransition` (temporal step) admit exact `rfl` round-trip bijection and identity `RelIso`, proving lossless mathematical isomorphism **cannot resolve which interpretation is ontologically basic**.
- **Lossy Collapse (`m4_lossy_coarse_graining_breaks_articulation`, `[]`):** Projecting $G_{\mathrm{id}}$ onto `Unit` contexts preserves `Adm` while destroying 1-step context discrimination (`¬ HasArticulation`).

### 4.2 Complete Axiom & Assumption Dependence Matrix (`73` Audited Theorems)

Directly extracted from [`lean/axiom_audit.json`](../lean/axiom_audit.json) (`leanprover/lean4:v4.36.0`):

| Tier / Logical Commitment | Audited Theorem Count | Representative Formal Theorems | Eliminated Commitments |
|---|---|---|---|
| **Tier 0: Pure Constructive (`[]`, `0` axioms)** | **45** (`12` in Phase M) | `m1_karoubi_identity_emergence`, `m1_ce6`, `m1_pointfree_closed_fixed_points`, `m1_empty_participation_no_identities`, `m2_fixed_rule_bounded_two_classes`, `m2_endogenous_constraint_transformation`, `m3_empty_G`, `m3_total_G`, `m3_articulation_requires_selective_G`, `m3_articulation_does_not_imply_further_becoming`, `m4_ce9`, `m4_lossy_coarse_graining`, `chsh_local_bound_le_two` | Eliminates `Classical.choice`, LEM, quotients, metrics, probabilities, clocks, primitive objects (in `M1`) |
| **Tier 1: Intuitionistic Choice-Free (`[propext]` or `[propext, Quot.sound]`)** | **25** (`7` in Phase M) | `constructive_pigeonhole_fin`, `m2_ce7_finite_closed_endogenous_must_cycle`, `m2_open_carrier_unbounded_novelty`, `m3_ce8`, `m3_triad_co_instantiated_without_hierarchy`, `m4_full_triad_transport_invariance`, `fiber_factorization_quot`, `l2_strong_partial_congruence_quot`, `theorem_g1_1_z_int_strict_pd`, `open_doubling_tight_log2_bound` | Eliminates `Classical.choice` completely; uses only `propext` (equivalent propositions) or `Quot.sound` (intrinsic quotients / `omega` / `decide`) |
| **Tier 2: Classical Choice (`Classical.choice`)** | **3** (`0` in Phase M!) | `fiber_factorization_surjective` (choosing raw section `Q → X`), `exact_minimal_supports_k1_k2`, `ce1_infinite_enabling_no_minimal_support` | Isolated explicitly; `K1.1` avoids it via intrinsic `Quot (KernelRel q)` |
| **External Stage-2 Mathlib / Open (`kernel_verified: false`)** | **3 items** | `E2.1–E2.2` (convex exposed faces in $\mathbb{R}^5,\mathbb{R}^9$), `C1` ($P_{\text{AQ-IC}}$ KL bound), `H3_open` | Real vector geometry & transcendental logs deferred to Stage-2 `mathlib4` on DGX/CI |
