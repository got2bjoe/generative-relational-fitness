# Generative Relational Fitness
## Open Problems and Future Research Directions

**Joseph Michael Garrity**  
7 December 2026 *(Companion Agenda — Post-Phase W+ Commit `a946efb`; Working Research Agenda, Not Peer-Reviewed)*  
Copyright © 2026 Joseph Michael Garrity. All Rights Reserved.

### Purpose

The completed `Phases A–W+` of the Generative Relational Fitness (GRF) program have established a verified corpus of formal distinctions, constructive Lean 4 theorems, counterexamples (`CE1–CE56`), and exact computational certificates. This companion document to *Wisdom Beyond Substrate* `[R1]` identifies the mathematical, philosophical, and empirical investigations best positioned to turn those achievements into general theorems and independently falsifiable science. It is neither a list of already established results nor a mandatory sequence that must be completed prior to publication.

The governing propositions remain:

> **Wisdom is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.**  
> **Intelligence is the organization of information.**  
> **Information is consequential differentiation.**

These definitions distinguish *fitting* from *organizing* without assuming cognition, biological life, a privileged physical medium, agency, or an ultimate purpose. Where formal proxies such as `IsCoupledInfoOrg` (`W+`) isolate **output-differentiating organization** to exclude inert constant wires, they formalize one tractable regime rather than narrowing the general definition of intelligence: an informational filter or normalizer can genuinely organize incoming differences even when producing a uniform constant output. The central open question is whether relational fitness has a substrate-independent constitutive or explanatory role across scales and mechanisms that is not exhausted by existing accounts of information, organization, and dynamics.

---

### 1. Beyond hardened continuation: necessary invariants and open-ended rule emergence

Phase W+ ([`FormalHardening.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/FormalHardening.lean), `CE53–CE56`) closed four specific formal loopholes exposed during cybernetic review of Phases V–W `[R2]`:

- `IsSIW_Strong` (`CE53`) excludes isolated dead self-loops (`LoopDot`) by requiring a **continuing (viability-closed) core** `Core` containing both selective differentiation (`∃ x₁ x₂ y, Core x₁ ∧ Core x₂ ∧ R x₁ y ∧ ¬ R x₂ y`) and a non-trivial transition (`∃ x y, Core x ∧ Core y ∧ x ≠ y ∧ R x y`), while remaining independently realized across non-isomorphic cyclic (`Cycle3Rel`), stoichiometric (`ChemExch`), branching (`TreeStep`), and staged (`ruleEmergGRF`) systems;
- `TrajectorySustainedInfo` (`CE54`) excludes infinitely branching dying trees (`dyingGRF`) by demanding an actual unending differentiating trajectory rather than depth-wise existential witnesses;
- `IsCoupledInfoOrg` (`CE55`) closes inert zero-coupling wires (`stagnantIntel`) without shrinking general `InfoOrg` or conflating output-differentiating organization with wisdom (`coupledDestIntel` halts at `.sink`);
- `ruleEmergGRF` (`CE56`) proves that irreversible stage transitions can strictly expand admissible participations beyond `TreeStep`'s 3-role cap under a fixed rule.

**Remaining highest-priority foundational problems:**
1. **Sufficient vs. merely necessary characterizations:** Identify whether a single non-trivial family of invariants—or a natural partial order separating recurrence, trajectory differentiation, regenerative organization, and condition expansion—captures relational fitness cleanly without building in hidden cognitive or goal-directed assumptions.
2. **Input-filtering vs. output-differentiating intelligence:** Formalize constant-output informational filters (e.g., canonical equivalence compressors and threshold-gating absorbers) alongside `IsCoupledInfoOrg` under `(C1)/(C2)` compatibility (`CE3`) `[R3]` so the formal suite matches the full breadth of *the organization of information*.
3. **Genuinely open-ended transformation of rules:** Although `ruleEmergGRF` formally demonstrates expanding admissible possibilities (`j < k → Admissible k k ∧ ¬ Admissible j k`), it still follows one deterministic rule over `Nat`. Construct and compare transition or rewriting architectures in which the space of operative rules or boundary constraints itself transforms open-endedly without being pre-encoded in one stationary formula.

**Potential result:** A representation-independent characterization theorem (or impossibility taxonomy) separating fixed-rule continuation, deterministic stage expansion, and genuinely open-ended constraint transformation.

---

### 2. Local-to-global relational obstruction: toward a unifying mathematical theorem

One of the clearest unifying discoveries across the `A–W+` corpus is a recurring **local-to-global relational obstruction**: every local neighborhood or interaction rule is coherent on its own, yet no context-free global state, scalar label, or flat joint assignment exists. Crucially, the corpus already reveals **two distinct mathematical layers** of obstruction that must be distinguished rigorously before attempting any unification:

- **Possibilistic / combinatorial obstructions:**
  - *Grammar arity (`CE37`):* Three-way compatibility (`borromeanTri`, `synergyTri`) fails all `8` binary graphs on `Fin 3` `[R4]`;
  - *Deictic holonomy (`CE40`):* `mobiusFocus` satisfies local invertibility around every edge (`3/3`) yet flips stance globally, admitting `0/8` global assignments `[R4]`;
  - *Catalytic & contextual ambivalence (`CE44`, `CE52`):* Inside `AmbivSys`, `.p` stabilizes `.a` while poisoning `.b` (`0/8` context-free `IsGood` labels), even while substrate-level `IsSIW_Strong` remains invariant `[R5, R6]`.
- **Quantitative / convex-additive obstructions:**
  - *Higher-order observational blindness (`Theorem G2.1`):* For the 4-setting nonlocal witness $P^* \in \mathrm{GW}_1^{\text{sim},(4,4,2)}$ (excluded from $\mathcal{Q}_1^{(4,4,2)}$ via exact integer certificate $Z_{\text{int}}$ `tr = -18 < 0`), **all `16/16` `(3,3,2)` sub-tables admit exact positive rational LHV decompositions** over $\mathcal{L}^{(3,2)}$'s 64 vertices (`v_L = 0.7895 < v_{AQ} = 0.8583 < v_{Q_1} = 0.9611 < 1`), complemented in Phase H (`H3.1`) by $P_5^*$ (`0/100` nonlocal `3×3` sub-tables vs. `12/25` nonlocal `4×4` sub-tables) `[R7, R8]` *(finite mathematical witnesses within the Ghostworld extension hierarchy, not new physical laws)*;
  - *Boolean blindness (`CE15`):* Qualitative Boolean compatibility is provably blind to signed additive No-Restriction deficits (`9 - 10 = -1 < 0`) `[R9]`, proving quantitatively additive obstructions do not reduce to purely possibilistic ones.

**Establishing a general mathematical theorem connecting these manifestations is a prominent future research objective—NOT an accomplished result.** Key open questions include:
- Model relational compatibility across overlapping neighborhoods as a presheaf or incidence hypergraph, and test whether **discrete Čech / sheaf-cohomological obstructions** (extending Abramsky & Brandenburger 2011 `[1]`, building on Vorob'ev 1962 `[2]` and Fine 1982 `[3]`) alongside **hypergraph hitting-cut invariants** (`CE46`) `[R10]` unify possibilistic failures cleanly;
- Precisely characterize the algebraic boundary separating additive convex gluing obstructions (`G2.1`, `CE15`) from purely possibilistic holonomy (`CE40`, `CE44`).

**Potential result:** A unified obstruction theorem (explicitly separating additive convex vs. possibilistic invariants) explaining when local compatibility fails global realization across quantum correlations, multi-agent systems, and relational catalysis.

---

### 3. Stronger substrate independence and cross-scale invariance

Phases W and W+ establish `IsSIW_Strong` independently across four non-isomorphic mathematical systems and prove transport under **bijections**, while Phases U1 and V1 expose sharp scaling divergences across finite synthetic networks (`n = 4..10`) `[R2, R11, R12]`: permissive reversible saturation (`95.5%` at `n = 6` in `GRF-Core`; `100/100` in `V1.1`), dissipative `q = 2` bimolecular Goldilocks sparsity (`13.0%` at `n = 8, p = 0.50` and `30.0%` at `n = 10, p = 0.60`, crashing to `3.0% / 7.3%` at `p = 0.90`; `0/1000` acyclic survivors), and decay-free `CoArticSys` (`Possible ⊃ Coherent ⊃ Differentiated ⊃ GenerativelyFit` yet remaining permissive at `0.935` when `n = 10, p = 0.90` without multi-partner quorum coupling) *(all scoped strictly to finite random-network ensembles rather than natural empirical laws)*. Neither bijection transport nor small-`n` ensembles yet establish when relational fitness survives changes of descriptive scale.

Investigate how `IsSIW_Strong`, `TrajectorySustainedInfo`, and boundary cuts (`CE46`) behave under **non-bijective morphisms**:
- Quotient maps, coarse-grainings, operational bisimulations (`FullBisim` vs. `CE27` 1-step `ObsEquiv`), and cross-scale interfaces (`CE30`);
- Conditions under which a coarse-graining preserves apparent viability while hiding an incompatible continuation (`CE27`, `CE51`), conserved token rivalry (`CE47`), a critical hitting-cut dependency (`CE46`), or insulated downstream harm (`CE33–CE34`);
- Multi-scale invariance tests across catalytic, distributed-computing, and biological interaction models without assuming graph isomorphism.

**Potential result:** Cross-scale transfer and obstruction theorems specifying which non-bijective projections preserve, reflect, or falsify relational fitness.

---

### 4. Constitution of possibilities, relative fundamentality & constructive axiom archaeology

The foundational inquiry asks whether operational distinguishability, roles, boundaries, and admissible participations can be jointly constituted (`V4`, `M1`) `[R10]`.

1. **Breaking complete modal symmetry without circularity:** `CompleteModalInfo` and `GRFSpace` carry identical transition data (`CE51`) `[R13]`. Rather than dismissing that equivalence, investigate discriminating **explanatory, counterfactual, or compositional-sensitivity criteria** capable of deciding between equally expressive descriptions—or proving rigorously where mathematical equivalence leaves priority underdetermined.
2. **Relative fundamentality (`W1`, `W5`) vs. grounding theory:** On `DescendingLayer k x := x ≤ k`, `ConstPrior (DescendingLayer (k + 1)) (DescendingLayer k)` places each broader higher-indexed layer constitutively prior to `k` without an ultimate most-inclusive floor (`∀ k, ¬ AbsPrimary`) `[R13]`. Connect this construction rigorously to non-well-founded metaphysical grounding literature (Fine 2012 `[4]`; Schaffer 2009 `[5]`; Bliss 2013 `[6]`) without conflating extensional predicate inclusion with metaphysical explanation.
3. **Constructive axiom archaeology:** Lean 4's `#print axioms` audit classifies proofs strictly into: (a) **`0` additional logical axioms (`[]`)** beyond Lean 4's core dependent type theory (`137/202` theorems—neither `Classical.choice`, `propext`, nor `Quot.sound`, though theorem hypotheses remain explicit), (b) **intuitionistic choice-free axioms** (`propext` propositional extensionality `(P ↔ Q) → P = Q` and/or `Quot.sound` quotient soundness only—`62` theorems, **using no law of excluded middle**), and (c) **`Classical.choice`** (`3` legacy Phase J–K theorems; **`0` across Phases L–W+**; Lean's classical excluded middle derives from `Classical.choice` together with `propext` and `Quot.sound`) `[R14]`. Systematically mapping which ontological theses hold constructively vs. where `Classical.choice` enters (such as arbitrary preimage selection or infinite non-well-founded minimal supports, `CE1–CE2`) `[R3]` turns proof engineering into rigorous conceptual diagnostics.

**Potential result:** A clean boundary separating representation-invariant structural necessities, choice-free vs. choice-dependent constructions, and non-circular explanatory asymmetries.

---

### 5. Compositional laws and the physics frontier

The earlier quantum-foundational and ordered-monoid phases (`Phases A–H, O–P`) leave concrete open mathematical targets recorded in [`dependency_registry.json`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/dependency_registry.json) `[R7, R8, R9, R14, R15]`:

1. **`H3_open` — Simultaneous Shareability Polytope:** Distinguish **`k` simultaneous copies** (`GW_k^sim`) cleanly from **`m` local measurement settings per party** (`m_crit(k) ≥ k + 2`). In `H3_open` (for **`k = 2` simultaneous copies**), settle whether `GW_2^sim(4,4,2) = L^(4,4,2)` universally across all `175` Zambrini Cruzeiro–Gisin `(4,4,2)` Bell-facet orbit classes `[7]` (beyond the `187` mined facets / `4` Farkas duals checked so far) and resolve whether the threshold staircase reaches **`m_crit(2) ≥ 6` measurement settings** `[R8]`.
2. **Almost-Quantum vs. Information Causality:** Characterize the bidirectional intersection `(AQ \ Q_2) ∩ IC_∞` cleanly beyond the single witness `P_{AQ-IC}` (`C1`) `[R14]`.
3. **Stage-2 Mathlib (`v4.36.0`) Formalization:** Kernel-verify continuous convex-geometry theorems (`E2.1–E2.2`: exposed-face dimension splits `2 ≠ 3` in $\mathbb{R}^5$ and `6 ≠ 5` in $\mathbb{R}^9$) and transcendental `KL`-divergence contraction bounds (`C1`) inside full Mathlib 4 (`v4.36.0`) `[R14]`.
4. **Minimal origins of quantitative & geometric structure:** Beyond Euclidean Jordan local tomography (`r = 2` iff, `P2`) and the 13-model × 7-principle separation of `C-QT_super` (`CE18`) and Spekkens' octahedron (`CE19`) `[R15, 8–12]`, identify what minimal structural postulates (Archimedeanity beyond `CE17`, purification, continuous reversibility) separate physical probability theories from abstract relational fitness.

**Potential result:** Standalone publishable theorems in quantum foundations and convex geometry alongside verified Stage-2 Mathlib modules.

---

### 6. Explanatory advantage and empirical science

The decisive empirical test is whether GRF distinctions yield **independently falsifiable predictions** over competing baselines without defining any GRF metric circularly from the outcome being predicted. Control strictly for network size, density, conserved resources, and initial conditions, using held-out tests and non-scalar partial-order comparisons (`CE45`, `0/9` and `0/8` maps between `Cycle2Rel` and `Cycle3Rel`) `[R5]`:

1. **Metabolic & Catalytic Reaction Networks (BioModels / *E. coli* core stoichiometry):** Test `CE47` (*stoichiometric token rivalry & Petri siphon deadlocks*) against Chemical Organization Theory closures `[13]` and RAF sets `[14]`. Evaluate whether classifying reactions by conserved rivalry and adaptive reconditioning predicts knockout collapse or recovery better than organization size or connectivity.
2. **Ecological & Microbiome Interaction Networks:** Test `CE44` (*contextual ambivalence*) and `CE46` (*dynamic hitting-cut shifts* `preSys ↦ postSys`) `[R5, R10]`. Evaluate whether tracking minimal enabling cuts across environmental shifts predicts community collapse earlier than species richness or transfer-entropy baselines.
3. **Adaptive Multi-Agent Systems & Commons Benchmarks:** Test `CE33–CE34` (*endogenous closure vs. insulated external harm*) `[R5]` and `CE55` (*coupled destructive intelligence*) `[R2]` in multi-agent resource-sharing and tool-use benchmarks to see whether `(C1)` boundary compatibility and trajectory-sustainability diagnostics separate fragile reward-hacking policies from self-sustaining coordination.

An empirical null result showing that GRF adds no predictive power over existing mechanistic models in a domain would be an equally valuable scientific finding.

---

### 7. Epistemological methods and cybernetic verification protocols

Phase T (`CE35–CE41`) `[R4]` investigated how grammatical signatures and conceptual priors affect mathematical problem formulation, while the `W → W+` review cycle (`CE53–CE56`) `[R2]` showed how **independent adversarial multi-agent critique coupled to a formal proof kernel** exposes hidden definitional weaknesses prior to publication.

Two methodological directions merit disciplined continuation:
1. **Signature-comparative discovery:** Use non-standard primitives (event structures, interval/propensity fields, root-modulation algebras) to systematically test whether new invariants emerge, always checking rigorously against known mathematics so rediscoveries are not overstated and formal toy limits are never presented as empirical proof about human languages or LLM cognition.
2. **Second-order cybernetic verification workflows:** Benchmark adversarial human–AI–proof-assistant review loops (independent critique + counterexample construction + `0`-axiom Lean kernel auditing) to develop repeatable reliability standards for foundational research.

---

### 8. Reference Snapshot & Scholarly Prior Art

#### A. Formal Evidence and Repository References

Primary GRF reference snapshot pinned to commit [`a946efb`](https://github.com/got2bjoe/generative-relational-fitness/tree/a946efb) ([CI run `47763715388`](https://github.com/got2bjoe/generative-relational-fitness/actions/runs/47763715388) `4/4` green; `52` clean Lean 4 files, `331` theorems / `886` declarations, `202` audited theorems with `137` at `0` additional axioms `[]`, `62` intuitionistic choice-free, `3` legacy `Classical.choice`, `CE1–CE56`):

- **`[R1]`** Garrity, J. M. (2026). *Wisdom Beyond Substrate* (v2 working synthesis). [`papers/philosophy/wisdom-beyond-substrate.md`](../papers/philosophy/wisdom-beyond-substrate.md).
- **`[R2]`** [`FormalHardening.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/FormalHardening.lean) and [`PHASE_W_REPORT.md`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/docs/PHASE_W_REPORT.md) (`CE53–CE56`).
- **`[R3]`** [`CounterexampleAudit.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/CounterexampleAudit.lean) and [`InformationalOrganization.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/InformationalOrganization.lean) (`CE1–CE5`, `(C1)/(C2)` compatibility).
- **`[R4]`** [`PHASE_T_REPORT.md`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/docs/PHASE_T_REPORT.md) and [`RootModulationAlgebra.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/RootModulationAlgebra.lean) (`CE35–CE41`).
- **`[R5]`** [`DissipativeCatalysis.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/DissipativeCatalysis.lean), [`EndogenousBoundaries.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/EndogenousBoundaries.lean), [`CompositionalCatalysisTheory.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/CompositionalCatalysisTheory.lean), and [`CrossDomainInvariance.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/CrossDomainInvariance.lean) (`CE31–CE34`, `CE44–CE45`, `CE47`).
- **`[R6]`** [`SubstrateIndependentWisdom.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/SubstrateIndependentWisdom.lean), [`WisdomAndInformation.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/WisdomAndInformation.lean), and [`WisdomAndIntelligence.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/WisdomAndIntelligence.lean) (`CE48–CE50`, `CE52`).
- **`[R7]`** [`PHASE_G_REPORT.md`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/docs/PHASE_G_REPORT.md), [`BellAndGhostworldAudit.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/BellAndGhostworldAudit.lean), and [`phase_g_observational_blindness.py`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/experiments/phase_g_observational_blindness.py) (`Theorem G1.1`, `Theorem G2.1`).
- **`[R8]`** [`PHASE_H_REPORT.md`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/docs/PHASE_H_REPORT.md) and [`phase_h_threshold_staircase.py`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/experiments/phase_h_threshold_staircase.py) (`H3.1–H3.2`, `H3_open`).
- **`[R9]`** [`CompositionalExtension.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/CompositionalExtension.lean), [`PhysicalDiscrimination.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/PhysicalDiscrimination.lean), and [`ExplanatoryNecessity.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/ExplanatoryNecessity.lean) (`CE13–CE15`).
- **`[R10]`** [`RelationalDiscernment.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/RelationalDiscernment.lean) (`V4`, `CE46`).
- **`[R11]`** [`PHASE_U_REPORT.md`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/docs/PHASE_U_REPORT.md) (`U1` scaling & Goldilocks ridge).
- **`[R12]`** [`PHASE_V_REPORT.md`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/docs/PHASE_V_REPORT.md) and [`StructuralSelectivity.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/StructuralSelectivity.lean) (`V1` scaling, `CE42`).
- **`[R13]`** [`RelativeFundamentality.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/RelativeFundamentality.lean) and [`ExplanatoryAsymmetry.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/ExplanatoryAsymmetry.lean) (`W1/W5`, `CE51`).
- **`[R14]`** [`THEOREM_AND_COUNTEREXAMPLE_REGISTRY.md`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/docs/THEOREM_AND_COUNTEREXAMPLE_REGISTRY.md), [`COUNTEREXAMPLE_AND_DEPENDENCY_AUDIT.md`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/docs/COUNTEREXAMPLE_AND_DEPENDENCY_AUDIT.md), and [`LEAN4_FORMALIZATION_REPORT.md`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/docs/LEAN4_FORMALIZATION_REPORT.md).
- **`[R15]`** [`QuantitativeConstitution.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/QuantitativeConstitution.lean), [`PrincipleConstitution.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/PrincipleConstitution.lean), and [`AdversarialReconstruction.lean`](https://github.com/got2bjoe/generative-relational-fitness/blob/a946efb/lean/GRF/AdversarialReconstruction.lean) (`CE16–CE19`).

#### B. Scholarly Literature (External References)

These adjacent research programs anchor critical comparison before asserting explanatory novelty:

- **`[1]`** Abramsky, S., & Brandenburger, A. (2011). The sheaf-theoretic structure of non-locality and contextuality. *New Journal of Physics*, 13, 113036. https://doi.org/10.1088/1367-2630/13/11/113036
- **`[2]`** Vorob'ev, N. N. (1962). Consistent families of measures and their extensions. *Theory of Probability and Its Applications*.
- **`[3]`** Fine, A. (1982). Hidden variables, joint probability, and the Bell inequalities. *Physical Review Letters*.
- **`[4]`** Fine, K. (2012). Guide to ground. In F. Correia & B. Schnieder (Eds.), *Metaphysical Grounding: Understanding the Structure of Reality*. Cambridge University Press. https://www.cambridge.org/core/books/abs/metaphysical-grounding/guide-to-ground/3C2135AA04D01F8821602F4667F56C1C
- **`[5]`** Schaffer, J. (2009). On what grounds what. In D. Chalmers, D. Manley, & R. Wasserman (Eds.), *Metametaphysics*. Oxford University Press.
- **`[6]`** Bliss, R. (2013). Viciousness and the structure of reality. *Philosophical Studies*.
- **`[7]`** Zambrini Cruzeiro, E., & Gisin, N. (2019). Complete list of Bell inequalities for 4 inputs and 2 outputs (`175`-orbit `(4,4,2)` classification); Lang, T., Vértesi, T., & Navascués, M. (2014). Closed sets of correlations: answers from the zoo. *Journal of Physics A: Mathematical and Theoretical*.
- **`[8]`** Hardy, L. (2001). Quantum theory from five reasonable axioms. Preprint.
- **`[9]`** Masanes, L., & Müller, M. P. (2011). A derivation of quantum theory from physical requirements. *New Journal of Physics*.
- **`[10]`** Barnum, H., Müller, M. P., & Ududec, C. (2014). Higher-order interference and single-system postulates characterizing quantum theory. *New Journal of Physics*.
- **`[11]`** Chiribella, G., D'Ariano, G. M., & Perinotti, P. (2011). Informational derivation of quantum theory. *Physical Review A*.
- **`[12]`** Spekkens, R. W. (2007). Evidence for the epistemic view of quantum states: A toy theory. *Physical Review A*.
- **`[13]`** Dittrich, P., & Speroni di Fenizio, P. (2007). Chemical organisation theory. *Bulletin of Mathematical Biology*. https://pubmed.ncbi.nlm.nih.gov/17415616/
- **`[14]`** Hordijk, W., & Steel, M. (2014). Autocatalytic sets and biological specificity. https://pubmed.ncbi.nlm.nih.gov/24233808/; Hordijk, W., et al. (2015). Autocatalytic sets and boundaries. https://pmc.ncbi.nlm.nih.gov/articles/PMC4333308/
- **`[15]`** Aubin, J.-P., Bayen, A. M., & Saint-Pierre, P. (2011). *Viability Theory: New Directions*. Springer. https://doi.org/10.1007/978-3-642-16684-6
- **`[16]`** Montévil, M., & Mossio, M. (2015). Biological organisation as closure of constraints. *Journal of Theoretical Biology*, 372, 179–191. https://doi.org/10.1016/j.jtbi.2015.02.029
- **`[17]`** Murata, T. (1989). Petri nets: Properties, analysis and applications. *Proceedings of the IEEE*.
- **`[18]`** Floridi, L. (2011). *The Philosophy of Information*. Oxford University Press; Bateson, G. (1972). *Steps to an Ecology of Mind*. Ballantine Books.
- **`[19]`** Putnam, H. (1967). Psychological predicates. In W. H. Capitan & D. D. Merrill (Eds.), *Art, Mind, and Religion*. University of Pittsburgh Press; Fodor, J. A. (1974). Special sciences (or: The disunity of science as a working hypothesis). *Synthese*, 28, 97–115.

---

### Addendum — Post-Phase C2 Foundational Open Problems *(Proposed Update, Pinned to `aaa7553`)*

*The sections above preserve the Post-Phase W+ (`a946efb`) open-problems snapshot unchanged. Phases X, Y, Z, A2, B2, and C2 (`CE57–CE127`) resolved several scoped constructions while clarifying three additional domain-agnostic frontiers proposed for Cycle-2 continuation (none started or authorized yet; subject to `FOUNDATIONAL_RESEARCH_CHARTER.md` §5):*

1. **Applied wisdom, moral patiency, and contestable evaluator governance *(Proposed Phase D2)*:**
   - Formalize the boundary separating descriptive relational fitness from explicitly supplied normative commitments, moral patiency, agency, vulnerability, intention vs. consequence, accountability, and repair — including independence countermodels where identical descriptive structures carry distinct obligations or where local gains foreclose vulnerable participants.
   - Formalize evaluators as bounded participants inside the system, specifying revision authority, appeal/exit paths, provenance, and anti-self-certifying checks without creating a monolithic normative score.
2. **Nonexclusive internal polarity of derivative substance and counterfactual role attribution *(Proposed Phase E2)*:**
   - Following the `A2`/`B2` results (`CE99`, `CE107`, `CE111–CE120`), investigate whether derivative determinations exhibit a general internal polarity without assuming life/death, good/evil, sign reversal, or binary involution — explicitly allowing the invariant to remain underdetermined.
   - Extend matched-role results to general counterfactual role attribution over reconditionable contexts, showing how identical artifacts can simultaneously enable and impair distinct participants across horizons.
3. **Discovery-layer separations, quotient reflection, individuation, and asymmetric disclosure *(Proposed Phase F2 — prospective cluster to be decomposed by actual question when initiated)*:**
   - **Proxy separation:** Construct explicit countermodels separating relational fitness from majority/constant-output accuracy, raw hub degree, and compression ratio (complementing `CE48`, `CE50`, `CE53–CE55`), and formalize constant-output informational filters alongside `IsCoupledInfoOrg`.
   - **Evidence-sensitive quotient reflection:** Extend the forward relational simulation and coarse-equivalence analysis (`CE27`) to multivalued evidence-sensitive quotients, preserving and reflecting continuations and distinguishing obstruction from missing evidence.
   - **Continuation-indexed process individuation & asymmetric disclosure:** Characterize process identity across ambiguous multi-cause factorizations and changing contexts, and formalize non-symmetric, non-guaranteed reciprocal disclosure between informational organization and relational fitting.
   - **Open-ended rule emergence & atemporal scope:** Maintain the open questions of genuinely open-ended constraint transformation beyond `ruleEmergGRF` and non-extensional rivalry against modal-information / substance accounts, keeping clock-free mathematical representation strictly distinct from physical cosmology.

### Research priorities and publication status

Directions 1–4 directly strengthen the core philosophical and foundational synthesis; Directions 5–6 open standalone mathematical and empirical research streams; Direction 7 sharpens methodology across all of them. Ordering is provisional rather than an obligation to complete all directions before publishing established work.

Publish audited, adequately reviewed results with explicit scope boundaries, preserve this agenda transparently as what remains unestablished, and update priorities whenever new proofs or empirical counterexamples warrant revision.
