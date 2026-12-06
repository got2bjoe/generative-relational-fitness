---
title: "Generative Relational Fitness Before Information"
subtitle: "A Pregeometric, Contextual and Compositional Research Program for Systems Theory and Quantum Foundations"
author: "Joseph Michael Garrity"
date: "6 December 2026 — Research preprint, version 1.0"
abstract: |
  This paper develops the hypothesis that generative relational fitness (GRF)—the contextual fitting by which coherence, consequentiality, differentiation, and generativity are possible—may be explanatorily prior to information, intelligent regulation, and spatiotemporal description. The priority asserted is metaphysical and structural, not chronological. We introduce a pregeometric framework of overlapping observational contexts, locally admissible realizations, gluing conditions, compositional interfaces, and reflexive revision of admissibility. Two distinct obstructions are analyzed: logical failure of global compatibility and probabilistic failure of a global joint distribution. The latter is calculated for a family of nonsignalling Bell–CHSH empirical models using a reproducible linear program. For isotropic visibility v, the contextual fraction is 0 at v ≤ 1/2 and 2v − 1 thereafter; at the quantum Tsirelson point v = 1/√2 it equals √2 − 1 ≈ 0.414214. These are established results from contextuality theory independently reproduced here, not new physical predictions or evidence that wisdom is a physical field. The manuscript's proposed contribution is the explicitly separated ontological conjecture, the compositional and observer-indexed interpretive framework, and a set of falsifiable or refutable formal research directions. No spatial metric, external organizing self, universal beginning, or primordial time coordinate is assumed by the abstract framework; that absence of assumptions does not show physical spacetime to be emergent. The treatment distinguishes representational dimension from spacetime dimension and makes explicit what further results would be required for a quantum-gravitational application.
keywords: "generative relational fitness; process ontology; pregeometry; contextuality; CHSH; contextual fraction; relational systems; second-order cybernetics; information; quantum foundations"
---

# Scope, status and central claim

The motivating definition developed in preceding philosophical work is: **“Wisdom is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.”** It places wisdom neither in a privileged mind nor in a cosmic agent: the proposal identifies primordial wisdom with relational fitness, prior in explanatory dependence to the possibility of identifying information or intelligent organizations. This paper does not use *wisdom* as a laboratory observable or assume that quantum particles think. Its technical term is **generative relational fitness**, or GRF.

The investigation has three distinct levels that must never be collapsed:

1. **Metaphysical hypothesis H:** coherent distinguishability presupposes relational admissibility; what the philosophical project calls primordial wisdom is the most encompassing formulation of that admissibility.
2. **Mathematical model M:** finite local contexts, compatibility data and maps of representations describe which proposed distinctions can be consistently composed. Their specification uses conventional set theory and mathematics without requiring a spacetime metric.
3. **Physical interpretation P:** quantum experiments are consistent with strongly contextual probabilistic descriptions; whether H or M supplies any better explanation or new prediction for physics is presently unresolved.

A theorem about M cannot by itself entail H. Conversely, criticizing H is not a refutation of a valid theorem about M. Calling the framework pregeometric means only **no physical spacetime geometry is a primitive input**, not that it has eliminated all mathematical structure, Hilbert-space dimension, indices, probabilities, or the background choices of an investigator.

The non-chronological proposed ordering is **relational admissibility → distinguishability → possible informational codings → forms of intelligent regulation**. The arrow is explanatory dependence. It does *not* posit a sequence of cosmic eras or that bits are literally fabricated by a temporal force called wisdom. Information theory already requires specified alphabets, experiments, ensembles or channels; the GRF hypothesis asks about the conditions under which such distinguishable possibilities can coherently be posited. This is a question of ontology, not a claim that Shannon's mathematical theory is wrong.

# The contribution relative to existing work

The literature supplies powerful precedents. In quantum theory, the Kochen–Specker tradition, Bell inequalities and the sheaf-theoretic analysis of Abramsky and Brandenburger already show precise constraints on context-independent assignments [1–4]. Abramsky, Barbosa and Mansfield already define and analyze the **contextual fraction**, including its linear-program formulation [5]. The calculations below reproduce this established quantity rather than claiming its invention. Rovelli's relational interpretation addresses observer-relative quantum facts [6]; Oreshkov, Costa and Brukner show how quantum correlations can be studied without fixing a global causal order in advance [7]. Neither work requires calling relational admissibility divine or wise.

In biological systems, Rosen's relational biology and Montévil and Mossio's closure of constraints investigate reciprocal organization without assuming an external designer [8–9]. Fong and Spivak's applied category theory addresses composition through relations and interfaces [10]. Von Foerster's second-order cybernetics foregrounds the conditions of observation [11]. Karen Barad's agential realism explicitly challenges a clean separation between apparatus, knower and known [12]. These are serious predecessors: process and relational ontologies are not new discoveries of the present paper.

The proposed novelty is narrower: a **hierarchy of conceptual dependence** that identifies information and intelligence as derivative descriptions of relational fitness; a unified contrast between logical, probabilistic and recursively revised coherence; and an observer-indexed protocol for claiming cross-domain structural invariance. The paper is not yet an independently established new physics model or an empirically validated metric of cosmic wisdom.

# A pregeometric architecture: contexts before things

## Contexts and local realization

Let $X$ be a finite set of **measurement or description labels**, not a list of independently existing physical substances. Let $\mathcal{C}$ be a cover of $X$ by subsets $C$, each representing a jointly admissible observational context. For each context $C$, define $\mathcal{E}(C)=\prod_{x\in C} O_x$ as the assignments of outcomes to the labels in $C$. One may select a **support family** $S_C\subseteq\mathcal{E}(C)$, or a probability distribution $e_C$ over $\mathcal{E}(C)$.

The support family is the first constrained realization of the idea of *fitting*: an assignment is possible according to a context only if it satisfies its compatibility conditions. This is not yet wisdom in a normative sense, and membership in a set need not be the primordial condition of reality. It is a deliberately modest mathematical analogue of relational admissibility.

On overlaps $C\cap D$, restriction maps $s\mapsto s|_{C\cap D}$ permit comparison. **Possibilistic compatibility** requires the local restrictions not to contradict the declared overlap data. For probabilities, **marginal compatibility** requires $e_C|_{C\cap D}=e_D|_{C\cap D}$. This latter property is often called *no-disturbance* or, in Bell settings, *nonsignalling* under the usual operational assumptions.

A **global section** is an assignment $g\in\mathcal{E}(X)$ with $g|_C\in S_C$ for every $C$. A **global probability model** is a distribution $p$ on $\mathcal{E}(X)$ whose marginals on every context are the observed $e_C$. These are different requirements. A family can possess allowed global assignments but fail to admit any global distribution reproducing its probabilities.

Nothing in these definitions depends on spatial distances, a global time parameter or a cosmic first instant. Nevertheless, $X$ is a finite mathematical index set, the outcome spaces have cardinality and the formalism inherits logical structure. **No spacetime geometry assumed** does not mean **no mathematical dimensions or distinctions employed**.

## Three noninterchangeable aspects of GRF

Define a GRF *profile*, not a sacred universal scalar:

$$\mathrm{GRF}(P\mid\Omega) = (V_P,\; G_P,\; K_P,\; R_P). \tag{1}$$

Here $P$ is a specified relational presentation and $\Omega$ records the observer's choices of labels, accessible contexts, tolerances, continuations and equivalences. $V_P$ records contextual viability (nonempty local feasible sets); $G_P$ records global composability or precisely stated obstructions; $K_P$ records consequential sensitivity to a constraint or intervention; and $R_P$ records the effects of recursively revising the admissibility conditions. None is universally canonically quantified by Equation (1). The point is to prevent four distinct notions from being silently equated.

A presentation may be locally viable while globally inconsistent. It may be globally consistent but consequentially inert under specified probes. It may support many continuations yet lack robustness. Contextuality is not a general measure of wisdom, because an inconsistent logical constraint set can be maximally obstructed without being life-like or generative.

# Proposition I: local coherence need not compose globally

**Proposition 1 (elementary incompatibility obstruction).** There exist three overlapping binary contexts whose locally admissible assignments agree on overlaps, yet which have no global section.

**Construction and proof.** Let $X=\{A,B,C\}$, with binary outcomes $\{+1,-1\}$. Choose contexts $AB$, $BC$ and $AC$. Impose $AB=+1$, $BC=+1$ and $AC=-1$. Every pairwise constraint admits two assignments. The one-variable marginals can be made uniform in all three contexts, so the pairwise contexts do not contradict one another on their single-variable overlaps. But multiplying the first two equalities forces $AC=+1$, contradicting the third. Therefore no global assignment exists. $\square$

This is an old and elementary parity obstruction, not a newly discovered theorem. It demonstrates a useful distinction: **the joint coherence of a relational presentation is not the product of its separate local viabilities**. In particular, countable options or local entropy cannot settle global fitting. It also shows why “all locally meaningful descriptions compose into an objective global catalog” is an additional assumption, not a logical necessity.

**Physical warning.** This three-pair parity example is an abstract contextuality scenario. It is **not** itself a demonstration that three mutually pairwise jointly measurable sharp quantum observables realize those perfect correlations. One cannot turn arbitrary compatibility data into experimental quantum statistics merely by calling it quantum.

# Proposition II: probabilistic contextuality survives full support

The preceding obstruction rules out every global assignment. Quantum Bell violations commonly reveal a subtler kind of incompatibility: each local event has positive probability, so *some* globally compatible assignment exists at the support level, yet **no single nonnegative joint distribution reproduces the observed contextual marginals**.

Consider the Bell–CHSH scenario with Alice's possible settings $x\in\{0,1\}$, Bob's settings $y\in\{0,1\}$ and outcomes $a,b\in\{-1,+1\}$. Let the four measurement contexts be $(A_x,B_y)$. For a visibility $0\le v\le1$, define the isotropic nonsignalling family

$$p_v(a,b\mid x,y) = \tfrac14\big[1+ab(-1)^{xy}v\big]. \tag{2}$$

The single-party marginals are uniformly $1/2$ independent of the other party's setting. Its four correlations are

$$E_{00}=E_{01}=E_{10}=v,\qquad E_{11}=-v. \tag{3}$$

Thus the CHSH expression is

$$S(v)=E_{00}+E_{01}+E_{10}-E_{11}=4v. \tag{4}$$

A single nonnegative distribution over the sixteen deterministic quadruples $(a_0,a_1,b_0,b_1)$ implies $|S|\le 2$ by the usual CHSH inequality [3]. Hence $v>1/2$ forbids a context-independent global joint distribution, even though for $v<1$ every local outcome pair has positive probability.

At $v=1/\sqrt2$, these correlations are quantum-realizable with suitable entangled qubits and measurement settings, giving $S=2\sqrt2$ [13]. At $v=1$ they define a Popescu–Rohrlich-type box with $S=4$, which is nonsignalling but **not quantum-realizable**. The difference matters: a general GRF-compatible contextual probability presentation is not automatically a physically possible quantum system.

## A reproducible linear program

Following the established contextual fraction of Abramsky, Barbosa and Mansfield [5], assign a nonnegative *subdistribution* $w_\lambda$ to each of the sixteen deterministic global assignments $\lambda=(a_0,a_1,b_0,b_1)$. Find the maximum total noncontextual subweight

$$\alpha(e)=\max_{w\ge0}\sum_\lambda w_\lambda, \tag{5}$$

subject to

$$\sum_{\lambda:\lambda|_{xy}=(a,b)}w_\lambda\ \le\ p_v(a,b\mid x,y)\quad\text{for all }x,y,a,b. \tag{6}$$

Define $\mathrm{CF}(e)=1-\alpha(e)$. This quantity belongs to existing quantum-foundations research; here it is employed as a **diagnostic of probabilistic failure of global fitting**, not as a metric of metaphysical wisdom.

For the isotropic family, linear optimization yields the established relation

$$\mathrm{CF}(p_v)=\max(0,2v-1). \tag{7}$$

The calculation was independently reproduced by enumerating sixteen deterministic assignments and sixteen context–outcome inequalities, then solving the linear program using SciPy's HiGHS solver. The resulting values are shown in Table 1 and Figure 1. A complete runnable script is supplied separately with this paper.

| Visibility $v$ | CHSH $S$ | Computed contextual fraction | Classification |
|:--|--:|--:|:--|
| $0$ | $0.000000$ | $0.000000$ | Local, uncorrelated |
| $0.25$ | $1.000000$ | $0.000000$ | Local |
| $0.50$ | $2.000000$ | $0.000000$ | CHSH boundary |
| $1/\sqrt2$ | $2.828427$ | $0.414214$ | Quantum Tsirelson point |
| $0.80$ | $3.200000$ | $0.600000$ | Nonsignalling, postquantum |
| $1.00$ | $4.000000$ | $1.000000$ | PR-box extremum, postquantum |

*Table 1. Numerical verification. Values are ideal theoretical models, not observations. The v = 0.80 point exceeds the quantum bound in this isotropic family.*

*Figure 1 (numerical data in `experiments/contextual_fraction_results.json`; generated by `experiments/contextual_fraction.py`).*

The conceptual lesson is precise: **locally coherent probabilities and indistinguishable one-party marginals do not imply a globally decomposable probability model**. In information-theoretic terms, the family already specifies meaningful probability distributions; its contextual obstruction concerns the possibility of amalgamating them into a single joint representation. It does not establish that GRF numerically precedes Shannon entropy, nor that contextuality is a source of consciousness or divinity.

# A second-order operation: changing the conditions of admissibility

If GRF is not to become a static coherence score, the constraints themselves must be open to contextual revision. Let $P$ be a relational presentation and $\Delta$ a declared revision protocol. Formally,

$$\mathcal{R}_\Delta:(P,\Omega)\longmapsto(P',\Omega'), \tag{8}$$

where $P'$ can change contexts, domains, permissible couplings or compatibility rules, and $\Omega'$ may change what an investigator is able to observe or treat as equivalent. This is **second-order** because the conditions that make particular descriptions admissible are themselves subject to description and revision. Unlike a transition map on particles moving through time, Equation (8) need not be interpreted as a physical instant following another physical instant. It is a map between presentations.

A trivial but instructive construction begins with the inconsistent parity triangle of Proposition 1. If an observational protocol changes its third constraint from $AC=-1$ to $AC=+1$, global assignments reappear. But simply relaxing a contradictory requirement is not automatically wise, biologically adaptive or physically realizable. A principled revision would need an independent account of when an alteration is admissible, what it preserves, and which consequences it changes. Otherwise any failed model could be “rescued” by changing its rules arbitrarily.

We therefore distinguish **coherence recovery**, **unconstrained permissiveness**, **contextually justified adaptation**, and **recursive generativity**. A serious continuation of the theory must use explicit costs or admissibility conditions on $\mathcal{R}_\Delta$. It may also study fixed points, cycles and nonconvergent sequences of presentations; none of those mathematical constructions proves the primordial existence of a time parameter.

# Structural invariance across domains

The broader hypothesis is that relational patterns recur isomorphically across animal collectives, biological constraint closure, music, cognition and perhaps physical interactions. Mathematical language makes this a stronger and more demanding claim than “these examples look alike.”

A comparison must specify a **relational signature** $\Sigma$ (such as compatible overlap restriction, admissible coupling and consequential perturbation), representations $P_1$ and $P_2$ of that signature, and a structure-preserving map $F:P_1\to P_2$. A full isomorphism requires an invertible map preserving and reflecting the declared relations. A homomorphism or functor may preserve selected operations while losing information. Those cases should not be advertised as isomorphic.

For finite contexts one can test whether $F$ commutes with restrictions:

$$F_{C\cap D}(s|_{C\cap D})=F_C(s)|_{F(C\cap D)}. \tag{9}$$

The right side requires well-defined maps on labels and outcomes; otherwise the expression is only suggestive notation. A candidate universal GRF invariant would need to be unchanged, or transform by a specified rule, under these maps. Merely assigning both an ecosystem and a musical score a generic graph does not suffice; generic graphs can encode essentially anything.

A productive research direction is therefore to study **which aspects of coherent composition are representation-independent and which depend on the observer's chosen distinctions**. The answer may be a family of conditional invariants rather than one cosmic number.

# Pregeometry and the meaning of 'before'

The formal framework is compatible with asking whether space and time are derived rather than primitive. Its labels have no assigned spatial coordinates, no metric $d(x,y)$ and no absolute time $t$. Locality refers to *compatibility contexts*, not physical closeness. The order of explanation is not a chronological story:

$$\text{admissibility of relations}\ \Rightarrow\ \text{coherent distinctions}\ \Rightarrow\ \text{representable information}\ \Rightarrow\ \text{possible regulation}. \tag{10}$$

But the implication arrows in (10) express a **metaphysical proposal**, not proven mathematical entailments. To turn it into a physical emergence theory, we would have to define a rigorous coarse-graining operation from nongeometric relational data to experimentally adequate geometry; show how metric, causal and dimensional structure arise; and recover quantum and relativistic laws in suitable limits. We have not done so here.

The paper therefore refuses two opposite overstatements. It is not true that mathematics *must* begin with classical space and time. It is also not true that writing down a graph or contextual probability model *explains* spacetime, because graph vertices, measurement settings and Hilbert-space dimensions remain mathematical primitives of the chosen representation. Likewise an absence of a first temporal index in the axioms is not a demonstration of a beginningless universe.

Rovelli's relational quantum mechanics [6] and work on indefinite causal order [7] show that quantum foundations can be examined in relational or non-fixed-order frameworks without adopting independent classical properties and universal temporal order. They are intellectually relevant, but they do not establish the wisdom hypothesis. Quantum theory also does not imply that every distinction lacks physical meaning, nor that all observer-dependent descriptions are equally adequate.

# Quantum consequences: what could a genuine extension predict?

The CHSH example yields an important **compatibility test**, not a new prediction. If GRF is to contribute more than a new vocabulary, an extended model must constrain which contextual presentations are physically admissible. Presently Equation (2) permits $0\le v\le1$, including postquantum values forbidden by quantum mechanics. Thus our bare framework is *strictly too permissive* to reproduce known quantum physics.

A nontrivial quantum-foundational extension would need, at minimum:

- A principle that derives or justifies the quantum set of correlations, rather than merely the larger nonsignalling set; preferably a reason for the Tsirelson bound $2\sqrt2$ in CHSH.
- A mathematically specified composition law that respects the operational distinctions between compatible measurements and incompatible ones.
- A demonstration that the new principle is not simply the Hilbert-space axioms or an existing information-theoretic principle renamed as GRF.
- At least one discriminating consequence, mathematical no-go result, or nontrivial reconstruction of an existing quantum theorem.
- Clear treatment of measurement choice, locality assumptions, and what qualifies as an observation; no appeal to a conscious observer is required.

For emergent spacetime, separate requirements include a controlled notion of geometry from relational structure, an explanation of dimensionality in a limit, dynamical or causal consistency, and contact with established physical observations. These are substantial open problems. Their difficulty is not evidence against process ontology, but claiming them solved would be an error.

# Why GRF is not information, complexity or intelligence

**Information.** Shannon entropy $H(X)=-\sum_x p(x)\log p(x)$ quantifies uncertainty relative to a specified random variable and distribution. A local observation can have high entropy even in a globally inconsistent family. GRF focuses on the compatibility relations that render a collection of contextual distinctions jointly meaningful or obstruct its joint realization. This is not a proof that entropy logically presupposes a particular GRF measure; it is a proposal that some relational presuppositions of probabilistic description demand ontological analysis.

**Complexity.** A presentation can have many states but no globally coherent realization. Conversely, a very small constraint presentation can have a precise and important relational structure. Therefore raw state counts, connectivity and algorithmic description length are not substitutes for compatible consequential coupling.

**Intelligence.** Adaptive regulation typically involves updating a state, policy or model relative to constraints and goals. GRF is intended to characterize what makes coherent regulation possible, not a special intelligence that must exist prior to organisms. The strong philosophical claim that wisdom is primordial must therefore be distinguished from any operational result about intelligent systems.

**Agency and divinity.** Neither the presence of contextuality nor the existence of a relational compatibility profile entails a purpose, deity, moral virtue or consciousness. The separate philosophical hypothesis identifies primordial wisdom with divinity understood nonsupernaturally. That identification is not an output of the Bell inequalities and should not be presented as quantum evidence for God.

# Objections, limitations and possible failures

**1. Is “fitness” too vague?** Yes unless attached to declared compatibility predicates, admissible continuations and explicitly chosen perturbations. The paper supplies a profile, not a validated global score.

**2. Is the theory circular?** If GRF is defined as “what makes coherence possible,” then coherence might simply be renamed. Its research value depends on formal discriminations between local viability, gluing, consequentiality and revision—and eventually on comparative explanatory success.

**3. Does mathematical representation always reify?** It can, if labels are mistaken for independent substances. But sets and local assignment tables are representations of distinctions; their use need not commit us to an ultimate ontology of separable objects.

**4. Is “prior to information” false because the theory uses probabilities?** The *model* uses probabilistic information. The claim of priority concerns what makes any differentiated probability model intelligible. That metaphysical claim is not proved by the model; the levels must remain separate.

**5. Is quantum contextuality already explained?** Several rigorous mathematical analyses exist. The contextual-fraction calculation is replication of existing theory. Our proposed contribution is synthesis and an ontological research question, not discovery of Bell nonlocality.

**6. Does no spacetime metric imply dimensionlessness?** No. The CHSH model has finite outcome spaces and qubit realizations use Hilbert spaces of definite mathematical dimension. Mathematical dimension, spacetime dimension and a physically realized spatial metric are distinct.

**7. Does contextual incompatibility mean wisdom failed?** No. An obstructed presentation is a mathematical feature of specified overlapping contexts, not a verdict on primordial wisdom. Equating contextuality with a divine score would be a category mistake.

**8. Can any framework be saved by revising its constraints?** Yes unless revisions are independently regulated. Future GRF work must constrain second-order revisions to avoid vacuity.

**9. Is isomorphism universal?** Not established. Cross-domain resemblance is insufficient. An invariant must name the structures preserved, and counterexamples are welcome.

**10. Does a nongeometric axiomatization prove spacetime emergence?** No. It shows a framework can be *presented without presupposing a physical metric*. An emergence theorem and empirical adequacy would require far more.

# Research program and discriminating milestones

**Milestone A — Algebraic coherence.** Classify contextual presentations by overlap gluing obstruction, viability and the preservation of admissibility under composition. Show which proposed GRF properties are invariant under exact relabeling or categorical equivalence and which are not.

**Milestone B — Consequential generativity.** Specify an independently justified family of allowed continuations and revisions. Compare cases with matched entropy, complexity or local support but different coherent continuation profiles. Establish whether GRF predicts anything unavailable from standard constraint and contextuality measures.

**Milestone C — Quantum reconstruction.** Identify additional principles that reduce the nonsignalling set to quantum-admissible correlations, ideally without inserting Hilbert-space structure ad hoc. If this cannot be done, honestly delimit GRF as a philosophical interpretation of existing physical mathematics.

**Milestone D — Emergent geometry.** Only after A–C, explore relational coarse-graining that yields a metric or causal structure with predictive consistency. Avoid claims about the origin of the universe before such a derivation exists.

**Milestone E — Cross-domain structural tests.** Pre-register relational signatures and compare explicitly modeled biological, ecological, musical and regulatory cases. Report failed isomorphisms, partial homomorphisms and the consequences of observer-defined boundary changes.

# Conclusion

The core hypothesis is not that information is false, intelligence unreal, or quantum physics secretly proves divinity. It is that **relational fitting may be more primordial, in explanatory terms, than the distinguished informational and intelligent phenomena it permits us to describe**. The mathematical results establish a strict distinction between local compatibility and global composability, while the Bell–CHSH exercise demonstrates probabilistic noncomposability without invoking fundamental space, time or a cosmic observer. These are rigorous examples of what relational analysis can explain and of what it cannot yet explain.

The term *wisdom* remains a deliberate ontological proposal. Its proper use depends on not collapsing primordial wisdom into a physical scalar, an independent organizing self, or the outcome of a cosmic project. The present formal research program is strongest when it makes this distinction transparent, admits existing mathematical ancestry, and states what further derivations would be necessary for a contribution to quantum foundations or emergent spacetime.

# Reproducibility and author disclosure

**Software.** The accompanying `experiments/contextual_fraction.py` uses Python, NumPy and SciPy `linprog` with HiGHS. It enumerates all sixteen deterministic global assignments, builds the sixteen CHSH context–outcome constraints, and solves the contextual-fraction linear program at six visibility values. The submitted data file records the computed values. The computation is deterministic up to floating-point tolerance and does not simulate a physical laboratory experiment.

**Authorship and AI use.** Joseph Michael Garrity supplied the motivating conceptual thesis, intellectual direction, sustained critique of reification and explanatory priority, and supervision of the research development. OpenAI ChatGPT assisted substantially with literature discovery, synthesis, mathematical model design, numerical implementation, and drafting. The named human author must independently review all claims, mathematical derivations, citations, disclosure requirements and authorial responsibilities before any journal submission. AI assistance is not listed as a human coauthor.

**Status.** Independently peer review pending. The manuscript is a theoretical and computational preprint. It makes no claim to have discovered a new physical constant, explained quantum gravity, or demonstrated that wisdom is a measured quantum observable.

# References

[1] Kochen, S., and Specker, E. P. (1967; journal volume dated 1968). “The Problem of Hidden Variables in Quantum Mechanics.” *Journal of Mathematics and Mechanics* 17(1), 59–87. https://doi.org/10.1512/iumj.1968.17.17004

[2] Abramsky, S., and Brandenburger, A. (2011). “The Sheaf-Theoretic Structure of Non-Locality and Contextuality.” *New Journal of Physics* 13, 113036. https://doi.org/10.1088/1367-2630/13/11/113036

[3] Clauser, J. F., Horne, M. A., Shimony, A., and Holt, R. A. (1969). “Proposed Experiment to Test Local Hidden-Variable Theories.” *Physical Review Letters* 23, 880–884. https://doi.org/10.1103/PhysRevLett.23.880

[4] Spekkens, R. W. (2005). “Contextuality for preparations, transformations, and unsharp measurements.” *Physical Review A* 71, 052108. https://doi.org/10.1103/PhysRevA.71.052108

[5] Abramsky, S., Barbosa, R. S., and Mansfield, S. (2017). “Contextual Fraction as a Measure of Contextuality.” *Physical Review Letters* 119, 050504. https://doi.org/10.1103/PhysRevLett.119.050504

[6] Rovelli, C. (1996). “Relational Quantum Mechanics.” *International Journal of Theoretical Physics* 35, 1637–1678. https://arxiv.org/abs/quant-ph/9609002

[7] Oreshkov, O., Costa, F., and Brukner, Č. (2012). “Quantum Correlations with No Causal Order.” *Nature Communications* 3, 1092. https://doi.org/10.1038/ncomms2076

[8] Rosen, R. (1991). *Life Itself: A Comprehensive Inquiry into the Nature, Origin, and Fabrication of Life.* Columbia University Press. https://cup.columbia.edu/book/life-itself/9780231075657/

[9] Montévil, M., and Mossio, M. (2015). “Biological Organisation as Closure of Constraints.” *Journal of Theoretical Biology* 372, 179–191. https://doi.org/10.1016/j.jtbi.2015.02.029

[10] Fong, B., and Spivak, D. I. (2019). *An Invitation to Applied Category Theory: Seven Sketches in Compositionality.* Cambridge University Press. https://arxiv.org/abs/1803.05316

[11] von Foerster, H. (1981). *Observing Systems.* Intersystems Publications.

[12] Barad, K. (2007). *Meeting the Universe Halfway: Quantum Physics and the Entanglement of Matter and Meaning.* Duke University Press. https://www.dukeupress.edu/meeting-the-universe-halfway

[13] Cirel'son, B. S. (1980). “Quantum Generalizations of Bell's Inequality.” *Letters in Mathematical Physics* 4, 93–100. https://doi.org/10.1007/BF00417500

[14] Shannon, C. E. (1948). “A Mathematical Theory of Communication.” *Bell System Technical Journal* 27, 379–423 and 623–656. https://doi.org/10.1002/j.1538-7305.1948.tb01338.x

[15] Popescu, S., and Rohrlich, D. (1994). “Quantum Nonlocality as an Axiom.” *Foundations of Physics* 24, 379–385. https://doi.org/10.1007/BF02058098
