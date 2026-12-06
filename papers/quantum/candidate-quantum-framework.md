---
title: "Can Generative Relational Fitness Ground Quantum Correlations?"
subtitle: "A Candidate Pregeometric Research Framework, a Gram-Compatibility Benchmark, and the Boundary Between Metaphysics and Quantum Theory"
author: "Joseph Michael Garrity"
date: "6 December 2026 — Working paper, version 0.1; not peer reviewed"
abstract: |
  Can a proposed principle of generative relational fitness (GRF), understood as contextual admissibility prior in explanatory dependence to representable information, contribute to a reconstruction of quantum theory? This working paper develops an explicit candidate framework rather than presenting an established new physical theory. It begins from contextual descriptions, restriction maps, coherence obstructions, compositional interfaces and recursive revision, none of which assumes physical spatial distances or a global physical time coordinate. It then examines the decisive selection problem: nonsignalling contextual descriptions allow correlations beyond quantum mechanics, so a viable GRF-based quantum reconstruction must restrict admissibility without merely renaming the standard Hilbert-space axioms. A positive-semidefinite Gram-compatibility benchmark is constructed for bipartite binary correlators. A self-contained derivation gives the Bell–CHSH bound 2 sqrt(2); explicit real vectors attain the bound and rule out the nonsignalling Popescu–Rohrlich correlator. These mathematical results are established and are independently reproduced in accompanying code. We specify three levels of claims—metaphysical, formal and physical—propose candidate principles for further development, give disconfirming tests and compare existing reconstruction programs. The main outcome is a tightly scoped research direction, not a derivation of quantum mechanics, a demonstration of emergent spacetime, or evidence that wisdom is a physical field.
keywords: "generative relational fitness; quantum foundations; contextuality; pregeometry; Tsirelson bound; Gram matrix; relational ontology; generalized probabilistic theories; second-order systems; philosophy of physics"
---

# 1. Introduction: can primordial wisdom become a physical research principle?

The guiding philosophical formulation is: **“Wisdom is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.”** In the associated metaphysical proposal, *primordial wisdom* is not intelligence in a cosmic mind, morally approved behavior, or a substance named wisdom. The term proposes the inseparable relational admissibility through which coherent differentiations become possible. **Generative relational fitness** (GRF) is the deliberately narrower technical name for asking what mathematical, compositional and physical restrictions might express that proposal.

A theory of quantum physics is not created simply by noticing that quantum mechanics is contextual, probabilistic, and relational. Existing physics already describes these properties mathematically. A candidate theory must specify a state or preparation framework, admissible transformations, observable probabilities, composition, dynamics, and the circumstances in which familiar predictions hold. A *new* physical theory must eventually add an independently motivated derivation, a novel prediction or a demonstrable explanatory advantage. This paper does not claim to have completed that task.

The present contribution is instead to formulate a sharp boundary question: **what physically warranted constraint separates quantum-admissible relational descriptions from other internally consistent nonsignalling descriptions?** We use the Bell–CHSH setting because the problem is simple enough to compute, sufficiently foundational to be meaningful, and unforgiving of loose analogies. The distinction between classical correlations, quantum correlations, and stronger nonsignalling correlations is a benchmark that a purported quantum reconstruction must meet [1–5].

The project is motivated by an explanatory proposal: coherent distinguishability might depend on relational conditions more fundamental than the informational encodings and intelligent systems that subsequently describe those conditions. This is not a claim of chronological precedence. It does not assert that information theory is false, that physics has measured wisdom, or that quantum mechanics proves a divine ontology.

# 2. Three claims that must not be conflated

**H — Ontological proposal.** Relational admissibility is explanatorily prior to differentiated descriptions. Wisdom, understood primordially, names this fitness; no independent objects, cosmic supervisor, or prior time axis are required as a metaphysical foundation.

**F — Formal program.** A family of contexts, outcome assignments, restriction maps and constraints can be studied without postulating physical distance or a global physical clock. Its internal composition can fail even if all local contexts are nonempty.

**Q — Physical ambition.** One seeks extra, independently justified principles that distinguish the actual quantum correlation set and eventually recover the rest of quantum theory. At present, H and F do **not** imply Q.

An important philosophical discipline follows: a mathematical model employs labels, sets, numbers, and sometimes vector spaces. Those are tools for representing distinctions. The absence of a background *physical* metric is not the absence of mathematical dimensionality or all prior representational choices. Nor does assuming no global time prove that time physically emerges from GRF.

# 3. Established work and the novelty boundary

Quantum foundations already possesses extensive non-substantialist or operationally relational mathematics. Bell's analysis established a constraint on locally causal hidden-variable explanations [1]; the Kochen–Specker tradition and its generalized contextuality developments analyze the limitations of noncontextual assignments [2, 3]. Abramsky and Brandenburger showed how local observational contexts and global compatibility can be expressed sheaf-theoretically [4]. These are direct predecessors, not consequences newly derived from GRF.

Several reconstructions go substantially further than this paper. Chiribella, D'Ariano and Perinotti derive finite-dimensional quantum theory under explicit operational/informational postulates including purification [6]. Pawłowski and colleagues' information causality principle constrains superquantum correlations, and related proposed selection principles have been extensively studied [7]. The Navascués–Pironio–Acín (NPA) semidefinite hierarchy provides powerful quantum-correlation tests [8]. Cabello explores reconstruction of quantum correlations using structural assumptions [9]. The almost-quantum correlation set demonstrates the danger of claiming that a single natural-sounding principle uniquely recovers all quantum behavior [10].

Sorkin's quantum-measure framework explores alternatives to ordinary probability that can be presented through event histories, and offers a different route toward foundational questions [11]. Rovelli's relational interpretation addresses quantum events and observer-dependence without endorsing this paper's metaphysical claims [12]. Spekkens emphasizes that contextuality can be defined operationally and cannot simply be equated to a philosophical denial of all ontic structure [3].

**What is distinctive here is proposed, not certified:** interpreting *admissibility before information* as a hypothesis; treating the observer's choice of presentation as part of the GRF profile; and designing an explicit hierarchy of candidate admissibility principles whose ability or failure to reproduce quantum predictions can be tested. The Gram benchmark and the CHSH theorem below are already known mathematics.

# 4. A context-first starting structure

Let $X$ be a set of operational labels. A family $\mathcal C$ of subsets $C\subseteq X$ indicates which labels can be considered jointly in a specified observational arrangement. Each label $x$ has an outcome set $O_x$. The assignments possible in context $C$ are elements of $\mathcal E(C)=\prod_{x\in C}O_x$. A support family $S_C\subseteq\mathcal E(C)$ records locally admissible assignments; an empirical model $e_C$ assigns probabilities to assignments for each $C$.

Where contexts overlap, a restriction $s\mapsto s|_{C\cap D}$ enables consistency comparisons. In the probabilistic case, compatibility requires agreement of marginal probabilities on overlaps. In Bell-type scenarios, operational independence assumptions yield the familiar nonsignalling equalities. A *global section* is an assignment on all of $X$ that restricts to an allowed local assignment in every context. A *global distribution* is a nonnegative joint distribution on all labels that reproduces the contextual probabilities.

These are separate notions. Coherent local supports can lack any global section; fully supported local probabilities can lack a global distribution reproducing the marginals. This contextual framework comes from existing work [4]. Our terminological suggestion is to call a presentation's *GRF profile* a **structured assessment**, rather than a single mystical numerical score: local viability; global compositional compatibility; consequential sensitivity to interventions; the availability of continuations; and the consequences of changing the observational description.

In particular, large entropy, large state count, stability, or noncontextuality **alone** is not wisdom or relational fitness. Relational consequences and the criteria used to evaluate them must be specified.

# 5. Minimal GRF principles and their limits

The following are **candidate research principles**, not theorems established by the philosophy:

**P0 — No fixed physical background as a primitive.** The mathematical presentation may begin with contexts and compatibility without assuming a spatial distance function or globally ordered physical time. This is a choice of representation, not a claim that spacetime has been derived.

**P1 — Contextual local admissibility.** Each licensed observational context has explicitly defined local outcomes and compatibility relations. Nothing licenses a universal context-independent catalog by default.

**P2 — Overlap coherence.** Where observable arrangements share operational labels, their descriptions must agree on appropriate restrictions or marginals. In Bell settings this yields nonsignalling under the specified operational assumptions, but it is not a derivation of relativity.

**P3 — Compositional accountability.** The product or interface of two admissible descriptions must include constraints linking them; viability of each component does not imply viability of their joint presentation.

**P4 — Reflexive recontextualization.** A choice of contexts, admissibility thresholds and observational resolution is itself representable as a change of presentation. Agreement across presentations, when claimed, needs explicit mappings preserving specified relationships.

**P5 — Proposed positive-type enrichment.** In a chosen binary bipartite correlator sector, one may require that the correlation table admit a *single common* positive-semidefinite Gram completion by normalized real vectors. This is a strong mathematical restriction motivated by established quantum-correlation theory, **not** a consequence yet derived from P0–P4.

There is no general theorem here that P0–P5 uniquely select quantum theory. In particular, a Gram condition on binary correlators does not supply the Born rule, arbitrary measurements, tensor-product structure, dynamics, field theory, gravity, or the full physical meaning of measurement.

# 6. Why local coherence alone fails: a parity obstruction

Take three binary labels $A,B,C$ and contexts $AB,BC,AC$. Allow pairs satisfying $AB=+1$ and $BC=+1$, but require $AC=-1$. Every pair context is viable. Uniform distributions on the two allowed pairs give matching one-variable marginals on overlaps. Yet any single global assignment satisfying the first two conditions must have $AC=+1$, contradicting the third. Therefore no global section exists. This is a standard parity-type obstruction [4].

It follows that 'locally coherent' cannot be equated with 'globally realizable.' But this elementary logical result does not itself characterize *quantum* contextuality. An arbitrary abstract triangle of pair contexts should not be asserted to be a realizable experiment involving three pairwise commuting projective quantum observables. Quantum realization places additional constraints upon contextual scenarios.

# 7. The Bell–CHSH selection problem

Consider Alice's binary measurement choices $x\in\{0,1\}$ and Bob's choices $y\in\{0,1\}$; their observed outcomes satisfy $a,b\in\{-1,+1\}$. For visibility $0\le v\le1$, define

$$p_v(a,b\mid x,y)=\frac14\left[1+ab(-1)^{xy}v\right]. \qquad (1)$$

These are valid probabilities with uniform one-site marginals and therefore satisfy nonsignalling. Their correlators are $E_{00}=E_{01}=E_{10}=v$ and $E_{11}=-v$. Define

$$S=E_{00}+E_{01}+E_{10}-E_{11}=4v. \qquad (2)$$

Classical local hidden-variable models obey $|S|\le2$ [1]. Quantum theory permits $|S|\le2\sqrt2$, with equality attainable by a suitable entangled state and measurements. General nonsignalling models permit $|S|\le4$, attained at $v=1$ by the Popescu–Rohrlich (PR) box. The PR box is mathematically consistent with nonsignalling but is not a quantum realization [5, 7].

This immediately yields a **no-free-lunch result for our framework**: P0–P4 as stated do not select quantum correlations, because equation (1) at $v=1$ meets contextual local validity and nonsignalling yet exceeds the quantum bound. Any quantum reconstruction based on GRF must add a nontrivial, physically motivated restriction.

# 8. A positive-semidefinite benchmark

For the binary *correlator-only* CHSH scenario, consider real unit vectors $u_0,u_1,v_0,v_1$ in a common Euclidean inner-product space with

$$E_{xy}=u_x\cdot v_y. \qquad (3)$$

Their matrix of pairwise inner products $G_{ij}=w_i\cdot w_j$, with $w=(u_0,u_1,v_0,v_1)$, is positive semidefinite and has $G_{ii}=1$. Conversely, any real symmetric positive-semidefinite matrix with unit diagonal is a Gram matrix of unit vectors. The requirement that all four cross-correlations share a **single** Gram completion makes them jointly constrained. For this correlator-only setting the resulting elliptope description matches the quantum correlator characterization known from Tsirelson's work; it does not characterize arbitrary biased-marginal behaviors or full quantum instruments [5, 8, 13].

## Proposition 1. Gram compatibility implies the CHSH quantum bound

**Statement.** If four binary correlators admit a common normalized real Gram representation as in equation (3), then

$$\left|E_{00}+E_{01}+E_{10}-E_{11}\right|\le2\sqrt2. \qquad (4)$$

**Proof.** Write $S=u_0\cdot(v_0+v_1)+u_1\cdot(v_0-v_1)$. Cauchy–Schwarz and unit normalization give $|S|\le\|v_0+v_1\|+\|v_0-v_1\|$. Put $c=v_0\cdot v_1\in[-1,1]$. Then the right-hand side equals $\sqrt{2+2c}+\sqrt{2-2c}$, whose square is $4+4\sqrt{1-c^2}\le8$. Thus $|S|\le2\sqrt2$. $\square$

This is an elementary reformulation of an **established quantum bound**, not a new theorem. Crucially, the proof does not invoke a distance between physical laboratories or a global time coordinate. It **does** invoke a Euclidean inner-product geometry in the *representing vector space*: removing physical spacetime does not remove all geometry.

## Proposition 2. Tightness, and why the PR box fails

Choose $u_0=(1,0)$, $u_1=(0,1)$, $v_0=(1,1)/\sqrt2$, and $v_1=(1,-1)/\sqrt2$. Then $E=(1,1,1,-1)/\sqrt2$ and $S=2\sqrt2$. Therefore the bound is tight. The PR correlators $E=(1,1,1,-1)$ yield $S=4$, hence admit no common normalized Gram representation of this type. $\square$

An even more direct argument rules out the PR assignment: $u_0\cdot v_0=u_0\cdot v_1=u_1\cdot v_0=1$ forces the corresponding unit vectors to coincide, making $u_1\cdot v_1=1$, not $-1$.

The result gives a good mathematical *benchmark* for a future GRF principle: the candidate should supply a reason for a joint positive-type constraint, rather than declaring by fiat that only quantum-allowed correlations count as fit.

# 9. Reproducible computational check

The accompanying Python script builds a normalized Gram representation for the isotropic CHSH correlators whenever $0\le v\le1/\sqrt2$. Set $u_0=e_1$, $u_1=e_2$, and

$$v_0=(v,v,\sqrt{1-2v^2},0),\quad v_1=(v,-v,0,\sqrt{1-2v^2}). \qquad (5)$$

For the values shown, all four vectors have norm one, and the resulting Gram matrix is positive semidefinite. Numerical evaluation checks the cross-correlations and CHSH values to machine precision.

| Model | Visibility $v$ | CHSH $S$ | Common Gram completion under (5)? |
|:--|--:|--:|:--|
| White-noise correlations | 0 | 0 | Yes |
| Classical CHSH boundary | 0.5 | 2 | Yes |
| Quantum Tsirelson example | $1/\sqrt2$ | $2\sqrt2\approx2.828427$ | Yes |
| Nonsignalling PR box | 1 | 4 | No |

The program reproduces **established numerical and mathematical results**. It supplies neither experimental data nor a new physical prediction. In particular, the $v=0.5$ entry lies on one CHSH facet of the local polytope; it should not be interpreted as a characterization of all classical correlations.

# 10. Three possible routes toward a genuine GRF quantum theory

**Route A: derive positivity from composition.** Find a condition stated solely in terms of relational compatibility, counterfactual compositional consistency and stability under extensions that requires an appropriate positive semidefinite kernel. This would be meaningful only if the condition were not covertly equivalent to assuming Hilbert space, a positive kernel, or the quantum bound at the outset. A proof should clearly identify its independent axioms and discuss countermodels.

**Route B: derive the full quantum probability calculus.** Even if one could obtain the correlator elliptope, one would need a theory of preparations, effects and transformations, a reason for the Born rule, treatment of incompatible measurements, a tensor/compositional structure, and a full account of arbitrary multipartite correlations. Existing generalized probabilistic theories and operational reconstructions provide stringent comparisons [6, 8, 10]. A derivation should show which assumptions are weaker, stronger or different from theirs.

**Route C: connect to spacetime only after quantum behavior is recovered.** A pregeometric context model does not imply gravity, Lorentzian geometry or a physical clock. A serious spacetime-emergence program would require a specified procedure generating effective locality, causality and metric structure, plus a demonstration of agreement with already tested physics. The distinction between *mathematical dimension*, *operational context*, *physical spacetime*, and *metaphysical primacy* must be maintained throughout.

In all three routes, a second-order feature can be made explicit: observational contexts are not viewed as ontologically innocent. An allowed change of observational resolution or experimental instrument should be represented by a map between presentations, and claims of invariance require proving that the relevant quantities or relations are preserved under that map. Such observer-indexing is conceptually central to GRF but is not by itself new to quantum foundations.

# 11. Research tests and possible falsification

A substantial research program needs clear failures as well as potential successes.

**Test 1 (overbreadth).** If a supposed GRF axiom admits a PR box or an almost-quantum correlation already excluded from actual quantum theory, the axiom cannot be the complete selection principle. *Almost quantum* is particularly challenging because many apparently attractive constraints are insufficient [10].

**Test 2 (circularity).** If the proposed principle states or silently assumes a Gram representation, then reproducing the CHSH bound is an application of existing theory, not a derivation of it from primordial wisdom.

**Test 3 (underbreadth).** If the principle excludes operational quantum correlations that experiments and standard theory permit, it is inconsistent with quantum physics.

**Test 4 (composition and higher scenarios).** A rule that succeeds in CHSH but fails for three parties, sequential measurements, nonbinary outcomes or transformations cannot yet serve as a universal reconstruction.

**Test 5 (operational advantage).** If the GRF framework is merely a renaming of existing contextuality formalisms and makes no additional derivation, classification, simplification or testable prediction, its value remains philosophical or pedagogical rather than a new quantum theory.

**Test 6 (emergence claims).** A model that contains no spacetime metric as an input but never derives an effective physical geometry has *not* demonstrated spacetime emergence.

# 12. Relation to information, intelligence, wisdom and divinity

The project distinguishes four different explanatory terms. **Relational admissibility** asks which distinctions and compositions are coherently possible. **Information** describes codable distinctions within specified ensembles and operations. **Intelligence** describes contextually organized regulation of such distinctions. **Primordial wisdom**, in the source philosophy, is the proposed significance of generative relational fitting beyond any single individuated mind. None of this changes the established mathematical meaning of Shannon entropy or its successful physical applications.

The word *divinity* belongs to the companion spiritual-metaphysical argument, not to equation (4). One may propose that primordial wisdom and divinity name the same ultimate relational reality without claiming that a Bell experiment measures divinity. The metaphysical thesis can motivate technical research, but no physics conclusion here establishes or refutes it. The *no fixed self* and *no primordial cosmic beginning* claims function here as philosophical constraints on interpretation, not as experimentally verified deductions.

A conceptual danger is substituting the word *wisdom* for any occurrence of correlation, viable composition or complexity. The proposed idea is deeper than that substitution, but it needs a genuinely discriminating formal principle before it can be imported as a new physical explanatory variable.

# 13. Publication architecture: one research program, separate papers

The present study belongs to a related sequence but is **not a replacement** for the earlier works. Each manuscript answers a different question. A collection landing page should use one stable research-program title, consistent author identity, explicit version numbers and cross-references. Substantively different papers merit distinct records and identifiers; corrections to the *same* paper merit new versions of its existing record.

| Paper | Distinct research task | Role in sequence |
|:--|:--|:--|
| *Primal Metaphysics* | What relational priority means philosophically | Foundational philosophical framework |
| *Wisdom as Relational Fitness* | Defining primordial wisdom | Core philosophical definition |
| *The Divine as Primordial Wisdom* | Giving divine language a nonsupernatural metaphysical referent | Philosophy of religion/spirituality |
| *The Spirit Is Not a Thing* | Reflexive spirituality and the critique of reified experience | Companion spiritual essay |
| *Wisdom as Generative Relational Fitness* | Systems-theory formal profile | Technical systems paper I |
| *Generative Relational Fitness Before Information* | Contextual pregeometry and CHSH contextuality | Technical systems paper II |
| **This working paper** | Quantum-correlation selection and Gram-compatibility benchmark | Candidate quantum-foundations paper III |

The earlier science-oriented *Primal Metaphysics* draft is best treated as a superseded **draft**, not circulated as a separate peer-reviewed-ready article in parallel with the philosophically corrected version. The word *superseded* here indicates an author's revision choice, not that the philosophical work falsifies existing science.

For preprints, Zenodo provides separate version-specific DOIs and a concept DOI linking versions of one record [14]. Thus **paper II and paper III should not be uploaded as versions of one another**: they make different contributions. A genuine v2 correction to paper III could receive a new version DOI on the same record. For philosophy-oriented documents, PhilArchive is another potential venue, subject to moderation [15]. For future serious physics submissions, arXiv subject moderation and endorsement requirements matter [16]; the journal *Quantum* currently requires a quant-ph arXiv preprint and explicit disclosure of AI assistance, and has a high acceptance threshold [17]. The current paper is a **research proposal with reproduced benchmarks**, not an article presently at that threshold.

An umbrella page on the author's website can list the paper sequence, abstracts, DOIs and status labels: *working draft*, *public preprint*, *submitted*, *peer reviewed*, *revised* or *withdrawn*. A DOI is a persistent identifier, not peer review. Before depositing anything, reconcile overlap, audit every bibliographic reference, and check intended journals' current preprint and AI-use policies.

# 14. Limitations and conclusion

This manuscript formulates a possible route from GRF-inspired relational contextuality toward quantum foundations, but it does **not** contain new empirical findings or a derivation of quantum theory. Its positive mathematical result is the familiar Gram/CHSH bound and its tightness; its negative result is equally important: bare contextual admissibility and nonsignalling do not explain the actual quantum boundary. Gram positivity supplies a useful benchmark only insofar as some more primitive and independently stated relational axiom can eventually justify it.

The project’s central metaphysical premise remains: **what becomes representable as information may depend on relational conditions of coherent distinguishability, rather than information being the ultimate self-standing substance of reality.** That proposition can organize a research agenda while leaving existing information theory and physics intact. The next genuine advance would be a principled derivation of a substantive quantum restriction from independently motivated GRF axioms, tested beyond CHSH. Until then, this is an explicitly bounded candidate framework—a mathematically grounded invitation to research, not an announcement of a newly discovered law of the universe.

# References

1. Bell, J. S. (1964). On the Einstein Podolsky Rosen paradox. *Physics Physique Fizika*, 1, 195–200. DOI: https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195
2. Kochen, S., & Specker, E. P. (1967). The problem of hidden variables in quantum mechanics. *Journal of Mathematics and Mechanics*, 17, 59–87. DOI: https://doi.org/10.1512/iumj.1968.17.17004
3. Spekkens, R. W. (2005). Contextuality for preparations, transformations, and unsharp measurements. *Physical Review A*, 71, 052108. DOI: https://doi.org/10.1103/PhysRevA.71.052108
4. Abramsky, S., & Brandenburger, A. (2011). The sheaf-theoretic structure of non-locality and contextuality. *New Journal of Physics*, 13, 113036. DOI: https://doi.org/10.1088/1367-2630/13/11/113036
5. Tsirelson, B. S. (1980). Quantum generalizations of Bell’s inequality. *Letters in Mathematical Physics*, 4, 93–100. DOI: https://doi.org/10.1007/BF00417500
6. Chiribella, G., D'Ariano, G. M., & Perinotti, P. (2011). Informational derivation of quantum theory. *Physical Review A*, 84, 012311. DOI: https://doi.org/10.1103/PhysRevA.84.012311
7. Pawłowski, M., Paterek, T., Kaszlikowski, D., Scarani, V., Winter, A., & Żukowski, M. (2009). Information causality as a physical principle. *Nature*, 461, 1101–1104. DOI: https://doi.org/10.1038/nature08400
8. Navascués, M., Pironio, S., & Acín, A. (2008). A convergent hierarchy of semidefinite programs characterizing the set of quantum correlations. *New Journal of Physics*, 10, 073013. DOI: https://doi.org/10.1088/1367-2630/10/7/073013
9. Cabello, A. (2019). Quantum correlations from simple assumptions. *Physical Review A*, 100, 032120. DOI: https://doi.org/10.1103/PhysRevA.100.032120
10. Navascués, M., Guryanova, Y., Hoban, M. J., & Acín, A. (2015). Almost quantum correlations. *Nature Communications*, 6, 6288. DOI: https://doi.org/10.1038/ncomms7288
11. Sorkin, R. D. (1994). Quantum mechanics as quantum measure theory. *Modern Physics Letters A*, 9, 3119–3127. DOI: https://doi.org/10.1142/S021773239400294X
12. Rovelli, C. (1996). Relational quantum mechanics. *International Journal of Theoretical Physics*, 35, 1637–1678. DOI: https://doi.org/10.1007/BF02302261
13. Tsirelson, B. S. (1993). Some results and problems on quantum Bell-type inequalities. *Hadronic Journal Supplement*, 8, 329–345. (Citation to background account; see also reference 5.)
14. Zenodo. (2026 access). FAQ: Versioning. https://zenodo.org/help/versioning
15. PhilArchive. (2026 access). Submitting material. https://philarchive.org/help/submit.html
16. arXiv. (2026 access). Endorsement and moderation documentation. https://info.arxiv.org/help/endorsement.html
17. *Quantum*. (2026 access). Instructions for authors and editorial policies. https://quantum-journal.org/instructions/authors/

# Author contributions and AI assistance

Joseph Michael Garrity conceived and directed the overarching Primal Metaphysics and generative relational fitness research project, supplied the central metaphysical hypotheses and distinctions, and supervised its development. OpenAI's ChatGPT assisted in research discovery, mathematical framing, reconstruction of established CHSH/Gram results, computational scripting, literature comparison and substantial manuscript drafting. The mathematical bounds discussed here are previously established results and should not be attributed to either contributor as newly discovered theorems. The named human author is responsible for independently reviewing citations, mathematical claims and final wording before public scholarly submission. No artificial-intelligence system is designated as an author. This is a research draft and has not been peer reviewed.
