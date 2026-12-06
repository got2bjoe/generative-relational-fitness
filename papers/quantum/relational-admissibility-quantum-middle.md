# RELATIONAL ADMISSIBILITY AND THE QUANTUM MIDDLE

## Why neither unrestricted extension nor classical gluing can reconstruct quantum correlations

**Joseph Michael Garrity**  
Independent Scholar  
**Research manuscript · 6 December 2026 · Version 0.1 · Not peer reviewed**

*Conceptual development and supervision: Joseph Michael Garrity. Literature research, mathematical exposition, computational implementation, and substantial drafting: OpenAI ChatGPT, under human direction. The named author assumes responsibility for checking and approving any public or journal submission.*

## Abstract

Generative relational fitness (GRF) proposes that coherent, consequential, generative relational admissibility may be explanatorily prior to representable information, intelligence, spacetime, and identifiable substances. A central physical ambition is to explain why quantum correlations occupy a restricted region between classically local correlations and the more permissive nonsignalling set. This paper evaluates a necessary first step: can generic consistency under contextual extension select the quantum region? We define three different operations frequently conflated under the term *extension*: adjoining statistically independent contexts, imposing a global assignment of counterfactual outcomes, and requiring positive-type relational representation. We establish a two-sided obstruction. Every nonsignalling behavior admits arbitrarily many independent ancillary extensions, including the superquantum Popescu–Rohrlich (PR) box; conversely, a joint probability distribution over all four CHSH counterfactual observables forces the classical bound |S| ≤ 2 and excludes valid quantum violations. A unit-vector Gram representation supplies an intermediate bound |S| ≤ 2√2, but its positivity is an additional substantive axiom, not a consequence of generic context consistency. Exact finite computations reproduce the analytic examples. We formulate a sharper GRF research target: derive physically selective positive compatibility from an independent, representation-invariant compositional principle, rather than assuming Hilbert-space structure or renaming existing quantum inequalities. These elementary results are not claimed as new quantum physics; their value here is as an explicitly scoped, reproducible diagnostic of the proposed foundational program.

**Keywords:** relational admissibility; quantum foundations; nonsignalling boxes; contextuality; Tsirelson bound; second-order cybernetics; compositionality; generative relational fitness; pregeometry.

## 1. Research question and epistemic boundary

The originating definition is: “Wisdom is the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming.” In its systems-theoretical interpretation, GRF denotes the compatibility and potential consequential generativity of relational configurations. *Primordial* is used in the order of explanation, not to assert an earlier event in time. The hypothesis is that relations of admissibility can be primary relative to information-bearing distinctions and to spacetime descriptions. It is not asserted that a set, graph, probability distribution, or matrix *is* the primordial reality: these are finite formal representations selected by investigators.

A physical theory must not merely redescribe quantum correlations. It must either derive an established quantum constraint from independently motivated postulates or predict a reproducible difference from established physics. This paper addresses a narrower prerequisite: whether an intuitive axiom of “coherent extension under all additional contexts” has the needed discriminatory strength. It turns out that the phrase is radically ambiguous. Some extensions are too easy to satisfy; other gluing requirements exclude the quantum phenomena we mean to reconstruct. An intermediate positivity condition recovers the famous quantum bound, but deriving that condition remains the unsolved step.

The paper's propositions are intended as transparent consequences of known nonsignalling and Bell-model structures. **They are not presented as previously unknown theorems.** Distinctive value, if any, must come from how these obstructions constrain the GRF research program and from a future independently justified axiom.

## 2. Prior frameworks and the novelty threshold

Bell's analysis [1] and the CHSH inequality [2] delimit local hidden-variable explanations of correlations. Popescu and Rohrlich [3] show why nonsignalling alone does not identify the quantum correlation set. Barrett [4] places such superquantum behaviors in generalized probabilistic theories, including coherent compositional scenarios. Abramsky and Brandenburger [5] articulate contextuality as obstruction to global sections. Navascués, Pironio, and Acín [6,7] establish semidefinite outer approximations using positive moment matrices. Quantum reconstructions by Chiribella, D'Ariano, and Perinotti [8] demonstrate how significant quantum structure can be recovered from operational postulates. These are genuine antecedents, and GRF gains no originality by simply rebranding them.

A defensible new result would require, at minimum, (i) axioms stated without smuggling in Hilbert-space positivity, (ii) a nontrivial theorem identifying the allowed correlation set or a strict subset, (iii) verified examples and counterexamples, and (iv) explicit distinction from the established reconstruction and contextuality literature. The present work makes a preliminary diagnostic contribution only.

## 3. Finite operational scenario, without physical geometry

Consider the standard bipartite binary CHSH experiment. Input labels x,y ∈ {0,1} indicate two alternative measurement settings per wing; output labels a,b ∈ {0,1} indicate observed binary outcomes. An operational behavior consists of sixteen conditional probabilities P(a,b|x,y) ≥ 0 with Σ_ab P(a,b|x,y)=1. No distance, coordinate chart, or background time metric appears in this *operational table*. This absence does **not** prove that physical space and time are emergent; the experimental interpretation and the availability of distinct parties remain assumptions of the model.

**Nonsignalling:** Σ_b P(a,b|x,0)=Σ_b P(a,b|x,1) for all x,a, and symmetrically Σ_a P(a,b|0,y)=Σ_a P(a,b|1,y) for all y,b. Define E_xy = Σ_ab (-1)^(a+b) P(a,b|x,y), and S = E_00 + E_01 + E_10 − E_11.

A local classical behavior admits P(a,b|x,y)=Σ_λ q(λ) P_A(a|x,λ)P_B(b|y,λ). Quantum behaviors admit a state ρ and local measurement effects such that P(a,b|x,y)=Tr[ρ(M_a|x ⊗ N_b|y)]. General nonsignalling behaviors satisfy the above marginal equations without necessarily having either representation. The sets satisfy L ⊊ Q ⊊ NS in the standard finite Bell scenario, though their detailed geometry is richer than one Bell inequality.

## 4. Why 'extension' needs three separate definitions

**E1 — Independent-ancilla extension.** Given P(a,b|x,y), adjoin a new independently sampled variable c with a freely selected setting z and a conditional distribution R(c|z). Define P⁺(a,b,c|x,y,z)=P(a,b|x,y)R(c|z). The original behavior is recovered by summing over c. Repeating E1 appends any finite number of independent contexts. No simultaneous counterfactual values are asserted.

**E2 — Global-assignment gluing.** Demand a joint probability q(A₀,A₁,B₀,B₁) over outcomes for every choice of settings—even the incompatible choices never jointly implemented—whose (A_x,B_y) marginals match P(a,b|x,y). This is the probabilistic global-section requirement characterizing the classical local description in the CHSH setting [5,9]. It is much stronger than nonsignalling.

**E3 — Positive-type representation.** Demand unit vectors u₀,u₁,v₀,v₁ in a real inner-product space such that E_xy = ⟨u_x,v_y⟩. Equivalently, the partially specified 4×4 Gram matrix, with unit diagonal and cross-block E, has a positive-semidefinite completion. This condition is sufficiently strong to impose the Tsirelson CHSH bound for correlators. It is **not** a full characterization of quantum probabilities for arbitrary multipartite, biased-marginal, or sequential scenarios. The positivity is itself an axiom requiring explanation.

These three meanings cannot be conflated. The first asks about freely added independent relational surroundings. The second demands a universal counterfactual joint description. The third asks for a specific geometry of compatible correlation descriptions. Only the third has the desired intermediate strength in this restricted correlator example.

## 5. Proposition I: independent extension does not select quantum correlations

**Proposition 1 (Ancillary-extension insufficiency).** Let P be any finite nonsignalling behavior. For any finite collection of independent ancillary behaviors R₁,…,R_n, the product P ⊗ R₁ ⊗ … ⊗ R_n is normalized and nonsignalling across the original behavior and every independent ancillary system, and marginalization retrieves P. Consequently, the requirement “admits arbitrarily many independent nonsignalling ancillary extensions” does not distinguish Q from NS.

**Proof.** Define P^(n)(a,b,c₁,…,c_n|x,y,z₁,…,z_n)=P(a,b|x,y)∏ᵢRᵢ(cᵢ|zᵢ). Nonnegativity follows from nonnegative factors. Normalization follows because each factor sums to one over its own outcomes. Marginalization over every cᵢ leaves P; marginalization over a or b inherits the corresponding nonsignalling identities of P. An ancillary marginal is independent of x and y because its factor Rᵢ is, and changes to any other ancillary setting affect only a factor summed to one. Thus the extension preserves nonsignalling. As the construction works for every nonsignalling P, including nonquantum P, E1 cannot identify Q. □

**Scope restriction.** The conclusion does not say that every nonsignalling behavior admits *arbitrary overlapping or shareable extensions*. In particular, demanding a common source to be consistently shared by multiple observers is a much stronger condition. Conflating free independent extension with symmetric shareability would invalidate the proof. Proposition 1 concerns exactly the E1 operation defined above.

## 6. The PR-box counterexample

Define P_PR(a,b|x,y)=1/2 if a ⊕ b=xy and 0 otherwise, with ⊕ denoting binary XOR. Every single-party marginal is uniform and independent of the other input, so this behavior is nonsignalling. The correlators are E_00=E_01=E_10=1 and E_11=−1, giving S=4. This is the established superquantum PR-box example [3].

By Proposition 1, P_PR admits every finite E1 independent-context extension. Yet |S|=4 exceeds the quantum bound 2√2. Therefore **a GRF proposal based solely on extension in the E1 sense is empirically underselective**: it admits a known nonquantum operational behavior. Requiring that “the universe can always permit another context” is insufficient to reconstruct quantum theory.

Introduce isotropic noise by P_v = vP_PR + (1−v)U for 0≤v≤1, with U(a,b|x,y)=1/4. Then E_00=E_01=E_10=v and E_11=−v, so S=4v. Every P_v remains nonsignalling and E1-extendible. Quantum theory forbids the family when v>1/√2, while the boundary v=1/√2 is realized by a quantum correlation in this symmetric CHSH family. This supplies a continuous diagnostic, not merely one extreme point.

## 7. Proposition II: global gluing selects too little

**Proposition 2 (Classical gluing bound).** If the CHSH pairwise marginals arise from a common joint probability q(A₀,A₁,B₀,B₁) with A_x,B_y∈{−1,+1}, then |S|≤2.

**Proof.** For each deterministic assignment, let s=A₀(B₀+B₁)+A₁(B₀−B₁). Since B₀,B₁ are ±1, exactly one of B₀+B₁ and B₀−B₁ is nonzero, and that nonzero term equals ±2. Thus |s|=2. Taking an average with respect to q gives |E_q[s]|≤E_q[|s|]=2. The expectation equals the CHSH combination S. □

Quantum experiments admit behaviors with |S|>2. Therefore **a GRF principle that insists on one common classical assignment across all incompatible observations is empirically overrestrictive**. It recovers the classical worldview rather than quantum theory. This is an important warning for a relational ontology: “all contexts must agree on one full inventory of objects and properties” is exactly the kind of global reification that the hypothesis meant to avoid.

The proof does not establish metaphysical claims about the existence or nonexistence of unobserved properties. It specifies what a particular probabilistic *global-assignment representation* would force.

## 8. Proposition III: positive Gram compatibility gives the intermediate bound

**Proposition 3 (Unit-vector correlation bound).** If E_xy = ⟨u_x,v_y⟩ for four real unit vectors, then |S|≤2√2.

**Proof.** By a possible overall sign flip take S≥0. Write S=⟨u₀,v₀+v₁⟩+⟨u₁,v₀−v₁⟩. Cauchy–Schwarz implies S≤‖v₀+v₁‖+‖v₀−v₁‖. Let A=‖v₀+v₁‖ and B=‖v₀−v₁‖. The parallelogram identity gives A²+B²=2‖v₀‖²+2‖v₁‖²=4. A+B≤√[2(A²+B²)]=2√2. □

Equality is achieved by choosing u₀=(1,0), u₁=(0,1), v₀=(1,1)/√2, v₁=(1,−1)/√2. The resulting correlator pattern is E=(1,1,1,−1)/√2. Its Gram matrix is positive semidefinite by construction. The PR box cannot admit a corresponding completion: E_00=E_01=1 forces v₀=v₁=u₀, while E_10=1 forces u₁=v₀ and E_11=−1 forces u₁=−v₁, a contradiction.

**Interpretation and limitation.** Gram positivity provides a mathematically substantive middle criterion for binary correlators. But it is neither a novel derivation of Tsirelson's bound nor a universal replacement for the NPA moment hierarchy. If a purported GRF theory simply *defines* relational fitness as the existence of this Gram completion, it has moved the explanatory burden into an imported positivity assumption. The physics remains to be derived.

## 9. Computational verification

The accompanying Python script enumerates every binary input/output configuration of P_v for v∈{0, 0.5, 1/√2, 0.8, 1}. It checks normalization, both nonsignalling marginals, preservation by a uniform independent ancillary bit, and the CHSH value. All checked algebraic residuals vanish to numerical precision. The corresponding CHSH values are 0, 2, 2√2, 3.2, and 4. A separately constructed Gram matrix at v=1/√2 has eigenvalues 0,0,2,2, up to floating-point roundoff, and the prescribed cross-correlations. This confirms the displayed finite calculations; it is not a substitute for the proofs or an independent quantum-physics discovery.

| Visibility v | CHSH S | Nonsignalling | E1 extension | Above quantum CHSH limit? |
|---|---:|---|---|---|
| 0 | 0 | Yes | Yes | No |
| 0.5 | 2 | Yes | Yes | No |
| 1/√2 ≈ 0.7071 | 2√2 ≈ 2.8284 | Yes | Yes | No |
| 0.8 | 3.2 | Yes | Yes | Yes |
| 1 | 4 | Yes | Yes | Yes |

Source and machine-readable data are provided as *experiments/quantum_middle_verify.py* and *experiments/quantum_middle_results.json*. No independent laboratory observations were collected.

## 10. A sharpened GRF research program

The preceding propositions isolate a three-way dilemma. Independent extension E1 is too weak: it keeps PR correlations. Global counterfactual gluing E2 is too strong: it discards quantum Bell violations. Positive-type compatibility E3 has a promising intermediate bound but does not follow from either E1 or E2. The next worthwhile challenge is therefore to define a fourth notion, **generative structural extension (E4)**, with precise intrinsic operations that yield genuinely quantum restrictions without presupposing their conventional representation.

A candidate E4 might be framed in terms of a family of operational contexts, a compositional product, permitted refinements, effects, and a nonnegative pairing on abstract relational histories. However, if the definition silently demands a positive-semidefinite matrix on the relevant words, it may simply restate the NPA machinery. Independent motivation must come from explicit structural principles, such as a proposed reciprocity law or compositional positivity requirement whose physical meaning and logical independence can be defended. A theorem showing that those principles uniquely recover a subset of quantum behaviors would be a substantive result.

**Research question A — Independence.** Can the principle be formulated without mentioning Hilbert spaces, quantum states, Born probabilities, or inner-product positivity? If not, it remains a reformulation.

**Research question B — Selection.** Does it exclude P_PR and every P_v for v>1/√2 while retaining the quantum boundary case? Passing a single CHSH test is necessary, not sufficient.

**Research question C — Coverage.** Does it work beyond unbiased bipartite correlators, including biased marginals, multiple settings, sequential procedures, and multipartite contexts? Does it handle entanglement, noncommuting observables, and transformations rather than static correlation tables alone?

**Research question D — Non-classicality.** Does it retain quantum contextuality and Bell violations, rather than inadvertently imposing a global value assignment?

**Research question E — Physical content.** Can it recover Born probabilities, tensor-product composition, and measurement-update rules—or derive testable deviations? What would distinguish it from known generalized probabilistic or operational reconstruction programs?

**Research question F — Pregeometry.** A coordinate-free operational model does not establish emergent space and time. What additional relational structure would generate an effective metric, temporal orientation, and the observed relativistic and quantum field-theoretic behavior? This is a separate, major research problem.

## 11. Against reifying the formalism

The central metaphysical hypothesis does not identify primordial wisdom with a matrix, probability table, graph, observer, or quantum state. A formal model necessarily selects observables, contexts, variables, and descriptions. In a second-order account, those selections themselves become subjects of analysis; observer participation is neither a magical cause nor a license to ignore empirical constraints. A physically useful GRF theory must be robust under well-defined changes of representation and state explicitly which aspects of the model are observable, conventional, or conjectural.

It would also be a category error to infer, from mathematical contextuality alone, that “God is quantum,” or that the divine has been proved. The spiritual identification of divinity with primordial wisdom is a separate metaphysical thesis. Mathematical physics can assess a proposed operational consequence, not the full content of that identification.

## 12. Peer-review readiness, authorship, and proposed release

The manuscript offers three elementary, fully specified mathematical propositions and reproducible examples, together with a diagnostic of why an intuitive GRF axiom cannot distinguish classical, quantum, and broader nonsignalling structures. These propositions reflect known mathematical structure; a claim of priority would be inappropriate. The candidate E4 is a research agenda, **not a theorem**. This paper is suitable for open critical circulation as a *working note* or *research-program paper*, but it is **not yet a strong quantum-foundations journal submission claiming a novel physical result**.

Before sending to a specialist journal: have an independent mathematician check the formal scope and proofs; refine the foundational primitive; compare it with generalized probabilistic theories, contextuality sheaves, and NPA more systematically; and ideally prove a new separation or reconstruction theorem. The original wisdom and systems papers should retain their own records; this document is a distinct, narrower continuation, not a superseding version. Report any AI-assisted drafting in compliance with the target publication's policy.

## 13. Conclusion

An intelligible pre-spatiotemporal relational ontology cannot obtain quantum physics from the general assertion that relationships must fit coherently. *How* they must fit is the entire mathematical question. The same nonsignalling PR correlations satisfy every freely adjoined independent-context extension and yet violate the quantum CHSH boundary. Conversely, demanding one simultaneous global inventory of all outcomes collapses permissible correlations to the classical bound. Positive-type Gram compatibility selects the correct intermediate CHSH ceiling but represents an imported additional structure, not a derivation of it. The next nontrivial task is to articulate a generative compositional principle that justifies such selectivity independently and survives beyond the CHSH example. This narrows the GRF program toward falsifiable mathematics while preserving the philosophical distinction between primordial relational possibility and the observer-dependent forms in which it is represented.

## References

[1] Bell, J. S. (1964). On the Einstein Podolsky Rosen paradox. *Physics Physique Fizika, 1*, 195–200. https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195

[2] Clauser, J. F., Horne, M. A., Shimony, A., & Holt, R. A. (1969). Proposed experiment to test local hidden-variable theories. *Physical Review Letters, 23*, 880–884. https://doi.org/10.1103/PhysRevLett.23.880

[3] Popescu, S., & Rohrlich, D. (1994). Quantum nonlocality as an axiom. *Foundations of Physics, 24*, 379–385. https://doi.org/10.1007/BF02058098

[4] Barrett, J. (2007). Information processing in generalized probabilistic theories. *Physical Review A, 75*, 032304. https://doi.org/10.1103/PhysRevA.75.032304

[5] Abramsky, S., & Brandenburger, A. (2011). The sheaf-theoretic structure of non-locality and contextuality. *New Journal of Physics, 13*, 113036. https://doi.org/10.1088/1367-2630/13/11/113036

[6] Navascués, M., Pironio, S., & Acín, A. (2007). Bounding the set of quantum correlations. *Physical Review Letters, 98*, 010401. https://doi.org/10.1103/PhysRevLett.98.010401

[7] Navascués, M., Pironio, S., & Acín, A. (2008). A convergent hierarchy of semidefinite programs characterizing the set of quantum correlations. *New Journal of Physics, 10*, 073013. https://doi.org/10.1088/1367-2630/10/7/073013

[8] Chiribella, G., D’Ariano, G. M., & Perinotti, P. (2011). Informational derivation of quantum theory. *Physical Review A, 84*, 012311. https://doi.org/10.1103/PhysRevA.84.012311

[9] Fine, A. (1982). Hidden variables, joint probability, and the Bell inequalities. *Physical Review Letters, 48*, 291–295. https://doi.org/10.1103/PhysRevLett.48.291

[10] Tsirelson, B. S. (1980). Quantum generalizations of Bell’s inequality. *Letters in Mathematical Physics, 4*, 93–100. https://doi.org/10.1007/BF00417500

[11] Oreshkov, O., Costa, F., & Brukner, Č. (2012). Quantum correlations with no causal order. *Nature Communications, 3*, 1092. https://doi.org/10.1038/ncomms2076

[12] Hardy, L. (2001). Quantum theory from five reasonable axioms. arXiv:quant-ph/0101012. https://arxiv.org/abs/quant-ph/0101012

## Appendix A. Reproducibility instructions

Run `python experiments/quantum_middle_verify.py` with Python 3 and NumPy installed. The script emits `experiments/quantum_middle_results.json`, including marginal-consistency and extension residuals, CHSH values, and the eigenvalues of an explicit Gram realization. This calculation tests the finite example; it is not evidence for a novel quantum law. The dependency on NumPy is computational, not foundational.

## Appendix B. Research contribution ledger

**Established facts reproduced:** nonsignalling PR boxes; classical CHSH bound; quantum Tsirelson bound; positive Gram representation in the binary correlator example; finite tensor-product closure of independent nonsignalling experiments.

**Explicitly derived here as diagnostics:** Propositions 1–3 under their stated assumptions, toy-family computations, and their implications for three competing meanings of “extension.” Mathematical familiarity of these implications is acknowledged.

**Conjectural:** a distinctive E4 law from GRF that derives positive compatibility without assuming quantum structure; explanatory primacy of GRF over information and spacetime; any connection to primordial wisdom or divinity.

**Not claimed:** a discovered fundamental force, a new experimental prediction, reconstruction of full quantum mechanics, emergent spacetime, or proof of a metaphysical ontology.
