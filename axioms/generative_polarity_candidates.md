# Candidate Principles for Generative Polarity ($G \subseteq C \times E \times C$) & Dependency Audit

In plain English: The foundational companion paper (*Wisdom and Logos: The Unity of Generative Differentiation*) suggests starting from **one** transition rule $G \subseteq C \times E \times C$ ("under context $c$, event $e$ can continue to context $c'$") instead of defining states ("fitness") and tests ("articulation") as two separate things. In Phase E3, we test honestly how much of quantum structure actually comes out of $G$ alone, and how much still requires extra assumptions borrowed from standard operational probability theory.

---

## 1. Three-Layer Stratification (Zero Hidden Imports)

To guard strictly against smuggling convex cones or Hilbert spaces into $G$ unannounced, we separate the formalism into three explicit layers:

### **Layer 0 — Pure Possibilistic $G \subseteq C \times E \times C$ (Zero Numbers, Zero Probabilities)**
Given sets $C$ (preliminary contexts) and $E$ (elementary event labels), define admissible finite event sequences $G^* \subseteq C \times E^* \times C$ recursively and binary continuation availability:
$$I_G(c, w) = 1 \iff \exists c' \in C,\; (c, w, c') \in G^*.$$
From $G$ alone we obtain without further postulates:
1. **Operational Context Quotient (Future Equivalence):** $c_1 \sim_G c_2 \iff \forall w \in E^*,\; I_G(c_1, w) = I_G(c_2, w)$, giving minimal operational states $\widehat{C}_G := C / \sim_G$.
2. **Operational Test Quotient (Distinction Equivalence):** $w_1 \equiv_G w_2 \iff \forall c \in C,\; I_G(c, w_1) = I_G(c, w_2)$, giving minimal operative tests $\widehat{E}_G := E^* / \equiv_G$.
3. **Canonical Galois Polarity (Formal Concept Lattice):** Reduced relation $\widehat{I}_G : \widehat{C}_G \times \widehat{E}_G \to \{0,1\}$ defines exact Galois maps:
   $$A^\uparrow = \{ w \in \widehat{E}_G : \forall c \in A,\; \widehat{I}_G(c, w) = 1 \}, \qquad B^\downarrow = \{ c \in \widehat{C}_G : \forall w \in B,\; \widehat{I}_G(c, w) = 1 \},$$
   jointly determining state-descriptions (fitted compatibilities) and test-descriptions (operative distinctions) from one $G$.

*Prior-art attribution:* Finite-state quotienting $\sim_G$ is classic **Myhill–Nerode (1957–1958)** / bisimulation equivalence; the induced $( \cdot^\uparrow, \cdot^\downarrow )$ duality is **Birkhoff's (1940) Galois connection**, **Formal Concept Analysis** (Ganter & Wille 1999), and **Chu space duality** (Barr 1979).

---

### **Layer 1 — Quantitative Valuation $\mu$ + Mixture Closure (Operational Linearization)**
Adding explicit independent axioms **(L1a) Quantitative Valuation** ($\mu(w \mid c) \in [0, 1]$ replacing binary $I_G$) and **(L1b) Convex Mixture Closure & Finite Rank** yields a continuation matrix $M_{c, w} = \mu(w \mid c)$ whose exact linear rank factorization
$$M = S E^\top \qquad (S \in \mathbb{R}^{|\widehat{C}| \times d},\; E \in \mathbb{R}^{|\widehat{W}| \times d},\; d = \operatorname{rank}(M))$$
jointly constructs:
- finite-dimensional state vector space $V_C = \operatorname{span}\{s_c\}$ and state cone $C_{\text{st}} = \operatorname{cone}\{s_c\}$,
- finite-dimensional dual test space $V_E = \operatorname{span}\{e_w\} \cong V_C^*$ with canonical bilinear pairing $\langle s_c, e_w \rangle = \mu(w \mid c)$,
- weak bipolarity $C_{\text{st}}^{**} = C_{\text{st}}$ (already known by Ludwig 1985 / Hardy 2001 / CDP 2010 to leave Classical, Boxworld, Real QT, Complex QT, and arbitrary convex cones completely unseparated!).

---

### **Layer 2 — Candidate Generative Polarity Axioms (`GP-0` through `GP-4`)**

| Candidate | Precise Mathematical Statement | Equivalent / Closest Established GPT Axiom | Models Excluded | Fails Alone Because |
|---|---|---|---|---|
| **`GP-0` (Quotient Polarity Unity)** | Operational contexts and tests are quotients of one $G$ under $(\sim_G, \equiv_G)$ and Galois/bilinear pairing | Myhill–Nerode + Birkhoff Galois / Hardy–Ludwig bilinear quotient (with Layer 1 $\mu$) | None beyond arbitrary hidden redundancy | Purely kinematic; admits Classical, Boxworld, Bidisk, $\mathbb{R}$-QT, $\mathbb{C}$-QT |
| **`GP-1` (Parallel Quotient Faithfulness)** | Composite $G_{AB}$ induces $\widehat{C}_{G_{AB}}$ determined faithfully by local product tests: $\sim_{G_{AB}} \;=\; \sim^{\text{prod}}_{A,B}$ ($\ker M^{\text{prod}} = \{0\}$) | **Local Tomography** (`RCA-4`, Hardy 2001) | **Real QT ($\mathbb{R}$-QT)** ($\dim 10 \to 9$), **4D Bidisk** | Does NOT fix Boxworld vs $\mathbb{C}$-QT or block $\tilde{\mathcal{Q}}$ / $\mathrm{GW}_1$ |
| **`GP-2` (Recursive Interface Closure)** | Every normalized bipartite test functional on $A \otimes B$ acts as an admissible continuation interface when coupled to any third system $C$ | **Compositional NRH** (`RCA-1`, Chiribella et al. 2010; Sainz et al. 2018) | **Almost-Quantum $\tilde{\mathcal{Q}}$**, **Marginal $\mathrm{GW}_1^{\text{marg}}$**, **$8$D $L_2 \otimes_{\min} L_2$** (under product effects) | Still admits Classical $\Delta_d$, Boxworld $C_\square$, Pentagon $C_5$, and $\mathrm{GW}_1^{\text{sim}}$ ($m \le 3$) |
| **`GP-3` (Continuous Pure-Context Mobility)** | Reversible symmetries of $G$ act continuously and transitively on extremal pure operational classes $\operatorname{ext}(\Omega_G)$ | **Continuous Pure-State Transitivity** (`RCA-5`) | Classical $\Delta_d$, Boxworld $C_\square$, Pentagon $C_5$, Superselection $\mathbb{R}_+\oplus L_3$ | **Disproved as sufficient for `RCA-3`:** 4D Bidisk & 8D $L_2\otimes_{\min} L_2$ pass `GP-3` yet fail ALL $GL(n,\mathbb{R})$ self-duality (Theorems E2.1–E2.2) |
| **`GP-4` (Sharp Frame Polarity)** | Every maximal discriminable pure test tuple on $\widehat{C}_G$ is reversibly interconvertible within $G$, plus `GP-2` | **Bit-Symmetry + NRH** (Müller & Ududec 2012) | Boxworld $C_\square$, Classical $\Delta_d$ (continuous version), Bidisk, $L_2 \otimes_{\min} L_2$ | **Not necessary** for `RCA-3` ($\mathbb{R}_+ \oplus L_3$); still allows higher spin factors $L_d$ ($d\neq 3$) until combined with `GP-1` + `RCA-2` |

---

## 2. Circularity & Audit Verdict

Every arrow from Layer 0 $\to$ Layer 1 $\to$ `GP-1`–`GP-4` is audited explicitly in [`experiments/phase_e_generative_polarity.py`](../experiments/phase_e_generative_polarity.py) and [`proofs/generative_unity_and_quotient_structure.md`](../proofs/generative_unity_and_quotient_structure.md):
- **`GP-0` genuinely emerges** from $G \subseteq C \times E \times C$ without presupposing states, effects, or Hilbert spaces—showing *why* "fitting" and "articulation" are dual quotients of one relation rather than separate metaphysical ingredients.
- **`GP-1`, `GP-2`, `GP-3`, `GP-4` do NOT follow from `GP-0` alone**: each requires an explicit, independent structural axiom coinciding with established GPT reconstruction postulates (Hardy 2001; CDP 2010; Masanes–Müller 2011; Müller–Ududec 2012; Barnum–Müller–Ududec 2014).
