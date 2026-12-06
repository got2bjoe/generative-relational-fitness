# Phase F2 & F3 — Generative Valuation and the Five-Tier Duality Hierarchy

In plain English: Phase E showed that a qualitative transition rule $G \subseteq C \times E \times C$ naturally produces quotient states, quotient tests, and an order-theoretic "yes/no" duality—**without** generating numbers or probabilities. Phase F2 asks honestly what exact assumptions are required to turn that qualitative structure into real-valued probabilities, and Phase F3 maps the **five strictly different mathematical levels** that the word "duality" covers.

All theorems and countermodels are executed in [`experiments/phase_f_valuation_and_duality.py`](../experiments/phase_f_valuation_and_duality.py) (`phase_f_valuation_results.json`).

---

## 1. Task F2 — How Quantitative Valuation Enters (Without Secretly Importing Quantum Theory)

### 1.1 Why Bare Qualitative Order Cannot Force Quantitative Probabilities
- **Theorem F2.1 (Monotone-Reparametrization Underdetermination):** Given any qualitative ordering on contexts/continuations induced by $G$, applying any strictly increasing nonlinear map (verified explicitly with $\phi_1(x) = x^3$ and $\phi_2(x) = (e^{2x}-1)/(e^2-1)$) preserves **100%** of the qualitative order while breaking additivity by `0.2812` and `0.1745` respectively. Qualitative $G$ alone underdetermines numerical scales up to arbitrary monotone reparametrizations.
- **Theorem F2.2 (Non-Distributive Diamond $M_3$ Obstruction):** On the 5-element diamond lattice $M_3 = \{\bot, a, b, c, \top\}$ (representing mutually incompatible context-splitting articulations with $a \vee b = a \vee c = b \vee c = \top$ and $a \wedge b = a \wedge c = b \wedge c = \bot$), SymPy proves any globally additive valuation with $v(\bot)=0, v(\top)=1$ forces $v(a)=v(b)=v(c)=1/2$, while unequal branch weights (e.g., $v(a) = 1/3$) produce exact algebraic contradiction (`[]`). Hence compatibility-respecting valuations must be **context-indexed** (additive only inside compatible Boolean sub-contexts—Gleason-style *frame functions*—never globally across incompatible measurements).
- **Audit of Silent Probability Imports:** Counting distinct continuations smuggles in *Bernoulli/Laplace indifference*; averaging smuggles in *uniform Haar/Lebesgue measure*; maximum entropy smuggles in *KL divergence*; infinite empirical frequencies presuppose *i.i.d. tensor factorization*. None arise for free from $G$.

### 1.2 Functional-Equation Valuation Axioms (`V1`–`V7`, Knuth–Skilling 2012 / Aczél 1966)
Following Knuth & Skilling (*Axioms* 2012, generalizing Cox 1946 and Aczél 1966), an **enriched generative valuation** assigning $v_c(A) \in \mathbb{R}$ to compatible continuation sets $A \subseteq E_c$ yields context probability calculus if and only if it satisfies:
1. **`V1` (Equivalence Invariance):** Congruent continuations ($A \approx_{\text{bisim}} B$) receive equal valuation $v_c(A) = v_c(B)$.
2. **`V2` (Order Faithfulness):** Strictly richer compatible continuation sets satisfy $v_c(A \vee B) > v_c(A)$ when $B \neq \bot$.
3. **`V3` (Associative Disjoint Aggregation):** Within any compatible Boolean sub-context, $v_c(A \vee B) = F(v_c(A), v_c(B))$ with $F$ associative and symmetric.
4. **`V4` (Sequential Distributivity / Chain Consistency):** Conditioning/sequential composition $G(x, y)$ distributes over disjoint alternative decompositions: $G(z, F(x, y)) = F(G(z, x), G(z, y))$.
5. **`V5` (Contextual Normalization):** Total certainty normalized across each maximal compatible alternative frame equals `1` (multiplicative identity).
6. **`V6` (Independent Composition Compatibility):** Product contexts obey consistent chain factors.
7. **`V7` (Continuity & Archimedean Cancellation):** $F$ is strictly increasing and continuous (no infinitesimal/idempotent steps).

**Explicit Axiom-Drop Countermodels (`phase_f_valuation_and_duality.py`):**
- **Drop `V7` (Continuity / Strict Cancellation):** The **tropical max-plus semiring** $(\mathbb{R} \cup \{-\infty\}, \max, +)$ satisfies associativity (`V3`), order preservation (`V2` weakly), and exact distributivity $z + \max(x, y) = \max(z+x, z+y)$ (`V4`), yet remains idempotent ($\max(x,x) = x$), producing *possibilistic/optimization* weights rather than additive probability!
- **Drop `V4` (Distributivity):** The probabilistic noisy-OR aggregation $F_{\text{OR}}(x,y) = x + y - xy$ is associative (`V3`), yet fails sequential distributivity $z F_{\text{OR}}(x,y) \neq F_{\text{OR}}(zx, zy)$ (`residual = x y z (z - 1)`, verified `-0.0480` at `(0.4, 0.5, 0.6)`).
- **Still Missing After `V1`–`V7`:** Even `V1`–`V7` together yield *scalar context-indexed probabilities*, NOT finite-dimensional convex-cone GPTs—which still require independent **(L1b) Convex Mixture Closure + Finite Tomographic Rank**.

---

## 2. Task F3 — Five Strictly Distinct Tiers of Relational Duality

Do **not** equate any two tiers below; every upward step requires an explicit independent mathematical hypothesis and has a verified separating countermodel:

| Tier | Mathematical Structure | What It Establishes | Strict Witness Showing Previous Tier Is Weaker |
|---|---|---|---|
| **Tier 1** | **Order-Theoretic Galois Polarity** $(A^\uparrow, B^\downarrow)$ | Qualitative fit vs. distinction on $\widehat{C}_G \times \widehat{E}_G \to \{0,1\}$ | — *(emerges directly from $G$ alone)* |
| **Tier 2** | **Operational State–Effect Bilinear Duality** $\langle s_c, e_w \rangle = \mu(w\mid c)$ | Linearized spaces $V_C, V_E \cong V_C^*$ with $M = S E^\top$ | Qualitative 2-bit automaton (F2.1 monotone reparametrization breaks additivity) |
| **Tier 3** | **Convex-Cone Bipolarity & No-Restriction Hypothesis** ($C^{**} = C$, $\mathcal{E}_{\text{phys}} = C^*$) | Every mathematically valid non-negative functional is physically allowed | **Restricted-effect qubit** (Bloch ball states $L_3$ with full-rank `dim=4` octahedral effect cone $\|e_{1..3}\|_1 \le e_0/2$: Tier 2 holds at full rank `4`, yet $(1, 1/\sqrt{2}, 1/\sqrt{2}, 0) \in C^* \setminus \mathcal{E}_{\text{phys}}$!) |
| **Tier 4** | **Strong Self-Duality** ($\exists G \succ 0$ s.t. $G(C) = C^*$) | Reciprocal isomorphism between realizable states and physical effects | Boxworld $C_\square$, 4D Bidisk (`GL(5)` dims `2 != 3`), 8D $L_2\otimes_{\min} L_2$ (`GL(9)` dims `5 != 6`) |
| **Tier 5** | **Dynamically Preserved Self-Dual Pairing** ($T^\top G T = G$ under continuous reversible entangling group) | $G$ invariant under physical reversible dynamics (`RCA-2` + `RCA-5`) | Classical $\Delta_d$, Pentagon $C_5$ (finite $D_5$, Haar avg $I_3 \neq G_5$), Hybrid $\mathbb{C} \oplus M_2(\mathbb{C})$ |
