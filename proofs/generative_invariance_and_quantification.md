# Phase G4 — Generative Invariance and Quantitative Structure

In plain English: When you move from a purely qualitative relation $G \subseteq C \times E \times C$ ("what can follow what") to physics, how much of probability and quantum geometry can be forced by demanding that descriptions stay **invariant** (unchanged under equivalent relabelings, regroupings, or changes of coordinates), and what still has to be put in by hand?

All algebraic checks are verified in [`experiments/phase_g_invariance_analysis.py`](../experiments/phase_g_invariance_analysis.py) (`phase_g_invariance_results.json`).

---

## 1. Audit of Six Generative Invariances

| Invariance Class | Exact Mathematical Formulation | What Actually Emerges From It | What Remains Unconstrained (Countermodel / Audit) |
|---|---|---|---|
| **1. Bisimulation / Quotient Invariance** | Congruent contexts $c_1 \approx c_2$ map to identical valuation / state image | Canonical minimal branching states $\widehat{C}_G$ & tests $\widehat{E}_G$ | Leaves numerical scales unfixed up to monotone bijection (Theorem F2.1) |
| **2. Alternative-Decomposition Associativity** | $F(F(x,y), z) = F(x, F(y,z))$ | Additive representation $F(x,y) = \theta^{-1}(\theta(x) + \theta(y))$ *given* `V7` continuity | Without `V7` continuity/cancellation, tropical `(max, +)` satisfies exact associativity |
| **3. Refinement / Coarse-Graining Distributivity** | $G(z, F(x,y)) = F(G(z,x), G(z,y))$ | Multiplicative chaining rule $u(a\circ b) = u(a) u(b)$ on Boolean frames (Aczél 1966 / Knuth–Skilling 2012) | Violated by associative noisy-OR (`residual = -0.0480`); yields scalar context probabilities, not linear convex cones |
| **4. Recursive Composition Closure** | Wireable effects act faithfully on larger systems (`RCA-1`) | Excludes $\tilde{\mathcal{Q}}$, $\mathrm{GW}_1^{\text{marg}}$, and $\mathrm{GW}_1^{\text{sim-AB}}$ | Still admits Classical $\Delta_d$, Boxworld $C_\square$, Bidisk, and Real QT |
| **5. Symmetry Transformation Invariance** | Averaged metric $G_{\text{Haar}} = \int_{\mathcal{G}} g^\top g\,d\mu(g)$ | Yields Strong Self-Duality (`RCA-3`) *when* $\mathcal{G}$ has 2-frame transitivity + NRH (Müller–Ududec 2012, verified on $A_4 \subset SO(3)$) | Fails to pick $G_5$ on Pentagon $C_5$ (`D_5` Haar gives $I_3 \neq G_5$); fails transitivity on $\mathbb{R}_+\oplus L_3$ |
| **6. Operational Representation-Change Invariance (`GL(d, R)`)** | $M = S E^\top = (ST)(E T^{-\top})^\top$ for all $T \in GL(d, \mathbb{R})$ | Proves all observable probabilities are basis-independent invariants | **Exact Theorem (`phase_g_invariance_analysis.py`):** SymPy unimodular shear $T \in GL(4, \mathbb{Z})$ leaves `M` identically unchanged (`0` err) while warping Euclidean metric to $T^\top T \neq I_4$—proving representation invariance alone CANNOT pick an inner product $G \succ 0$! |

---

## 2. Verdict on Emergence vs. Independent Postulates

1. **What emerges from invariance:** Branching congruence classes (Park/Milner), context-indexed sum/product rules up to coordinate scale *once continuity + distributivity + frame restriction are assumed* (Cox 1946; Aczél 1966; Knuth–Skilling 2012), and weak bilinear pairing up to $GL(d,\mathbb{R})$ gauge (Hardy 2001).
2. **What does NOT emerge without independent physical postulates:** Scalar probabilities from qualitative $G$ alone (requires `V1`–`V7`), convex mixtures + finite dimension (`L1b`), Strong Self-Duality (requires `GP-4` 2-frame bit-symmetry + NRH), Local Tomography (`RCA-4`), and continuous reversible entangling dynamics (`RCA-2`).
