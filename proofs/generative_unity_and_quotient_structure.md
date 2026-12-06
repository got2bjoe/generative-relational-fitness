# Phase E3 — Generative Unity, Quotient Structures, and Axiomatic Dependency Audit

In plain English: The foundational companion paper (*Wisdom and Logos: The Unity of Generative Differentiation*) asks whether "fitting" (*Sophia*) and "articulation" (*Logos*) can emerge from a single relational transition rule $G \subseteq C \times E \times C$, instead of being invented separately and glued together. Here we test that question step by step, starting with **zero** probabilities or geometry, and verify exactly where extra assumptions must enter to reach quantum mechanics.

All exact calculations are executed in [`experiments/phase_e_generative_polarity.py`](../experiments/phase_e_generative_polarity.py) (`phase_e_gp_results.json`).

---

## 1. What Emerges From $G \subseteq C \times E \times C$ Alone (Layer 0)

Given *only* sets $C, E$ and a transition relation $G \subseteq C \times E \times C$ (zero probabilities, zero vector spaces, zero inner products), extend $G$ recursively to finite event words $w \in E^*$ via $I_G(c, w) = 1 \iff \exists c'\; (c, w, c') \in G^*$:
- **Context Quotient (Fitted Continuation Equivalence):** $c_1 \sim_G c_2 \iff \forall w \in E^*,\; I_G(c_1, w) = I_G(c_2, w)$, giving minimal operational states $\widehat{C}_G = C / \sim_G$.
- **Test Quotient (Operative Distinction Equivalence):** $w_1 \equiv_G w_2 \iff \forall c \in C,\; I_G(c, w_1) = I_G(c, w_2)$, giving minimal operative distinctions $\widehat{E}_G = E^* / \equiv_G$.
- **Galois / Concept Polarity:** The quotient incidence table $\widehat{I}_G : \widehat{C}_G \times \widehat{E}_G \to \{0,1\}$ determines both states and tests through one canonical Galois connection $(A^\uparrow, B^\downarrow)$ and eliminates silent internal labels (verified on a redundant 6-context 2-bit system collapsing cleanly `6 -> 4` with Galois lattice size `10`).

**Honest Negative Boundary of Layer 0:** A possibilistic transition relation $G \subseteq C \times E \times C$ gives exact support comparison for a 4-state Spekkens-like epistemic relation (`4 -> 4`) and a 17-preparation PR/classical table (`17 -> 17`), but **cannot** generate probabilities, convex mixtures, Bell/Tsirelson bounds, strong self-duality, or quantum structure.

---

## 2. Operational Linearization (Layer 1: Independent Imports Required)

Introducing two explicit, independent postulates:
- **(L1a) Quantitative Valuation:** $\mu(w \mid c) \in [0, 1]$, and
- **(L1b) Convex Mixture Closure & Finite Rank:** $d := \operatorname{rank}(M) < \infty$ where $M_{c,w} = \mu(w \mid c)$,

produces the canonical exact rank factorization $M = S E^\top$ (`S` = minimal state coordinates, `E` = minimal dual effect coordinates) in SymPy:
- Classical bit $\Delta_2$: $4 \times 4 \to \operatorname{rank} 2$
- Boxworld gbit $C_\square$: $5 \times 5 \to \operatorname{rank} 3$
- Rebit $L_2$: $5 \times 4 \to \operatorname{rank} 3$
- Qubit $L_3$: $6 \times 5 \to \operatorname{rank} 4$
- **Local-Tomography Quotient Test:** On 2-rebit Real Quantum Theory (`dim = 10` full symmetric space), quotienting strictly via product Pauli tests $\{I, \sigma_x, \sigma_z\}^{\otimes 2}$ collapses rank **`10 -> 9`** because $\rho_\pm = \frac{1}{4}(I_4 \pm \frac{1}{2}(i\sigma_y)\otimes(i\sigma_y))$ have identical rows in $M_{\text{prod}}$ (holistic degree of freedom invisible to local comparisons). By contrast, 2-qubit Complex QT over $\{I, \sigma_x, \sigma_y, \sigma_z\}^{\otimes 2}$ maintains exact full rank **`16 = 4 \times 4`**.

*Prior-art attribution:* Constructing $(V_C, C_{\text{st}}, C_{\text{st}}^*)$ via bilinear state–effect equivalence classes of preparation/measurement tables is the classic operational program of **Ludwig (1985)**, **Hardy (2001)**, and **Chiribella, D'Ariano, & Perinotti (2010)**, combined here with **Myhill–Nerode (1957–1958)** / **Birkhoff (1940)** / **Chu (1979)** at Layer 0. It is **not** a new mathematical method, and Layer 1 leaves Classical, Boxworld, Bidisk, Real QT, and Complex QT completely unseparated.

---

## 3. Formal Axiomatic Dependency & Circularity Audit

```mermaid
flowchart TD
    G["Primitive Transition Relation G subset C x E x C (Layer 0)"] -->|"Myhill-Nerode + Birkhoff Galois [Derived]"| GP0["GP-0: Quotient Contexts & Tests + Binary Polarity"]
    GP0 -->|"Add independent mu in [0,1] + Convexity (L1a, L1b) [Imported: Ludwig/Hardy]"| OPT["Linear Operational State-Effect Pairing M = S E^T (Weak Bipolarity)"]
    OPT -->|"+ GP-1 (Parallel Quotient Faithfulness) [Equivalent to RCA-4]"| LT["RCA-4: Local Tomography V_AB = V_A (x) V_B"]
    OPT -->|"+ GP-2 (Recursive Interface Closure) [Equivalent to RCA-1]"| NRH["RCA-1: Compositional NRH"]
    OPT -->|"+ GP-3 (Single-State Mobility) [Equivalent to RCA-5]"| TRAN["RCA-5: Continuous Pure-State Transitivity"]
    TRAN -.->|"FAILS! Countermodels: 4D Bidisk GL(5) & 8D L2 x_min L2 GL(9)"| SSD["RCA-3: Strong Self-Duality"]
    NRH -->|"Combine with GP-4 (2-Frame Bit-Symmetry) [Imported: Muller-Ududec 2012]"| SSD
    SSD -.->|"FAILS converse! Countermodel: Superselection R_+ (+) L_3"| BS["GP-4: Bit-Symmetry"]
    NRH -->|"Combine with Composite RCA-3 + Non-Classicality [Imported: Aubrun et al. 2021]"| STAT["Static Entanglement (min != max)"]
    STAT -.->|"FAILS! Countermodel: Pentagon C_5 (finite D_5)"| DYN["RCA-2: Continuous Reversible Entangling Dynamics"]
    LT & NRH & SSD & DYN -->|"Imported: Masanes-Muller 2011 / Barnum-Muller-Ududec 2014"| CQT["Complex Quantum Theory C-QT (d=3 Bloch spheres)"]
```

### Audit of Every Claimed & Refuted Implication

| Implication Arrow | Status | Primitive Assumptions Needed | Imported Mathematical Results | Domain / Dim Restrictions | Circularity / Countermodel Verdict |
|---|---|---|---|---|---|
| $G \implies \text{GP-0}$ | **Genuinely Derived** | Sets $C, E$, relation $G \subseteq C \times E \times C$ | Myhill–Nerode (1957); Birkhoff Galois (1940) | Works finite/infinite state automata | Zero hidden GPT/QM imports; purely possibilistic |
| $\text{GP-0} \implies \text{Layer 1 } (V_C, C_{\text{st}})$ | **Fails Alone (Needs L1a–L1b)** | Requires independent $\mu : W \to [0,1]$, convex mixtures, $\operatorname{rank}(M)<\infty$ | Ludwig (1985); Hardy (2001) | Finite $d = \operatorname{rank}(M)$ | Cannot derive probabilities from possibilistic $G$ |
| $\text{Layer 1} + \text{GP-1} \iff \text{RCA-4}$ | **Equivalent Reformulation** | Composite product-test separability ($\ker M_{\text{prod}} = 0$) | Hardy (2001) | Finite bipartite dim | Restates Local Tomography; excludes $\mathbb{R}$-QT & Bidisk |
| $\text{Layer 1} + \text{GP-2} \iff \text{RCA-1}$ | **Equivalent Reformulation** | Arbitrary normalized bipartite effects usable as 3rd-party interfaces | CDP (2010); Sainz et al. (2018) | Associative NS tensor rule | Restates Compositional NRH; excludes $\tilde{\mathcal{Q}}$, $\mathrm{GW}_1^{\text{marg}}$ |
| $\text{GP-3} (\text{RCA-5}) \implies \text{RCA-3}$ | **REFUTED** | Single-state continuous transitivity on $\operatorname{ext}(\Omega)$ | Exposed-face dim invariance under $GL(n,\mathbb{R})$ | Tested in $\mathbb{R}^5$ & $\mathbb{R}^9$ | **Countermodels:** 4D Bidisk (Thm E2.1) & 8D $L_2\otimes_{\min} L_2$ (Thm E2.2) |
| $\text{GP-4} + \text{NRH} \implies \text{RCA-3}$ | **Valid (Sufficient Only)** | Reversibility on all pairs of perfectly distinguishable pure states | Müller–Ududec (2012, *PRL* 108) | Finite cone $(V, C, u)$ | Converse fails via $\mathbb{R}_+ \oplus L_3$ (Thm E2.3); coincides with known GPT theorem |
| $\text{RCA-1} + \text{RCA-3} + \text{Non-Cl.} \implies \text{Static Ent.}$ | **Valid** | Composite SSD + NRH + non-simplex local cone | Aubrun–Lami–Palazuelos–Plávala (2021) | Finite-dim cones | Does **not** yield `RCA-2` dynamics (**Countermodel:** $C_5$) |
| $\text{RCA-1}\text{–}\text{RCA-5} \implies \mathbb{C}\text{-QT}$ | **Valid (Imported Theorem)** | Local tomography + SSD + continuous reversible entangling/transitivity | Masanes–Müller (2011); Barnum–Müller–Ududec (2014) | Finite-dim locally tomographic GPT | **No axiom reduction achieved beyond known GPT sets** |
