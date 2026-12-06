# Formal Axioms for Recursive Compositional Admissibility (RCA)

In plain English: Task D1 showed that static mirroring on a single system ("every valid probability test is allowed") proves nothing by itself. To test whether **Generative Relational Fitness (GRF)** can do real mathematical work without secretly importing Hilbert spaces, we state five explicit axioms—called **Recursive Compositional Admissibility (RCA)**—about how composite systems, measurements, and reversible transformations must fit together cleanly as building blocks inside larger systems.

**Strict methodological rule:** Each axiom below is formulated purely in terms of finite-dimensional convex cones, effects, and cone automorphisms—with **zero** presupposition of Hilbert spaces, complex amplitudes, Born rules, or semidefinite programming. Conceptual GRF metaphors (*Sophia*, *Logos*, *Zoe*) are quarantined in §3 and play zero deductive role.

---

## 1. Axiom Specifications (Task D2)

### **RCA-1 — Recursive Effect-Composition Closure (Compositional NRH)**
- **Mathematical objects & domains:** A GPT class assigning to each system label $A$ a finite-dimensional regular state cone $(V_A, C_A, u_A)$ and physical effect subcone $\mathcal{E}_A \subseteq C_A^*$, plus an associative symmetric monoidal composition $(A, B) \mapsto (V_{AB}, C_{AB}, u_{AB})$ satisfying no-signalling and bilinearity of marginal effects.
- **Behavior under composition:**
  1. *(Local No-Restriction):* $\mathcal{E}_A = C_A^*$ for every elementary and composite system $A$.
  2. *(Recursive Instrument Closure):* Any complete bipartite effect-valued instrument $\{\mathbf{u}_{\alpha|\xi}\}_{\alpha,\xi} \subset \mathcal{E}_{AB}$ built from allowed local measurements on $A$ and $B$ via bipartite normalized functionals defines an admissible effective system $X = (AB)_{\text{eff}}$ whose further composition with any third system $C$ satisfies $0 \le V(\mathbf{u}(\cdot), \mathbf{g}) \le 1$ on all valid states in $C_{ABC}$.
- **Operational interpretation:** Valid relational evaluations of a composed pair $(A, B)$ must themselves behave as well-defined interfaces ("composite contexts") when wired into any broader context $C$.
- **Independence from quantum assumptions:** Purely convex-operational; makes no reference to Hilbert spaces, operators, or inner products.
- **Model satisfaction:** Classical (**Yes**), Complex QT (**Yes**), Real QT (**Yes**), Boxworld $\otimes_{\max}$ (**Yes**), Almost-Quantum $\tilde{\mathcal{Q}}$ (**No**, Sainz et al. 2018), Marginal 1-Ghostworld $\mathrm{GW}_1^{\text{marg}}$ (**No**, exact Phase D Theorem D3.1: $W = -1/10$).

### **RCA-2 — Reversible Dynamic Entangling Coupling (Non-Trivial Interactive Becoming)**
- **Mathematical objects & domains:** For every non-trivial elementary system $A, B$ ($\dim V_A, \dim V_B > 1$), the connected component of the identity of the **physical automorphism group** $\mathcal{G}_{AB} \subseteq \operatorname{Aut}_0(C_{AB}, u_{AB})$ preserving both states and physical effects ($\mathcal{G}_{AB} \cdot C_{AB} = C_{AB}$, $g^* u_{AB} = u_{AB}$, $g^* \mathcal{E}_{AB} = \mathcal{E}_{AB}$).
- **Behavior under composition:** There exists at least one continuous reversible transformation $T \in \mathcal{G}_{AB}$ and pure product state $\omega_A \otimes \omega_B$ such that $T(\omega_A \otimes \omega_B)$ is **non-factorizable** (entangled, with mixed reduced marginals) yet remains a pure state on an extremal ray of $C_{AB}$, and $T$ is continuously connected to the identity $I_{AB}$.
- **Operational interpretation:** Relations are genuinely *generative*: two systems can enter an irreducible shared correlation reversibly without destroying total purity or locking components into pre-existing classical labels.
- **Independence from quantum assumptions:** Formulated strictly via cone automorphisms and extremal rays; assumes no unitary matrices.
- **Model satisfaction:** Classical (**No** — discrete $S_d$ leaves product vertices factorized), Boxworld (**No** — Gross et al. 2010 + Theorem D3.2: facet degree $12 \neq 8$ blocks mapping product states to PR boxes, and automorphisms are finite), Real QT (**Yes**), Complex QT (**Yes**, verified via CNOT in `phase_d_adversarial_models.py`), $\tilde{\mathcal{Q}} / \mathrm{GW}_1$ (no defined canonical composite transformation cone; undefined/fails).

### **RCA-3 — Symmetric Reciprocal Fit (Strong Self-Duality)**
- **Mathematical objects & domains:** Every system cone $(V_A, C_A, u_A)$ (elementary and composite).
- **Behavior under composition:** Each system admits a symmetric positive-definite inner product $G_A : V_A \xrightarrow{\sim} V_A^*$ such that $G_A(C_A) = C_A^*$ and $G_A(u_A)$ induces compatible self-dual pairings on composites ($G_{AB}(C_{AB}) = C_{AB}^*$).
- **Operational interpretation:** Every pure way a relation can be *realized* corresponds reciprocally to an ideal yes/no *evaluation* peaked along that realization ($\langle \omega, G \omega \rangle > 0$), eliminating asymmetric one-sided state–effect distortion.
- **Independence from quantum assumptions:** Standard Euclidean–Jordan / convex-cone geometry condition (Koecher–Vinberg 1957–1958; Barnum et al. 2014).
- **Model satisfaction:** Classical (**Yes**), Complex QT (**Yes**), Real QT (**Yes**), Boxworld $C_\square$ (**No** — Theorem D1.2 / Barker & Foran 1976), $\tilde{\mathcal{Q}}$ (**No**), $\mathrm{GW}_1$ (**No** — inherits $C_\square$ local cones).

### **RCA-4 — Relational Determination Without Hidden Holistic Degrees of Freedom (Local Tomography)**
- **Mathematical objects & domains:** Composite state vector space $V_{AB}$ relative to $V_A \otimes V_B$.
- **Behavior under composition:** $V_{AB} = V_A \otimes V_B$, equivalently $(\omega_{AB} - \omega'_{AB}) \in \ker(\mathcal{E}_A \otimes \mathcal{E}_B) \implies \omega_{AB} = \omega'_{AB}$. Every bipartite state is uniquely fixed by joint probabilities of local measurements on $A$ and $B$.
- **Operational interpretation:** Composite relational fitness lies entirely in how the parts relate to one another and to joint probes, not in hidden global parameters invisible to all local comparisons.
- **Independence from quantum assumptions:** Purely linear-algebraic tensor-space rank condition (Hardy 2001).
- **Model satisfaction:** Classical (**Yes**), Complex QT (**Yes**, $\dim 16 = 4 \times 4$), Boxworld (**Yes**, $\dim 9 = 3 \times 3$), Real QT (**No** — verified explicit counterexample $\rho_\pm = \frac{1}{4}(I_4 \pm \frac{1}{2}(i\sigma_y)\otimes(i\sigma_y))$ with $\dim 10 > 9$).

### **RCA-5 — Homogeneous Pure-State Accessibility (Bit/Pure-State Transitivity)**
- **Mathematical objects & domains:** Pure normalized state boundary $\operatorname{ext}(\Omega_A)$ and connected automorphism group $\mathcal{G}_A$.
- **Behavior under composition:** For every system $A$ and every pair of pure states $\omega_1, \omega_2 \in \operatorname{ext}(\Omega_A)$, there exists a continuous reversible transformation $T \in \mathcal{G}_A$ with $T(\omega_1) = \omega_2$ (and correspondingly for maximal discriminable pure frames, i.e., homogeneity/bit-symmetry under Masanes & Müller 2011 / Chiribella et al. 2011 / Barnum et al. 2014).
- **Operational interpretation:** No pure configuration is structurally privileged or frozen out from becoming another pure configuration via lawful transformations.
- **Independence from quantum assumptions:** Purely convex-dynamical group action on $\operatorname{ext}(\Omega_A)$.
- **Model satisfaction:** Classical (**No** — discrete permutations only), Boxworld (**No** — finite $D_4$ group only), Real QT (**Yes**), Complex QT (**Yes**).

---

## 2. Six-Model Truth Table (Verified by [`experiments/phase_d_adversarial_models.py`](../experiments/phase_d_adversarial_models.py))

| Model | RCA-1 (Comp. NRH) | RCA-2 (Rev. Entangling) | RCA-3 (Strong Self-Duality) | RCA-4 (Local Tomography) | RCA-5 (Continuous Pure Transitivity) | Overall Verdict |
|---|---|---|---|---|---|---|
| **1. Classical ($\mathcal{L}$, $\Delta_d$)** | Pass | **Fail** | Pass | Pass | **Fail** | **Excluded** (non-entangling) |
| **2. Complex QT ($\mathbb{C}$-QT)** | **Pass** | **Pass** | **Pass** | **Pass** | **Pass** | **Passes all 5 RCA axioms** |
| **3. Real QT ($\mathbb{R}$-QT)** | Pass | Pass | Pass | **Fail** | Pass | **Excluded** ($\dim 10 > 9$; $\sigma_y \otimes \sigma_y$) |
| **4. Boxworld ($\mathcal{NS}$, $C_\square$)** | Pass | **Fail** | **Fail** | Pass | **Fail** | **Excluded** (deg $12 \neq 8$; non-SSD) |
| **5. Almost-Quantum ($\tilde{\mathcal{Q}}$)** | **Fail** | N/A | N/A | N/A | N/A | **Excluded** (tripartite NRH $-0.003043$) |
| **6. Ghostworld ($\mathrm{GW}_1$)** | **Fail** ($\mathrm{GW}_1^{\text{marg}}$) | N/A | **Fail** | Pass (bipartite) | N/A | **Excluded** (exact $W = -1/10$; $C_\square$) |

**Honest Assessment of Reconstructive Bite:**
Notice what the table shows cleanly:
- **Subset **{RCA-1, RCA-3, RCA-4}**: Eliminates **Almost-Quantum** (RCA-1), **Ghostworld $\mathrm{GW}_1$** (RCA-1 & RCA-3), **Boxworld** (RCA-3), and **Real Quantum Theory** (RCA-4), leaving *classical* and *complex quantum* systems (plus careful spin-factor dimensional audit).
- Adding **RCA-2** (or **RCA-5**) eliminates classical probability and—via the established Masanes–Müller (2011) / Barnum–Müller–Ududec (2014) classification of continuous-reversible, strongly self-dual, locally tomographic composite GPTs—restricts finite-dimensional elementary bits to the Bloch ball $\mathbb{C}^2$ (complex quantum theory), rather than producing a brand-new post-quantum physical theory.

---

## 3. Conceptual Metaphor Separation (Non-Axiomatic Note)

In the wider GRF philosophical treatise (*Wisdom as Relational Fitness*), *Sophia*, *Logos*, and *Zoe* serve strictly as interpretive humanities metaphors:
- *Sophia* corresponds loosely to **reciprocal fitting** of realizations and evaluations (suggesting RCA-1 / RCA-3).
- *Logos* corresponds loosely to **determinate relational articulation** without hidden substances (suggesting RCA-4).
- *Zoe* corresponds loosely to **ongoing generative becoming** via reversible interaction (suggesting RCA-2 / RCA-5).

**Explicit boundary:** None of *Sophia*, *Logos*, or *Zoe* is used in any proof in this repository, nor do mathematical theorems about convex cones validate any theological or metaphysical claim.
