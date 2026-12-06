# Task D1 — The Limits of Static Duality in Finite-Dimensional GPTs

In plain English: if you take **any** convex shape representing allowed states of a single system (a simplex, a square, a sphere, or a matrix cone), the mathematically natural set of "allowed measurements" automatically mirrors that shape back perfectly ($C^{**} = C$). Because that mirror works for *every* closed convex shape without exception, static dual symmetry on a single system cannot by itself tell us why nature obeys quantum mechanics. To get real structural bite, we have to examine **strong self-duality** (symmetry with respect to an inner product) and **how duality behaves when systems are composed**.

This document formalizes Tasks D1 and D4, backed by [`experiments/phase_d_adversarial_models.py`](../experiments/phase_d_adversarial_models.py).

---

## 1. Finite-Dimensional Cone & Dual Effect Formalism

Let $V$ be a finite-dimensional real vector space equipped with a **regular (proper) cone** $C \subset V$—meaning $C$ is closed, convex, pointed ($C \cap (-C) = \{0\}$), and generating ($\operatorname{span}(C) = V$)—together with a strictly positive order unit functional $u \in \operatorname{int}(C^*)$ defining normalized states:
$$\Omega := \{ \omega \in C : u(\omega) = 1 \}.$$

Let $V^*$ be the dual space. The **dual cone** is
$$C^* := \{ e \in V^* : e(\omega) \ge 0 \;\;\forall\,\omega \in C \},$$
and the **maximal (unrestricted) effect space** on $(V, C, u)$ is the order interval $\mathcal{E}_{\max} := \{ e \in C^* : u - e \in C^* \} = [0, u]_{C^*}$. A Generalized Probabilistic Theory (GPT) may specify a closed convex physical effect subcone $\mathcal{E}_{\text{cone}} \subseteq C^*$; the **No-Restriction Hypothesis (NRH)** requires $\mathcal{E}_{\text{cone}} = C^*$ (so every normalized functional $\mathbf{e}$ with $0 \le \mathbf{e}(\Omega) \le 1$ is physically allowed).

For two single systems $(V_A, C_A, u_A)$ and $(V_B, C_B, u_B)$, any locally tomographic nonsignalling composite state cone $C_{AB} \subset V_A \otimes V_B$ must sit between the **minimal tensor product** (separable states) and the **maximal tensor product** (all bipartite functionals nonnegative on product effects):
$$C_A \otimes_{\min} C_B := \operatorname{conv}\{ x \otimes y : x \in C_A,\; y \in C_B \} \;\subseteq\; C_{AB} \;\subseteq\; (C_A^* \otimes_{\min} C_B^*)^* =: C_A \otimes_{\max} C_B.$$

---

## 2. Theorem D1.1 — Bipolar Closure Alone Is Vacuous

**Theorem D1.1 (Vacuity of Static Bipolarity).** *Let $\Omega \subset \mathbb{R}^d$ be ANY compact convex set containing an interior point (for instance, a classical simplex, an $n$-gon, a Euclidean ball, a hypercube, or any arbitrary polyhedral slice), embedded at height $1$ in $V = \mathbb{R}^{d+1}$ via $C(\Omega) = \{ \lambda (\omega, 1) : \lambda \ge 0, \omega \in \Omega \}$ and $u(\omega, t) = t$. Then:*
1. *(Fenchel–Bipolarity):* $(C(\Omega)^*)^* = C(\Omega)$.
2. *(Trivial single-system NRH):* Setting $\mathcal{E}_{\text{cone}} := C(\Omega)^*$ produces a mathematically consistent single-system GPT obeying NRH with state space $\Omega$.
3. *(Composite vacuity via $\otimes_{\min}$ or $\otimes_{\max}$):* Even for two systems, setting $C_{AB} := C_A \otimes_{\min} C_B$ (with $\mathcal{E}_{AB} = C_A^* \otimes_{\max} C_B^*$) OR $C_{AB} := C_A \otimes_{\max} C_B$ (with $\mathcal{E}_{AB} = C_A^* \otimes_{\min} C_B^*$) yields exact dual pairs $(C_{AB}^*)^* = C_{AB}$ obeying static bipolarity and single-step NRH—without fixing quantum correlations.*

*Proof.* Since $C(\Omega)$ is closed and convex, the Fenchel–Moreau / Farkas–Minkowski bipolar theorem gives $(C^*)^* = C$ identically. For composites, $C_A \otimes_{\min} C_B$ is closed and convex (as the conical hull of the compact product base $\Omega_A \times \Omega_B$ not containing $0$), hence $(C_A^* \otimes_{\max} C_B^*)^* = ((C_A \otimes_{\min} C_B)^*)^* = C_A \otimes_{\min} C_B$. Conversely, $C_A \otimes_{\max} C_B = (C_A^* \otimes_{\min} C_B^*)^*$, so its dual cone is $C_A^* \otimes_{\min} C_B^*$. In particular, for the Boxworld gbit cone $C_\square$, $C_\square \otimes_{\max} C_\square$ generates all $(2,2,2,2)$ nonsignalling boxes including PR boxes ($S = 4$), while obeying $(C_{AB}^*)^* = C_{AB}$ and static NRH! $\square$

---

## 3. Theorem D1.2 — Comparative Classification Across Physical and Non-Quantum Models

Because bipolarity ($C^{**} = C$) holds for every regular cone, sharper algebraic duality notions are required:
- **Weak self-duality:** There exists an invertible linear isomorphism $\Phi: V \xrightarrow{\sim} V^*$ such that $\Phi(C) = C^*$.
- **Strong self-duality (SSD):** There exists a symmetric positive-definite inner product $G: V \xrightarrow{\sim} V^*$ ($\langle x, G y \rangle = \langle y, G x \rangle$, $\langle x, G x \rangle > 0$ for $x \neq 0$) such that $G(C) = C^*$.

Our verification script [`experiments/phase_d_adversarial_models.py`](../experiments/phase_d_adversarial_models.py) checks five concrete models:

| Model | Cone & Dimension | Strong Self-Duality | Local Tomography ($V_{AB} = V_A \otimes V_B$) | Composite Distinction |
|---|---|---|---|---|
| **Classical Probability ($\mathcal{L}$)** | Simplices $\Delta_d \subset \mathbb{R}^d$ | **Yes** ($C = C^*$) | **Yes** ($\dim 2 \times 2 = 4$) | $\Delta_d \otimes_{\min} \Delta_d = \Delta_d \otimes_{\max} \Delta_d$: zero entanglement |
| **Boxworld ($\mathcal{NS}$)** | Square gbit $C_\square \subset \mathbb{R}^3$ | **No** (proven below!) | **Yes** ($\dim 3 \times 3 = 9$) | $\otimes_{\max}$ has 24 rays (deg 12 & 8) vs 16 facets |
| **Real Quantum ($\mathbb{R}$-QT)** | $\operatorname{Sym}_+(\mathbb{R}^d)$ ($\dim = \frac{d(d+1)}{2}$) | **Yes** (Frobenius trace) | **No** ($10 > 3 \times 3 = 9$) | $\rho_\pm = \frac{1}{4}(I_4 \pm \frac{1}{2}\sigma_y \otimes \sigma_y)$ indistinguishable locally |
| **Complex Quantum ($\mathbb{C}$-QT)** | $\operatorname{Herm}_+(\mathbb{C}^d)$ ($\dim = d^2$) | **Yes** (Hilbert–Schmidt) | **Yes** ($16 = 4 \times 4$) | Entangling continuous unitaries (CNOT); $\mathcal{Q}$ |
| **Spin Factors ($L_n$)** | Lorentz ball cones $\dim = n+1$ | **Yes** (Minkowski flip) | Fails associative composite closure for $n \ge 4$ | Only $n = 3$ recovers qubit $\mathbb{C}^2$ |

### 3.1 Algebraic Proof That Boxworld ($C_\square$) Is Never Strongly Self-Dual
Let $r_0=(1,1,1), r_1=(1,1,-1), r_2=(1,-1,-1), r_3=(1,-1,1)$ be the four extremal rays of the gbit cone $C_\square \subset \mathbb{R}^3$ in cyclic order, satisfying the affine parallelogram identity $r_0 + r_2 = r_1 + r_3 = (2,0,0)$. Its four facets vanish on the four adjacent pairs $\{0,1\}, \{1,2\}, \{2,3\}, \{3,0\}$.

Suppose for contradiction that a symmetric positive-definite matrix $G \succ 0$ satisfies $G(C_\square) = C_\square^*$. Then $G$ induces a bijection $\sigma$ mapping each ray $r_i$ to one of the four facets $F_{\sigma(i)}$ such that:
- $r_i \notin F_{\sigma(i)}$ (since $r_i^\top G r_i > 0$), and
- $r_j^\top G r_i = 0 \iff r_i^\top G r_j = 0$ (symmetry of $G$).

Hence the zero-orthogonality relation forms a loopless $2$-regular graph on $\{0,1,2,3\}$—a $4$-cycle—whose vertex neighborhoods are square facets $\{0,1\}, \{1,2\}, \{2,3\}, \{3,0\}$. Checking all three $4$-cycles on $\{0,1,2,3\}$:
1. $(0,1,2,3)$ gives non-facet neighborhoods $\{1,3\}, \{0,2\}$.
2. $(0,1,3,2)$ forces $\langle r_0, r_1 \rangle_G = \langle r_0, r_2 \rangle_G = \langle r_1, r_3 \rangle_G = \langle r_2, r_3 \rangle_G = 0$. Pairing $r_0 + r_2 = r_1 + r_3$ with $r_0$ and $r_3$ gives $\langle r_0, r_0 \rangle_G = \langle r_3, r_0 \rangle_G$ and $\langle r_0, r_3 \rangle_G = \langle r_3, r_3 \rangle_G$, whence $\|r_0 - r_3\|_G^2 = 0$ despite $r_0 \neq r_3$, contradicting $G \succ 0$.
3. $(0,2,1,3)$ similarly forces $\|r_2 - r_3\|_G^2 = 0$, contradicting $G \succ 0$.

Therefore **$C_\square$ fails strong self-duality under every inner product** (reproducing Barker & Foran 1976; confirmed computationally in [`phase_d_adversarial_models.py`](../experiments/phase_d_adversarial_models.py)).

### 3.2 Explicit Counterexample to Local Tomography in Real Quantum Theory ($\mathbb{R}$-QT)
Consider two rebits ($\operatorname{Sym}_+(\mathbb{R}^4)$, $\dim = 10 > 3 \times 3 = 9$) and the two real symmetric full-rank density matrices:
$$\rho_\pm := \frac{1}{4}\!\left(I_4 \pm \frac{1}{2}(i\sigma_y) \otimes (i\sigma_y)\right) = \frac{1}{4}\!\left(I_4 \mp \frac{1}{2}\sigma_y \otimes \sigma_y\right).$$
Both $\rho_+, \rho_-$ have strictly positive eigenvalues $\{1/8, 3/8\}$ and trace $1$, with $\|\rho_+ - \rho_-\|_F = 1/2 > 0$. Yet over all $3 \times 3 = 9$ spanning real symmetric product observables $M_A \otimes M_B$ ($M_A, M_B \in \{I_2, \sigma_x, \sigma_z\}$), $\operatorname{Tr}((M_A \otimes M_B)(\rho_+ - \rho_-)) = 0$ identically. Thus Real QT violates local tomography.
