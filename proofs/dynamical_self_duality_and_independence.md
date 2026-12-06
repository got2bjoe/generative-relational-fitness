# Phase E2 — Axiomatic Independence & the Dynamical Self-Duality Boundary

In plain English: Phase D gave complex quantum mechanics five rules (`RCA-1` through `RCA-5`). In Phase E2, we test two foundational questions without pulling in Hilbert spaces as premises:
1. Are the five rules genuinely independent, or can one rule be squeezed out of the others?
2. Can **Strong Self-Duality** (`RCA-3`, symmetric matching between states and yes/no tests) emerge automatically from dynamics (`RCA-5` / continuous mobility), instead of being stamped in by hand?

All claims below are verified symbolically and algebraically in [`experiments/phase_e_rca_reduction.py`](../experiments/phase_e_rca_reduction.py).

---

## 1. Strict Distinction: 4D Cartesian Bidisk vs. 8D Minimal Tensor Product

First, per Phase E methodological requirements, we keep two non-equivalent bipartite constructions strictly separated:
1. **4D Cartesian Bidisk Cone** $C(\mathbb{D}_2 \times \mathbb{D}_2) \subset \mathbb{R}^5$:
   $$C = \{(t, x_1, x_2, y_1, y_2) \in \mathbb{R}^5 : t \ge \sqrt{x_1^2 + x_2^2},\; t \ge \sqrt{y_1^2 + y_2^2}\},$$
   with normalized state base $\Omega = \mathbb{D}_2 \times \mathbb{D}_2$ (dim `4`) and non-separable dual cone
   $$C^* = \{(s, u_1, u_2, v_1, v_2) \in \mathbb{R}^5 : s \ge \sqrt{u_1^2 + u_2^2} + \sqrt{v_1^2 + v_2^2}\}.$$
2. **8D Normalized Minimal Tensor Product of Two Rebits** $C_{\min} = L_2 \otimes_{\min} L_2 \subset \mathbb{R}^9$:
   $$C_{\min} = \operatorname{conv}\{ v(\alpha) \otimes w(\beta) : v(\alpha) = (1, \cos\alpha, \sin\alpha),\; w(\beta) = (1, \cos\beta, \sin\beta) \} \subset \mathbb{R}^9,$$
   with normalized base $\Omega_{\min}$ of affine dimension `8` and dual cone $C_{\max} = L_2 \otimes_{\max} L_2 = \{M \in \mathbb{R}^{3\times 3} : v(\alpha)^\top M w(\beta) \ge 0\;\forall \alpha, \beta\}$.

*Warning:* Observing merely that $C_{\min} \neq C_{\max}$ under the Euclidean inner product $I_9$ is **not** enough to refute Strong Self-Duality (`RCA-3`), which asks whether **there exists any** positive-definite linear isomorphism $G \succ 0$ mapping $C$ onto $C^*$. Below we rule out **every** invertible linear map $G \in GL(n, \mathbb{R})$ (not merely $I$) for **both** constructions via linear-isomorphism-invariant exposed-face dimensions!

---

## 2. Two Disproofs: Single-State Continuous Mobility (`RCA-5`) Does NOT Imply Strong Self-Duality (`RCA-3`)

### Theorem E2.1 — No $G \in GL(5, \mathbb{R})$ Maps the 4D Bidisk Cone $C(\mathbb{D}_2 \times \mathbb{D}_2)$ Onto $C^*$
1. **(`RCA-5` Holds):** $SO(2) \times SO(2) \subset \operatorname{Aut}_0(C, u)$ acts continuously and transitively on the pure state boundary $\operatorname{ext}(\Omega) \cong S^1 \times S^1$.
2. **(`RCA-3` Fails Under All $G \in GL(5, \mathbb{R})$):**
   - For any extremal ray $r_0 = (1, 1, 0, 1, 0) \in C$, its exposed dual face in $C^*$ is $\{(a+b, -a, 0, -b, 0) : a,b \ge 0\}$, of **dimension `2`** (and $\operatorname{ext}(\Omega^*) \cong S^1 \sqcup S^1$ is disconnected).
   - For any extremal ray $e_0 = (1, -1, 0, 0, 0) \in C^*$, its exposed dual face in $C$ is $\{(t, t, 0, y_1, y_2) : y_1^2 + y_2^2 \le t^2\}$, of **dimension `3`**.
   - Every invertible linear isomorphism $G : C \to C^*$ induces an order-isomorphism of exposed-face lattices via $(F, F^\perp)$ preserving linear span dimension. Since `2 != 3`, no $G \in GL(5, \mathbb{R})$ (and hence no $G \succ 0$) can satisfy $G(C) = C^*$. $\square$

### Theorem E2.2 — No $G \in GL(9, \mathbb{R})$ Maps $C_{\min} = L_2 \otimes_{\min} L_2$ Onto $C_{\max} = L_2 \otimes_{\max} L_2$
1. **(`RCA-5` Holds):** $SO(2) \times SO(2)$ acts continuously and transitively on all extremal rays $\{v(\alpha) \otimes w(\beta)\}$ of $C_{\min}$.
2. **(`RCA-3` Fails Under All $G \in GL(9, \mathbb{R})$):**
   - Consider $M_I = \operatorname{diag}(1, 1, 1) \in C_{\max}$, where $v(\alpha)^\top M_I w(\beta) = 1 + \cos(\alpha - \beta) \ge 0$ vanishes on the circle $\beta = \alpha + \pi$.
   - Exact SymPy solution of the first- and second-order vanishing equations $f(\alpha) = 0$ and $\partial_\beta f(\alpha, \alpha+\pi) = 0$ yields a **1-dimensional** nullspace $\operatorname{span}\{M_I\}$, proving $M_I$ is an **extremal ray** of $C_{\max}$. Its exposed dual face in $C_{\min}$ is spanned by $\{v(\alpha) \otimes w(\alpha+\pi)\}$, of **dimension `5`**.
   - By contrast, at any extremal ray $r_0 = v(0) \otimes w(0)$ of $C_{\min}$ (all equivalent by $SO(2)\times SO(2)$), `phase_e_rca_reduction.py` exhibits **6 linearly independent** elements of $C_{\max}$ annihilating $r_0$ (including rank-1 edges plus $\operatorname{diag}(1,-1,1)$ and $\operatorname{diag}(1,-1,-1)$), proving every extremal ray of $C_{\min}$ has an exposed dual face in $C_{\max}$ of **dimension $\ge 6$** (`6 != 5`).
   - Therefore no $G \in GL(9, \mathbb{R})$ (and hence no $G \succ 0$) maps $C_{\min}$ onto $C_{\max}$. $\square$

---

## 3. Exact Threshold for Dynamical Self-Duality (Sufficient vs. Necessary)

- **Why `RCA-5` fails while Müller–Ududec (2012) succeeds:** Single-state transitivity (`RCA-5`) moves single pure points around $\operatorname{ext}(\Omega)$, which leaves asymmetric dual shapes untouched (Bidisk and $L_2 \otimes_{\min} L_2$). Strengthening transitivity to **2-frame / bit-symmetry** (every pair of perfectly distinguishable pure states can be mapped reversibly to every other pair) + No-Restriction (`RCA-1`) gives Müller & Ududec's (2012, *PRL* 108) theorem: Haar averaging over the connected group produces $G_{\text{Haar}} = \int_{\mathcal{G}} g^\top g\, d\mu(g) \succ 0$, which dynamically enforces $G(C) = C^*$ (verified directly via the tetrahedral $A_4 \subset SO(3)$ 2-design on the Bloch cone $L_3$).
- **Theorem E2.3 (Bit-Symmetry Is NOT Necessary for `RCA-3`):** Take the direct-sum superselection cone $C = \mathbb{R}_+ \oplus L_3 \subset \mathbb{R}^5$ (normalized dim `4`, or $\Delta_2 \oplus L_3 \subset \mathbb{R}^6$). Under $G = I$, $G(C) = C^*$ identically (**passes `RCA-3`**), yet $\operatorname{ext}(\Omega)$ is the disconnected union of isolated classical vertex/vertices and a continuous 2-sphere $S^2$, so **both `RCA-5` and bit-symmetry fail**.

---

## 4. Separating Static Entanglement from Reversible Entangling Dynamics (`RCA-2`)

- **Pentagon Cone $C_5 \subset \mathbb{R}^3$** (Barker & Foran 1976): Exact SymPy verification proves $G_5 = \operatorname{diag}(1, \sqrt{5}-1, \sqrt{5}-1) \succ 0$ maps $C_5$ onto $C_5^*$ (`r_k^\top G_5 r_{k\pm 2} = 0`, passing **`RCA-3`**; notice the Haar average of $D_5$ gives $I_3 \neq G_5$, showing why discrete symmetry alone does not select $G_5$ automatically!). Furthermore, via Aubrun–Lami–Palazuelos–Plávala (2021), we exhibit explicit **static bipartite entanglement**: $W_{\text{ent}} = \operatorname{diag}(1, (\sqrt{5}-1)^{-1}, (\sqrt{5}-1)^{-1}) \in C_5 \otimes_{\max} C_5$ violates separable witness $M_{\text{wit}} = \operatorname{diag}(1, -1, -1) \in (C_5 \otimes_{\min} C_5)^*$ by $(1-\sqrt{5})/2 \approx -0.6180 < 0$. Yet $\operatorname{Aut}(C_5) = D_5$ is finite of order 10, so **`RCA-2` and `RCA-5` both fail**.
- **Composite `RCA-1` + Composite `RCA-3` + Non-Classicality $\implies$ Static Entanglement** (Aubrun et al. 2021), **NOT** continuous reversible entangling dynamics (`RCA-2`).
- **Euclidean Spin Factors $L_d$ ($d=2,3,4,5$):** Every single $L_d$ satisfies `RCA-3` ($I_{d+1}$) and `RCA-5` ($SO(d)$), yet under `RCA-4` (local tomography) + `RCA-1`, Masanes–Müller (2011) / Dakic–Brukner (2011) show only $d = 3$ ($\mathbb{C}$-qubit) supports continuous reversible entangling bipartite transformations (`RCA-2`).

---

## 5. Expanded 12-Model Independence Table

| Model | RCA-1 (Comp. NRH) | RCA-2 (Rev. Entangling) | RCA-3 (Strong Self-Duality) | RCA-4 (Local Tomography) | RCA-5 (Cont. Pure Transitivity) | Role in Independence Proof |
|---|---|---|---|---|---|---|
| **1. Classical ($\Delta_d$)** | Pass | **Fail** | Pass | Pass | **Fail** | Eliminated by RCA-2 or RCA-5 |
| **2. Boxworld ($C_\square$)** | Pass | **Fail** | **Fail** | Pass | **Fail** | Non-SSD + finite sym; PR boxes blocked (`deg 12 != 8`) |
| **3. Pentagon ($C_5$)** | Pass | **Fail** | **Pass** ($G_5$) | Pass | **Fail** | Has SSD & static entanglement, fails RCA-2/RCA-5 |
| **4. Superselection ($\mathbb{R}_+ \oplus L_3$)** | Pass | **Fail** | **Pass** ($I_5$) | Pass | **Fail** | Separates RCA-3 from bit-symmetry / RCA-5 |
| **5. 4D Bidisk $C(\mathbb{D}_2\times\mathbb{D}_2)$** | Pass | **Fail** | **Fail** (`GL(5)`) | **Fail** | **Pass** | Separates RCA-5 from RCA-3 (dim `2 != 3`) |
| **6. 8D Minimal $L_2 \otimes_{\min} L_2$** | **Fail** ($\otimes_{\min}\neq\otimes_{\max}$) | **Fail** | **Fail** (`GL(9)`) | Pass | **Pass** | Separates RCA-5+RCA-4 from RCA-3 (dim `5 < 6`) |
| **7. Spin Factors $L_d$ ($d\neq 3$)** | Pass (1-sys) | **Fail** (LT comp.) | Pass | Pass | Pass | Isolates $d=3$ ($\mathbb{C}$-QT) via LT continuous entangling |
| **8. Real QT ($\mathbb{R}$-QT)** | Pass | Pass | Pass | **Fail** | Pass | Isolates **RCA-4** ($\sigma_y\otimes\sigma_y$, dim `10 > 9`) |
| **9. Almost-Quantum ($\tilde{\mathcal{Q}}$)** | **Fail** (`-0.00304`) | N/A | N/A | N/A | N/A | Isolates **RCA-1** (Sainz et al. 2018) |
| **10. Marginal $\mathrm{GW}_1^{\text{marg}}$** | **Fail** (`-1/10`) | N/A | **Fail** ($C_\square$) | Pass | N/A | Isolates **RCA-1** (Phase D Theorem D3.1) |
| **11. Sim. $\mathrm{GW}_1^{\text{sim}}$ ($m\le 3$)** | Pass ($=\mathcal{L}$) | **Fail** | Pass | Pass | **Fail** | Collapses to classical at $m \le 3$ (Theorem E1.1) |
| **12. Complex QT ($\mathbb{C}$-QT)** | **Pass** | **Pass** | **Pass** | **Pass** | **Pass** | **Unique survivor among benchmark models** |
