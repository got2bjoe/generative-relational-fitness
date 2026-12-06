# Dynamical Symmetry and the Limits of Strong Self-Duality

**Author:** Joseph Michael Garrity (Independent Scholar, ORCID: `0009-0001-7569-1964`)  
**Status:** Working mathematical research manuscript — **not peer-reviewed, not submitted for publication**.  
**Rights:** All Rights Reserved (`papers/` manuscript scope; see `LICENSE_PENDING.md`).

---

## Abstract

We clarify the exact logical and geometric relationship between continuous pure-state transitivity, two-frame bit-symmetry, strong self-duality (SSD), static entanglement, and continuous reversible entangling dynamics in finite-dimensional generalized probabilistic theories (GPTs). First, we prove across *all* invertible linear maps $G \in GL(n, \mathbb{R})$—not merely the Euclidean identity—that continuous pure-state transitivity (`RCA-5`) does **not** imply strong self-duality (`RCA-3`): both the 4D Cartesian bidisk cone $C(\mathbb{D}_2\times\mathbb{D}_2) \subset \mathbb{R}^5$ (exposed dual face dimensions `2 != 3`) and the 8D normalized minimal tensor product of two rebits $L_2 \otimes_{\min} L_2 \subset \mathbb{R}^9$ (exact SymPy tangent tightening `dim == 6 != 5`) pass `RCA-5` via $SO(2)\times SO(2)$ while admitting zero $GL(n,\mathbb{R})$ self-dualizing isomorphisms. Second, we show via $\mathbb{R}_+ \oplus L_3$ that Müller–Ududec bit-symmetry is sufficient (with NRH) but not necessary for SSD. Third, we prove with the regular pentagon cone $C_5$ that NRH + SSD + non-classicality yield static entanglement (`tr(M_wit W_ent) = (1 - sqrt(5))/2 < 0`) without continuous dynamics. Fourth, we prove system-wide independence of `RCA-5` from `{RCA-1..4}` using the Quantum–Classical Hybrid $C^*$-algebra $\mathcal{A} = \mathbb{C} \oplus M_2(\mathbb{C})$.

---

## 1. Six-Subtier Separation & Exact Linear-Invariant Proofs

Distinguish sharply between geometric cone bipolarity ($C^{**}=C$, universal Fenchel–Minkowski), physical No-Restriction (`RCA-1`, $\mathcal{E}_{\text{phys}} = C^*$), Strong Self-Duality ($\exists G \succ 0,\; G(C) = C^*$), and dynamically preserved pairing ($T^\top G T = G$ under continuous entangling group).

### Theorem 1 ($GL(5,\mathbb{R})$ Refutation on the 4D Bidisk)
Every extremal ray of $C(\mathbb{D}_2\times\mathbb{D}_2) \subset \mathbb{R}^5$ has exposed dual face dimension `2` in $C^*$ (whose pure boundary is disconnected $S^1 \sqcup S^1$), whereas every extremal ray of $C^*$ has exposed dual face dimension `3` in $C$. Since invertible linear isomorphisms preserve exposed-face linear span dimension, no $G \in GL(5, \mathbb{R})$ maps $C$ onto $C^*$.

### Theorem 2 ($GL(9,\mathbb{R})$ Refutation on 8D $L_2 \otimes_{\min} L_2$)
$M_I = \operatorname{diag}(1,1,1)$ has 1-dimensional 2nd-order vanishing nullspace in $C_{\max} = L_2 \otimes_{\max} L_2$, making $M_I$ an extremal ray with exposed dual face dimension `5` in $C_{\min}$. Conversely, every product extremal ray $v(\alpha) \otimes w(\beta)$ of $C_{\min}$ annihilated by $M \in C_{\max}$ enforces exactly `3` linearly independent tangent equations ($f=0, \partial_\alpha f=0, \partial_\beta f=0$) in $\mathbb{R}^9$, giving $\dim \le 9 - 3 = 6$, matched by `6` explicit linearly independent matrices in $C_{\max}$. Since `6 != 5`, no $G \in GL(9, \mathbb{R})$ maps $C_{\min}$ onto $C_{\max}$.

### Theorem 3 (Necessity & Independence Separations)
1. **Converse Countermodel to Bit-Symmetry:** $\mathbb{R}_+ \oplus L_3 \subset \mathbb{R}^5$ satisfies exact $I_5(C) = C^*$ (`RCA-3`) while failing bit-symmetry and `RCA-5` ($\{p_0\} \sqcup S^2$).
2. **Static Entanglement Without Continuous Dynamics ($C_5$):** SymPy proves $G_5 = \operatorname{diag}(1, \sqrt{5}-1, \sqrt{5}-1) \succ 0$ maps $C_5$ onto $C_5^*$, and $W_{\text{ent}} = \operatorname{diag}(1, (\sqrt{5}-1)^{-1}, (\sqrt{5}-1)^{-1}) \in C_5 \otimes_{\max} C_5$ violates separable witness $\operatorname{diag}(1,-1,-1)$ by `(1-sqrt(5))/2`, while $\operatorname{Aut}(C_5) = D_5$ is finite and $D_5$-Haar averaging gives $I_3 \neq G_5$.
3. **System-Wide Independence of `RCA-5` ($\mathbb{C} \oplus M_2(\mathbb{C})$):** Passes system-wide `RCA-1..4` across $\mathcal{A}^{\otimes n}$ (`dim 25 = 5x5`, CNOT marginal purity `0.50`, Hilbert–Schmidt SSD) and fails only `RCA-5` (noting that ideal classical measurement projections would reintroduce $\Delta_2$ if closed under sub-objects).

---

## 2. Reproduction & Prior-Art Audit

```bash
python3 -m unittest  # N/A; run via repository scripts:
python experiments/phase_e_rca_reduction.py
python experiments/phase_f_audit_and_quotients.py
python experiments/phase_g_invariance_analysis.py
```

- **Prior Art:** **Barker & Foran (1976)** classified polygon self-duality; **Koecher (1957)–Vinberg (1960)** classified homogeneous symmetric cones; **Müller & Ududec (2012, *PRL* 108, 130401)** proved bit-symmetry + NRH suffices for SSD; **Masanes & Müller (2011)** and **Barnum, Müller, & Ududec (2014)** isolated complex quantum theory via continuous reversible locally tomographic dynamics; **Aubrun, Lami, Palazuelos, & Plávala (2021)** proved $\otimes_{\min} \neq \otimes_{\max}$ for all non-classical cones. Our contribution is the explicit `GL(5)`/`GL(9)` exposed-face dimension refutations separating single-state transitivity (`RCA-5`) from bit-symmetry and the explicit finite-dimensional $\mathbb{C}\oplus M_2(\mathbb{C})$ independence audit.
