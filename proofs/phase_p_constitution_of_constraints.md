# Formal Proofs: Phase P — The Constitution of Physical Constraints

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Governing Charter:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](../docs/FOUNDATIONAL_RESEARCH_CHARTER.md) (strictly secular mathematical and philosophical terminology; all earlier manuscripts, Phase A–O proofs, and dual-scope licenses remain untouched).  
**Machine-Checked Kernel Modules:** [`lean/GRF/QuantitativeConstitution.lean`](../lean/GRF/QuantitativeConstitution.lean), [`lean/GRF/PrincipleConstitution.lean`](../lean/GRF/PrincipleConstitution.lean), [`lean/GRF/AdversarialReconstruction.lean`](../lean/GRF/AdversarialReconstruction.lean).  
**Pure-Stdlib Rational Verifier:** [`experiments/phase_p_constitution_audit.py`](../experiments/phase_p_constitution_audit.py) → [`experiments/phase_p_results.json`](../experiments/phase_p_results.json).

---

## P1 — Constitution of Quantitative Structure

### Question
Which parts of quantitative structure (additivity, unique complements, unbounded counting accumulation, and real-valued embedding) can be derived from qualitative conditions of coherent, consequential, and further relational participation, and which axioms must be supplied independently?

### Formal Setup (`QualOrdMonoid`)
Let `(α, 0, ⊕, ≤, <)` be a commutative ordered monoid representing relational compositions and distinguishability (`QualOrdMonoid` in `GRF.QuantitativeConstitution`), without assuming fields, real numbers, or scalar probabilities:
- **P1a (Weak Monotonicity):** $x \le y \implies x \oplus z \le y \oplus z$.
- **P1b (Cancellation):** $a \oplus x = a \oplus y \implies x = y$.
- **P1c (Strict Right-Monotonicity):** $x < y \implies x \oplus z < y \oplus z$.
- **P1d (Archimedean Comparability):** For every $0 < a$ and $b$, there exists $n \in \mathbb{N}$ such that $b \le n \cdot a$.

### Theorem P1.1 & Counterexample CE16 (`p1_ce16_weak_monotonicity_admits_idempotent_collapse`)
- **Statement:** Qualitative distinguishability (`false < true`) together with associative, commutative, weakly monotone aggregation (`P1a`) admits Boolean idempotent collapse (`boolQualMonoid` with `⊕ = ||`):
  $$\mathrm{nsmul}\,(n+1)\,\mathrm{true} = \mathrm{true} \quad \forall n \in \mathbb{N}, \qquad \mathrm{true} \oplus \mathrm{false} = \mathrm{true} \oplus \mathrm{true}.$$
- **Meaning:** Weak monotonicity allows alternatives to saturate (`1 || 1 = 1`) and prevents two mutually consistent parts of a whole from determining unique complements.

### Theorem P1.2 (`p1_idempotent_blocks_cancellation` & `p1_cancellation_forces_unique_additive_complement`, `0` axioms)
- If $a$ is left-cancellative and idempotent ($a \oplus a = a$), then $a = 0$.
- Left-cancellation uniquely fixes compositional complements: $a \oplus b_1 = u \land a \oplus b_2 = u \implies b_1 = b_2$.

### Theorem P1.3 (`p1_strict_monotonicity_forces_non_idempotent_accumulation`, `0` axioms)
- Strengthening `P1a` to strict consequential difference under composition (`P1c`, $x < y \implies x \oplus z < y \oplus z$) for any positive element $0 < a$ constructively derives:
  1. Non-idempotence: $a < a \oplus a$ and $a \oplus a \ne a$;
  2. Strict cumulative escalation: $\mathrm{nsmul}\, n\, a < \mathrm{nsmul}\,(n+1)\, a$ for every $n \in \mathbb{N}$;
  3. Order-monotone injective embedding $\mathbb{N} \hookrightarrow \alpha$ via $\mathrm{nsmul}\, m\, a = \mathrm{nsmul}\, n\, a \implies m = n$ (proved constructively via `Nat.lt_trichotomy` with `0` `Classical.choice`).

### Counterexample CE17 (`p1_ce17_strict_cancellative_admits_non_archimedean`)
- **Statement:** Lexicographic `lexQualMonoid` on $\mathbb{N} \times \mathbb{N}$ satisfies BOTH strict right-monotonicity (`P1c`) AND full left-cancellation (`P1b`), yet $(0, 1) > (0, 0)$ satisfies $\mathrm{nsmul}\, n\,(0,1) = (0,n) < (1,0)$ for every $n \in \mathbb{N}$.
- **Implication (Hölder 1901; Aczél 1966; Knuth–Skilling 2012):** Strict consequential composition constitutively derives discrete non-idempotent counting ($\mathbb{N} \hookrightarrow \alpha$) and unique complements, whereas homomorphism into $(\mathbb{R}, +)$ strictly requires **Archimedean comparability (`P1d`)** as an independent premise, and Hilbert/Born geometry requires further convex/symmetry postulates.

---

## P2 — Constitutive Relationships: All-Dimension Jordan Local Tomography

### Question
Why do Compositional NRH, Local Tomography, Strong Self-Duality, and Reversible Entangling separate Real, Complex, and Quaternionic quantum frameworks across all finite dimensions?

For a rank-$n$ Euclidean Jordan-type state cone of real division-algebra degree $r \in \{0, 1, 2, 4\}$ (`0` Classical, `1` Real QT, `2` Complex QT, `4` Quaternionic QT), the state-space affine/cone dimension is:
$$K_r(n) = n + \frac{r\,n(n-1)}{2}, \qquad 2K_r(n) = n\big(rn + 2 - r\big).$$

### Theorem P2.1 (`p2_jordan_local_tomography_identity`)
For ALL integers $r, n_A, n_B$:
$$\big(2K_r(n_A)\big)\big(2K_r(n_B)\big) - 2\big(2K_r(n_A n_B)\big) = n_A n_B \, r (r - 2)(n_A - 1)(n_B - 1).$$

### Theorem P2.2 (`p2_jordan_local_tomography_iff_complex` + All-Dimension Corollaries)
For every non-classical degree $r \ge 1$ and every composite pair $n_A, n_B \ge 2$:
$$K_r(n_A)\,K_r(n_B) = K_r(n_A n_B) \iff r = 2.$$
Verified in Lean 4 (`GRF.PrincipleConstitution`, choice-free) and cross-checked in Python across $r \in \{0..4\}$ and $n_A, n_B \in \{2..6\}$:
- **Classical (`r = 0`, `p2_classical_simplex_local_tomography_all_dims`):** defect $= 0$ for all $n_A, n_B$.
- **Real QT (`r = 1`, `p2_real_qt_holistic_surplus_all_dims`):** strict holistic surplus $K_1(n_A)K_1(n_B) < K_1(n_A n_B)$ in every composite dimension (`-1` on $2\times 2$, `-9` on $3\times 3$, `-36` on $4\times 4$).
- **Complex QT (`r = 2`):** exact zero defect (`0, 0, 0`) in every dimension.
- **Quaternionic QT (`r = 4`, `p2_quaternionic_qt_dimensional_deficit_all_dims`):** strict local-product surplus / global deficit $K_4(n_A n_B) < K_4(n_A)K_4(n_B)$ (`+8` on $2\times 2$, `+72` on $3\times 3$, `+288` on $4\times 4$; Báez 2012; Barnum–Müller–Ududec 2014).

---

## P3 — Adversarial Physical Reconstruction & Counterexamples (`CE18–CE19`)

### Counterexample CE18: Superselected Complex QT (`p3_ce18_superselected_cqt_beats_po3_po4_po5_and_ssd`)
Consider the direct-sum superselected complex GPT $\mathbb{C}\text{-QT}_{\text{super}} := \mathrm{Herm}_2(\mathbb{C})_+ \oplus \mathrm{Herm}_2(\mathbb{C})_+$, with single-system dimension $K_1 = 4 + 4 = 8$ and composite dimension $K_2 = 16 \times 4 = 64 = 8 \times 8$.
1. It satisfies **P1 quantitative conservation**, **P2 NRH**, **P3 Strong Self-Duality**, **P4 Local Tomography**, and **P5 Continuous Reversible Entangling** inside each pure block $(i, j)$.
2. Yet every single-sector pure bipartite state has its subsystem-$A$ marginal confined to one block (`m_0 = 0` or `m_1 = 0`).
3. Consequently, the normalized cross-sector mixed state `(1/2, 1/2)` (integer-scaled `(1, 1)`) admits **zero pure bipartite purification**, failing both **P6 Connected Pure-State Transitivity** and **P7 Purification** (Chiribella–D'Ariano–Perinotti 2011; Masanes–Müller 2011).

### Counterexample CE19: Spekkens' Restricted-Effect Octahedron Model (`p3_ce19_restricted_effect_octahedron_breaks_nrh_and_ssd`)
Using exact Gaussian elimination over $\mathbb{Q}$ (`rank_rat`) and `0`-choice Lean 4 proofs (`AdversarialReconstruction.lean`):
1. The $6$ pure 1-ebit epistemic states span $K_1 = 4$, and all $60$ pure 2-ebit states ($36$ product $+ 24$ correlated) span $K_2 = 16 = 4 \times 4$, matching the $16$-dimensional product-effect span (**Local Tomography passes**).
2. Symplectic ontic CNOT (`cnot_ontic`) is a discrete reversible involution taking the product epistemic state $\{(0,0),(0,1),(3,0),(3,1)\}$ to the non-factorizable correlated state $\{(0,0),(1,1),(2,3),(3,2)\}$.
3. Yet the dual effect ray `cubeCorner = (1, 1, 1, 1)` satisfies $0 \le \langle r_i, c\rangle \le 2$ for all $6$ octahedron rays while lying strictly outside the state/effect cone via the Farkas functional $\ell(t,x,y,z) = x+y+z-t$ ($\ell(\text{cone}) \le 0 < 2 = \ell(c)$), refuting **NRH** (`E_oct ⊊ C_oct*`) and **SSD** (`6 ≠ 8` extremal rays).

### Fermionic Quantum Theory (`F-QT`) & 13-Model Comparison
Following D'Ariano, Manessi, Perinotti, and Tosini (2014), parity-superselected Fermionic QT satisfies `P1`, `P2 (NRH)`, `P3 (SSD)`, `P5 (parity-preserving entangling)`, and `P7 (Purification)`, while failing `P4 (Local Tomography)` and `P6 (Connected Pure-State Transitivity)`. Thus:
- `P1 + NRH + SSD + LT + ContRevEntangling` selects `['C-QT', 'C-QT_super']` (`CE18`).
- `P1 + NRH + SSD + ContRevEntangling + Purification` (without `LT`) selects `['C-QT', 'R-QT', 'F-QT']`.
- Adding `P6 (Connected Pure-State Transitivity)` without `LT` narrows to `['C-QT', 'R-QT']`.
- Requiring `P1 + NRH + SSD + LT + ContRevEntangling` together with either `P6` or `P7` uniquely isolates **`['C-QT']`**.

---

## P4 — Scientific Consequences & Primary-Source Literature Audit

All Phase G/H/O benchmarks sort cleanly by minimum algebraic requirement into four tiers (`Q0` qualitative/DAG cross-copy collapse `339/1331` vs `0/1331` and $m_{\text{crit}}(k) \ge k+2$; `Q1` P1 conservation + linear NRH $W = -1/10$ and `GW_2 = 0`; `Q2` quadratic PSD $\operatorname{tr}(Z_{\text{int}} G_1(P^*)) = -18 < 0$, $P_{\text{AQ-IC}}$, and Tsirelson $v_Q^2 = 1/2$; `Q3` irreducible $\mathbb{C}$-QT via $r=2$ local tomography and `CE18`).

**Strict Novelty vs. Literature Attribution:**
- **Primary Literature Reproduced / Contextualized:** Hölder (1901) & Aczél (1966) ordered monoids; Knuth–Skilling (2012) foundations of probability; Hardy (2001), Masanes–Müller (2011), Chiribella–D'Ariano–Perinotti (2011), Barnum–Müller–Ududec (2014), and Baez (2012) Jordan-cone reconstructions; Spekkens (2007) toy model; Gross et al. (2010) Boxworld no-go; D'Ariano–Manessi–Perinotti–Tosini (2014) fermionic non-local tomography; Sainz et al. (2018) Almost-Quantum NRH; Renou et al. (2021) real vs. complex quantum theory; Pompili–Weilenmann (2026) Ghostworld.
- **Original GRF Synthesis:** Machine-checked choice-free boundary showing which parts of quantitative conservation (`ℕ ↪ α`, unique complements) emerge constructively from strict consequential participation vs. independent Archimedeanity (`CE16–CE17`), the exact `0`-choice integer Jordan local-tomography defect theorem across all dimensions, and explicit Lean 4 kernel countermodels separating superselection (`CE18`) and Spekkens restricted effects (`CE19`) within the 13-model reconstruction matrix.
- **Experimental Falsifiability:** **No experimental deviation from standard complex quantum theory ($\mathbb{C}$-QT) is claimed or predicted.**
