# Phase H Technical Report: Atemporal Compositional Invariance and the Foundations of Admissibility

**Date:** 2026-12-06  
**Copyright & Scope:** Prose and documentation in `docs/` are Copyright © Joseph Michael Garrity (All Rights Reserved). New executable experiments in `experiments/` are MIT-licensed. All preserved manuscripts (`papers/{philosophy,spirituality,systems,quantum,math}/`), `submissions/`, `LICENSE_PENDING.md`, `CITATION.cff`, `experiments/requirements-legacy-clarabel.txt`, and all Phase A–G scripts, exact certificates, and proof documents remain **100% unmodified**.  
**Consolidated Registry:** [`docs/THEOREM_AND_COUNTEREXAMPLE_REGISTRY.md`](THEOREM_AND_COUNTEREXAMPLE_REGISTRY.md)  
**Pure-Stdlib Phase H Verifier:** [`experiments/verify_phase_h_certificates.py`](../experiments/verify_phase_h_certificates.py) (zero third-party dependencies).

---

## Executive Epistemic Summary (Strictly Separated Categories)

Phase H tested whether the directed generative transition formalism $G \subseteq C \times E \times C$ is genuinely primitive or derivative from more fundamental **atemporal compositional structures**, without assuming in advance that atemporal exclusion is the final foundation. Every technical concept below is kept in plain language alongside exact mathematical statements.

1. **Established Mathematics & Reproduced Literature:**
   - Foulis–Randall test spaces / combinatorial compatibility hypergraphs (Foulis & Randall 1972–1981; Cabello–Severini–Winter 2014; Acín–Fritz–Leverrier–Sainz 2015);
   - Sheaf/presheaf contextuality over arbitrary commutative semirings $R$ (Abramsky & Brandenburger 2011; Vorob'ev 1962);
   - Classical deterministic indefinite-causal process functions & parallel-composition no-go results (Oreshkov–Costa–Brukner 2012; Baumeler–Feix–Wolf 2014; Baumeler–Wolf 2016; Jia–Sakharwade 2018; Guérin–Krumm–Budroni–Brukner 2019);
   - Lawvere tropical enrichment / projective Hilbert cross-ratio invariance & generalized Bell polytopes (Brunner–Gisin 2008; Zambrini Cruzeiro–Gisin 2019; Lang–Vértesi–Navascués 2014).
2. **Original Phase H Mathematical Results & Exact Certificates (Verified Solver-Free in Stdlib):**
   - **H1 Atemporal Reconstruction:** Verified directly on undirected Foulis–Randall hypergraphs (`5` archived certificate families) and a `9`-row × `7`-axis dependency matrix that `6/9` principal Phase A–G result classes (all Bell, Ghostworld, NRH, $\tilde{\mathcal{Q}}/\mathcal{Q}_1$, lattice, and static cone obstructions) require **zero directed transition arrows or temporal order**.
   - **Theorem H2.1 & H2.2 (Strict 4-Semiring Separation):** Exact Tropical Canonical Gluing Criterion; explicit counterexample proving naïve `log(P*)` breaks tropical no-signaling (`spread = 0.405465`); and exact witnesses separating $(\mathbb{B}, \mathbb{R}_{\max}, \mathbb{R}_{\ge 0}, \mathbb{R})$:
     - `PR box (2,2,2)` fails $\mathbb{B}$ (`0/16`) and $\mathbb{R}_{\max}$, passes $\mathbb{R}$ (`4` terms, negative mass `1/2`);
     - Intrinsic integer `W_{trop-CHSH} \in \{0, -1\}` passes $\mathbb{B}$ (`16/16` full support) while failing $\mathbb{R}_{\max}$ (`G_max peak = -1`, `8` mismatches);
     - Certified post-$\mathcal{Q}_1$ Ghostworld `P*` (`(4,4,2)`) **passes $\mathbb{B}$** (`6/256` vertices cover 100% of support!) and **passes $\mathbb{R}$** (`16` exact rational terms, negative mass `1/24`), yet fails $\mathbb{R}_{\ge 0}$ ($I_{4422}=1/4$, $\operatorname{tr}(Z_{\text{int}} G_1(P^*))=-18$);
     - Even Theorem D3.1's tripartite `P*` (`W = -1/10`) has a Boolean-consistent support (`72` valid triples covering 100% of support).
   - **Theorem H2.3 (Idempotent Decoupling of Bilinear NRH):** Full-marginal bilinear NRH violations collapse identically to `<= 0` in both $\mathbb{B}$ and $\mathbb{R}_{\max}$, proving Phase D/F NRH obstructions (`-1/10`, `-2/75`) require **both positivity and non-idempotent additive conservation**; contrasted with an explicit restricted-support tropical countermodel (`+1 > 0`).
   - **Theorem H3.1 & H3.2 (Copy-Composition Threshold & `m=5` Onset):** Analytic lower bound $m_{\text{crit}}(k) \ge k + 2$; exact rational primal witness $P_5^* \in \mathrm{GW}_1^{\text{sim},(5,5,2)}$ achieving $I_{5522}(P_5^*) = 1/2 > 0$ (`0/100` nonlocal `(3,3,2)` subtables, `12/25` nonlocal `(4,4,2)` subtables); extensive `GW_2^{sim,(4,4,2)}` audit (`187` mined tight facets including `20` positive-control `GW_1`-violated facets, `0.00000000` max `GW_2` violation, `0/50` random extremes nonlocal, and `4` exact Farkas duals); plus `GW_2^{sim,(5,5,2)}` yielding `<= 3.29e-14` across $I_{5522}$, lifted $I_{4422}$, and `20/20` `GW_1(5)`-violated facets.
   - **Theorem H4.1 & H4.2 (Finite Discrete Emergent Causal Order):** Exhaustive `256`-function classification of 2-party binary process functions (`12` consistent: `4` NS, `4` $A\to B$, `4` $B\to A$) proving parallel cross-talk consistency iff processes share a compatible fixed causal DAG (`all 144 pairs`); and 3-party self-composition proof that **both** cyclic `bfw` and dynamically ordered `cswitch` fail unrestricted parallel cross-talk (`0`-fixed-point Grandfather and `2`-fixed-point Bootstrap paradoxes) while fixed DAGs (`ns3`, `fixed123`) pass unconditionally—contrasted against `4,096/4,096` consistency when cross-copy wiring is forbidden.
   - **Theorem H5.1 (Dynamical Underdetermination & DAG Emergence):** Exact proof that projective cross-ratio (`1/3`) and static pairing $M$ remain invariant under $GL(3,\mathbb{Z}[1/3])$ while Euclidean metrics vary; non-isomorphic directed graphs $G_1$ (`[1,1,1]`) and $G_2$ (`[0,1,2]`) induce the identical undirected compatibility hypergraph $K_3$; and canonical embedding of `fixed123` into `84` directed transitions $G_w \subseteq C \times E \times C$.
3. **Open Conjectures & Incomplete Searches (Strictly Labeled):**
   - **Conjecture H3.A:** $\mathrm{GW}_2^{\text{sim},(4,4,2)} = \mathcal{L}^{(4,4,2)}$ and $m_{\text{crit}}(2) \ge 6$. Not proven universally because only `187` facets (`4` Farkas-certified) and `50` random extremes were checked at $m=4$ (not the full 175 Zambrini Cruzeiro–Gisin orbit classes), and the 2-sided `GW_2^{sim,(6,6,2)}` LP (`25,600` vars, `58,000` eqs) hit our `20.0s` solver time limit (`status=1`, `max_I6622=None`).
4. **Physical Interpretations:**
   - **No experiment-distinguishing deviation from $\mathbb{C}$-QT is established.** Indefinite-causal process bounds and $m$-setting observational blindness suggest conceptual experimental targets, but all Phase H results are consistent with standard complex quantum mechanics.

---

## H1 — Primitive Assumptions & Formal Reconstruction (`phase_h_atemporal_reconstruction.py`)

[`experiments/phase_h_atemporal_reconstruction.py`](../experiments/phase_h_atemporal_reconstruction.py) strips away directed arrows (`c_in -> c_out`) and time ordering, representing every Bell and Ghostworld scenario solely as an **atemporal Foulis–Randall compatibility hypergraph** $\mathcal{H} = (V, \mathcal{E})$ (undirected sets of mutually exclusive joint outcomes grouped into unordered measurement contexts with codimension-1 overlap gluing):
- `aq_exact_certificate.json` ($\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$ on $4$-edge $\mathcal{H}_{2,2}$): verified exact gap $\approx 0.002756 > 0$ atemporally.
- `gw1_nrh_certificate.json` (marginal tripartite `GW_1` on `18`-edge $\mathcal{H}_{3,3,2}$, `144` joint events): verified all `18/18` hyperedge norms `== 1` and $W = -1/10 < 0$ atemporally.
- `phase_e_gw1_certificates.json` (`9`-edge `sim332` `144`-var Farkas collapse and `36`-edge `sim442` `576`-var $I_{4422}(P^*) = 1/4$): verified atemporally.
- `phase_f_gw1_certificates.json` & `phase_g_q1_certificate.json` (`6/6` undirected bipartite orthogonality pairs, $W_{442} = -2/75$, `Z_int` trace `-18 < 0`, `1,024`-var `GW_2^sim` collapse): verified atemporally.

### 7-Axis Primitive-Assumption Dependency Matrix

| Result Class | Distinction & Exclusion | Compositional Extension | Classical Logic | Valuation Type | Positivity & Norm | Tensor / Interface Rule | Directed Transitions / Causal Order | Reconstructed Atemporally? |
|---|---|---|---|---|---|---|---|---|
| **Phase A: $\mathrm{LO}^2$ MILP & $\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$** | Yes | Yes | Yes | $\mathbb{R}_{\ge 0}$ | Yes | Symmetric SDP / $\mathrm{LO}^2$ hypergraph | **No** | **Yes** |
| **Phase B: Sequential `E4d-1/2` Disproofs** | Yes | Yes | Yes | $\mathbb{R}_{\ge 0}$ | Yes | Sequential instrument order | **Yes** ($A \prec B$ vs $B \prec A$) | No (genuinely directed) |
| **Phase C: Directional $\mathrm{IC}_\infty^{A\to B}$** | Yes | Yes | Yes | $\mathbb{R}_{\ge 0}$ + Shannon | Yes | Asymmetric $A \to B$ channel | **Yes** ($A\to B \neq B\to A$) | No (genuinely directed) |
| **Phase D: Marginal `GW_1` NRH (`W=-1/10`)** | Yes | Yes | Yes | $\mathbb{R}_{\ge 0}$ | Yes | Marginal 3-party NS + product effects | **No** | **Yes** |
| **Phase E1: `sim332 = L` & `I_4422(P*)=1/4`** | Yes | Yes | Yes | $\mathbb{R}_{\ge 0}$ | Yes | $2$-subset hypergraph gluing | **No** | **Yes** |
| **Phase F4/G1–2: $P^*\notin\mathcal{Q}_1$, `W_442=-2/75`, `GW_2` Collapse** | Yes | Yes | Yes | $\mathbb{R}_{\ge 0}$ + PSD | Yes | $2$-/$3$-subset gluing + sim-AB vs full | **No** | **Yes** |
| **Phase E2/F1/G4: Exposed Faces, Hybrid & `GL(4)`** | Yes | Yes | Yes | Convex cones in $\mathbb{R}^d$ | Yes | Cone $\otimes_{\min}/\otimes_{\max}$ & $M=S E^\top$ | **No** | **Yes** |
| **Phase F2: Order Underdetermination & $M_3$** | Yes | Yes | Yes | Order / Lattice / $\mathbb{R}_{\max}$ | **No** | Frame / lattice compatibility | **No** | **Yes** |
| **Phase E3/F1/G5: LTS Bisimulation & Kantorovich** | Yes | Yes | Yes | $\mathbb{B}$ & $[0,1]/\mathbb{R}_{\max}$ | Yes | Labeled action transitions $(a,\tau)$ | **Yes** (branching time) | No (genuinely directed) |

**Minimality caveat:** Reconstructing `6/9` principal obstructions without directed arrows verifies that **directed transitions are not required** for Bell, Ghostworld, NRH, or static cone obstructions—while **not** claiming universal uniqueness, because different atemporal frameworks (hypergraphs vs. presheaf covers vs. indefinite-causal process functions) enforce distinct boundary exclusions.

---

## H2 — Semiring Compositional Separation (`phase_h_semiring_separation.py`)

[`experiments/phase_h_semiring_separation.py`](../experiments/phase_h_semiring_separation.py) tests identical relational covers across four commutative semirings—Boolean $\mathbb{B} = (\{0,1\}, \lor, \land, 0, 1)$, Tropical $\mathbb{R}_{\max} = (\mathbb{R}\cup\{-\infty\}, \max, +, -\infty, 0)$, Nonnegative Reals $\mathbb{R}_{\ge 0}$, and Signed Reals $\mathbb{R}$—defining intrinsic normalization ($\bigoplus_{a,b} w(a,b\mid x,y) = 1_R$, i.e., `max = 0` in $\mathbb{R}_{\max}$), no-signaling ($\bigoplus_b w(a,b\mid x,y)$ independent of $y$), restriction, global-section extension, and recursive interface closure.

- **Comparison Maps & Negative Control:** $\operatorname{supp}: \mathbb{R}_{\ge 0} \to \mathbb{B}$, $\operatorname{trop\_supp}: \mathbb{R}_{\max} \to \mathbb{B}$, and $\operatorname{incl}: \mathbb{R}_{\ge 0} \hookrightarrow \mathbb{R}$ are exact semiring homomorphisms. By contrast, naïve $\log: \mathbb{R}_{\ge 0} \to \mathbb{R}_{\max}$ is **not** a semiring homomorphism ($\log(p+q) \neq \max(\log p, \log q)$): on our exact $\mathbb{R}_{\ge 0}$ no-signaling witness $P^*$, $\max_b \log P^*(0, b\mid x=1, y)$ varies across $y \in \{0..3\}$ by **`0.405465`**, breaking tropical no-signaling immediately. Hence tropical empirical models must be formulated natively in $\mathbb{R}_{\max}$.
- **Theorem H2.1 (Tropical Canonical Gluing Criterion):** A normalized tropical empirical model $w(a,b\mid x,y) \le 0$ admits a global section in $\mathbb{R}_{\max}$ **if and only if** its canonical upper envelope $G_{\max}(\vec{a}, \vec{b}) := \min_{x,y} w(a_x, b_y \mid x,y)$ satisfies $\max_{\vec{a}: a_x=a,\, \vec{b}: b_y=b} G_{\max}(\vec{a},\vec{b}) = w(a,b\mid x,y)$ everywhere.
- **Theorem H2.2 (Strict 4-Semiring Global-Section Hierarchy):**
  1. **`PR box (2,2,2)`:** fails $\mathbb{B}$ (`0/16` global assignments in support), fails $\mathbb{R}_{\max}$ (embedded via $0 \mapsto -\infty, >0 \mapsto 0$), fails $\mathbb{R}_{\ge 0}$, **passes $\mathbb{R}$** (`4` exact rational signed weights, negative mass `1/2`).
  2. **Intrinsic Integer `W_{trop-CHSH} \in \{0, -1\}`** (`0` when $a \oplus b = xy$, `-1` otherwise): **passes $\mathbb{B}$** (`16/16` full support!), is tropically normalized and no-signaling, yet **fails $\mathbb{R}_{\max}$** ($G_{\max} = -1 < 0$ everywhere, `8` mismatches).
  3. **Post-$\mathcal{Q}_1$ Ghostworld `P*` (`(4,4,2)`):** **passes $\mathbb{B}$** (`6/256` valid deterministic assignments cover 100% of support!) and **passes $\mathbb{R}$** (`16` exact rational signed terms over $\mathbb{Q}$, negative mass only `1/24`), yet **fails $\mathbb{R}_{\ge 0}$** ($I_{4422}=1/4$, $\operatorname{tr}(Z_{\text{int}} G_1(P^*)) = -18$). Similarly, Theorem D3.1's tripartite witness (`W = -1/10`) has a Boolean-consistent support (`72` valid triples covering 100% of support). Thus **our Ghostworld obstructions are strictly quantitative probabilistic ($\mathbb{R}_{\ge 0}$) phenomena, invisible to possibilistic logic ($\mathbb{B}$)**.
- **Theorem H2.3 (Idempotent Decoupling of Bilinear NRH Obstructions):** In any idempotent semiring ($x \oplus x = x$: $\mathbb{B}$ or $\mathbb{R}_{\max}$), local effect admissibility $\bigoplus_i e_i \odot s_i \le 1_R$ decouples strictly coordinatewise to $e_i \odot \sup_{s \in \mathcal{S}} s_i \le 1_R$. Whenever local states are full-marginal ($\sup_s s_i = 1_R$), every admissible effect satisfies $e_i \le 1_R$, so product effects $e_A \otimes e_B$ can **never** violate tripartite normalization (`<= 0` in $\mathbb{R}_{\max}$). Conversely, an explicit **restricted-support tropical countermodel** (`sup_s s_2 = -1 < 0`, admissible $e_A = e_B = (0,0,+1)$) achieves bilinear evaluation `+1 > 0`.

### Global-Section Existence vs. Recursive Interface Closure ($2 \times 4$ Matrix)

| Semiring $R$ | 1. Ordinary Global-Section Existence | 2. Recursive Full-Marginal NRH Closure | Root Algebraic Mechanism |
|---|---|---|---|
| **Boolean $\mathbb{B}$** | Separates possibilistic contextuality (`PR` fails `0/16`; `P*` passes `6/256`; `W_trop` passes `16/16`) | **Always closed** (zero NRH obstructions) | Idempotent $\lor$ decouples coordinate bounds ($\sup_s s_i = 1 \implies e_i \le 1$) |
| **Tropical $\mathbb{R}_{\max}$** | Separates cost-gluing without probabilities (`W_trop` fails $G_{\max} = -1$ despite `16/16` Boolean support) | **Closed on full marginals** (`<= 0`); **fails on restricted support** (`+1 > 0` countermodel) | Idempotent $\max$ decouples coordinates; restricted support permits $e_i > 0$ |
| **Nonnegative Real $\mathbb{R}_{\ge 0}$** | Separates full probabilistic Bell nonlocality (`P*` fails globals, passes `16/16` $3\times 3$ subtables) | **Violated (`W = -1/10`, `W_442 = -2/75`, $\tilde{\mathcal{Q}} = -0.003043$)** | **Both** positivity ($p \ge 0$) **and** non-idempotent additive conservation ($\sum p = 1$) allow super-unit effects |
| **Signed Real $\mathbb{R}$** | **Always exists** for all NS models (Abramsky–Brandenburger Prop 5.4; explicit `Q`-sections for `PR` & `P*`) | **No affine cone restriction** | Dropping positivity eliminates cone exclusions |

---

## H3 — Observational Blindness & Copy-Composition Thresholds (`phase_h_threshold_staircase.py`)

[`experiments/phase_h_threshold_staircase.py`](../experiments/phase_h_threshold_staircase.py) investigates the threshold function
$$m_{\text{crit}}(k) := \min\big\{ m \ge 2 : \mathrm{GW}_k^{\text{sim},(m,m,2)} \supsetneq \mathcal{L}^{(m,m,2)} \big\}.$$

- **Prior-Art Audit:** Simultaneous $k$-copy Ghostworld implements symmetric $(k+1)$-tuple overlap compatibility related to Lang–Vértesi–Navascués (2014) shareability polytopes and Brunner–Gisin (2008) / Zambrini Cruzeiro–Gisin (2019) `175`-class `(4,4,2)` Bell facet classifications.
- **Analytic Lower Bound:** $m_{\text{crit}}(k) \ge k + 2$ for every $k \ge 0$ (when $m \le k + 1$, a single $(k+1)$-tuple covers all $m$ settings simultaneously, giving an immediate classical joint distribution).
- **Exact Threshold & `m=5` Onset (Theorem H3.1):**
  - Known exact points: $m_{\text{crit}}(0) = 2$ (PR box) and $m_{\text{crit}}(1) = 4$ (Theorem E1.1 $\mathrm{GW}_1^{\text{sim},(3,3,2)} = \mathcal{L}^{(3,2)}$ + Theorem E1.3 $I_{4422}(P^*) = 1/4$).
  - Constructed an **exact rational primal witness $P_5^* \in \mathrm{GW}_1^{\text{sim},(5,5,2)}$** (`2,500` eqs, `1,600` vars) certified in pure stdlib achieving **$I_{5522}(P_5^*) = 1/2 > 0$** (vs. `1,024/1,024` classical `(5,5,2)` vertices `<= 0`). Remarkably, $P_5^*$ has **`0/100` nonlocal `(3,3,2)` subtables** while **`12/25` of its `(4,4,2)` subtables are nonlocal**—demonstrating a two-rung blindness hierarchy inside a single distribution.
- **Extensive `k=2, m=4` (`GW_2^{sim,(4,4,2)}`) Locality Audit:**
  - Named facets (`I_4422`, `AS_1`, `AS_2`, lifted CHSH, lifted `I_3322`): all `0.000000` on `GW_2`.
  - Mined `187` tight facets of $\mathcal{L}^{(4,4,2)}$, calibrated with **`20` positive-control `GW_1`-violated facets**: `GW_2` max violation across all `187` facets = **`0.00000000`**; `0/50` random extreme points nonlocal; **`4` exact rational Farkas duals** verified in pure stdlib (`1,024/1,024` slacks each).
- **Five-Setting, Six-Setting & One-Sided Probes:**
  - **1-sided upper relaxation $\mathrm{GW}_{(0,2)}^{\text{sim},(m,m,2)}$:** achieves $I_{4422} = 6$, $I_{5522} = 10$, $I_{6622} = 15$ (`= m(m-1)/2`), proving two-sided simultaneous consistency is essential to suppress `GW_2`.
  - **2-sided `GW_2^{sim,(5,5,2)}` (`6,400` vars, `highs-ipm`, `time_limit=15s`):** `I_5522` = `-0.0` (`status=0`, `2.082s`); lifted `I_4422` = `-4.56e-15` (`status=0`, `1.883s`); and across **`20/20` `GW_1`-violated `(5,5,2)` facets**, `GW_2` max violation = **`3.29e-14`** (`status=0` for all `20`)!
  - **2-sided `GW_2^{sim,(6,6,2)}` (`25,600` vars, `58,000` eqs, bounded `time_limit=20s`):** `highs-ipm` hit **`solver_status=1`** (`Time limit reached` at `20.037s`, `max_I6622 = None`). Reported honestly as an incomplete-search computational boundary.

**Honest Conjecture Status:** We establish unconditionally $m_{\text{crit}}(0)=2$, $m_{\text{crit}}(1)=4$, and $m_{\text{crit}}(2) \ge 4$ (with Farkas duals at $m=4$ and zero `highs-ipm` violations across `20` `GW_1`-violated facets at $m=5$); whether $\mathrm{GW}_2^{\text{sim},(4,4,2)} = \mathcal{L}^{(4,4,2)}$ universally and whether $m_{\text{crit}}(2) \ge 6$ remain **open conjectures** pending full `175`-class facet enumeration / explicit lifting and larger $m=6$ compute.

---

## H4 — Atemporal Composition & Emergent Causal Structure (`phase_h_atemporal_causal.py`)

[`experiments/phase_h_atemporal_causal.py`](../experiments/phase_h_atemporal_causal.py) studies minimal finite deterministic process functions $w : \{0,1\}^N \to \{0,1\}^N$ without global causal order or local quantum mechanics:

- **Theorem H4.1 (Exhaustive 2-Party Classification & Parallel Obstruction):** Out of all `256` functions $\{0,1\}^2 \to \{0,1\}^2$, **exactly `12`** satisfy single-copy fixed-point consistency across all `16` deterministic interventions (`4` no-signaling `NS`, `4` $A \to B$, `4` $B \to A$). Across all `12 × 12 = 144` ordered parallel compositions $w_1 \otimes w_2$ under cross-talk, **consistency holds if and only if $w_1$ and $w_2$ share a compatible acyclic causal order** (all `32` opposite-order pairs $(A\to B)\otimes(B\to A)$ hit paradoxes under `swap`/`swap`, while same-order $(A\to B)\otimes(A\to B)$ passes all `65,536` possible joint 2-bit maps).
- **Theorem H4.2 (3-Party Self-Composition Rigidity & Emergent Causal Order):** Testing `ns3` (no-signaling), `fixed123` ($1\to 2\to 3$), `cswitch` ($o_1$ dynamically switches $2 \leftrightarrow 3$, causally separable), and `bfw` (Baumeler–Feix–Wolf 2014 Lugano loop, causally non-separable) across all `64` single-copy interventions (`100%` consistent) and `1,331` joint cross-talk self-compositions $w \otimes w$:
  - **`ns3` & `fixed123`:** **`0/1,331`** paradoxes (guaranteed for *all* cross-talk maps by topological DAG induction).
  - **`cswitch` (`175/1,331` paradoxes) & `bfw` (`339/1,331` paradoxes):** BOTH dynamically switched and cyclic processes produce exact `0`-fixed-point **Grandfather Paradoxes** (`cswitch`: `(swap_not, swap, swap_not) -> 0`; `bfw`: `(swap, swap, swap_not) -> 0`) AND exact `2`-fixed-point **Bootstrap Paradoxes** (`cswitch`: `(swap_not, swap, swap) -> 2`; `bfw`: `(swap, swap_not, not_both_swap) -> 2`).
  - **Factorized Interface Countermodel:** If local cross-copy wiring is forbidden (factorized maps $f_{k,A} \times f_{k,B}$ only), **every** `64^2 = 4,096` composition of BOTH `cswitch` and `bfw` remains `100%` paradox-free.

### Required Five-Way Conceptual Distinction
1. **Absence of global causal order:** Both `bfw` and `cswitch` have no fixed global DAG order over parties.
2. **Absence of all directed structure:** `ns3` and 2-party `NS` processes have zero directed influence anywhere.
3. **Local operational input–output orientation:** Each local laboratory still retains a local cut ($i_k \to o_k$) even without global time order.
4. **Emergence of causal ordering:** Fixed global causal order (`fixed123` / `ns3`) emerges as a **necessary rigidity condition** ONLY once unrestricted cross-copy local composition is imposed (aligning with Jia–Sakharwade 2018 & Guérin et al. 2019)—not from single-copy consistency or factorized composition. Thus indefinite causal order does **not** universally falsify every directed-transition model, nor does single-copy consistency justify non-causal physics.
5. **Mathematical consistency vs. physical realizability:** `bfw` is mathematically consistent on a single copy (and under factorized copies) yet physically un-realizable under free local cross-talk.

---

## H5 — Geometry, Invariance & Dynamical Emergence (`phase_h_geometry_dynamics.py`)

[`experiments/phase_h_geometry_dynamics.py`](../experiments/phase_h_geometry_dynamics.py) establishes:
1. **Gauge vs. Invariant Geometry:** Under $T \in GL(3,\mathbb{Z}[1/3])$ ($\det T = 3$) on $C_4$, the static operational pairing $M = S E^\top$ and **projective Hilbert cross-ratio** (`1/3 -> 1/3`) are **exact invariants**, whereas Euclidean metric matrices vary ($G' = T^{-\top} G T^{-1} \neq I_3$). Genuine representation-invariant cone geometry consists of the exposed-face lattice, automorphism group continuous dimension ($\dim \operatorname{Aut}(C_4)=1$, $C_5=1$, $L_3=4$), and projective cross-ratios—NOT coordinate Euclidean angles.
2. **Theorem H5.1 (Dynamical Underdetermination):**
   - *Discrete level:* Non-isomorphic directed transition graphs $G_1$ (`0->1->2->0`, cyclic, out-degrees `[1,1,1]`) and $G_2$ (`0->1, 0->2, 1->2`, acyclic DAG, out-degrees `[0,1,2]`) fail isomorphism across all `6` bijections yet induce the **exact same atemporal compatibility hypergraph** $K_3$.
   - *Cone level:* The exact same static square cone $C_4$ with identical pairing $M$ admits inequivalent cone-preserving dynamical groups of order `1` and `8` ($D_4$).
3. **Derived Transitions from DAG Processes:** `fixed123` maps faithfully along its topological signaling order $1\to 2\to 3$ into an `84`-transition directed relation $G_w \subseteq C \times E \times C$ (`64/64` traces recovered), proving **acyclic causal asymmetry** is the exact extra ingredient needed to recover directed transitions from atemporal compatibility.

---

## H6 — Scientific Novelty & Candidate-Principle Audit Matrix

| Candidate Principle | Assumes | Derives | Excludes | New vs. Prior Art | Physical Correspondence | Experimental Test / Status |
|---|---|---|---|---|---|---|
| **1. Hypergraph Exclusivity (AFLS/CSW)** | Events $V$, mutual exclusion edges $\mathcal{E}$, weights $\in [0,1]$ | Unified contextuality + Bell bodies ($\alpha \le \vartheta \le \alpha^*$) | Beyond-$\alpha^*$ & $\mathrm{LO}^k$-violating NS boxes | Existing (AFLS 2015); Phase H adds $(k,m)$ Ghostworld threshold probes | Photonic/ion contexts with $m$ local settings | Matches $\mathbb{C}$-QT; admits $\tilde{\mathcal{Q}}$ at $\mathrm{LO}^\infty$ |
| **2. Semiring Presheaf Gluing (H2)** | Measurement cover $\mathcal{U}$ + commutative semiring $R$ | Separation of $\mathbb{B}$, $\mathbb{R}_{\max}$, $\mathbb{R}_{\ge 0}$, $\mathbb{R}$ obstructions | Possibilistic vs. tropical vs. additive-probabilistic contextuality | **New (Theorems H2.1–H2.3):** $P^*$ passes $\mathbb{B}$ & $\mathbb{R}$; `W_trop` separates $\mathbb{R}_{\max}$ from $\mathbb{B}$; NRH collapses on idempotent full marginals | Operational tables over logic/cost/frequency valuations | No deviation from $\mathbb{C}$-QT |
| **3. Simultaneous Copy Blindness (H3)** | $k$-copy simultaneous hyperedges + overlap NS | $m_{\text{crit}}(k)\ge k+2$, two-rung $P_5^*$ blindness, `k=2` `I_4422` collapse | Sub-threshold Bell nonlocality | **New (Theorem H3.1):** `P_5^*` (`0/100` 3×3, `12/25` 4×4, $I_{5522}=1/2$); `GW_2` `442` & `552` zero-violation checks | Bell tests enforcing $k$-copy local joint measurability | No $\mathbb{C}$-QT deviation (`GW` ruled out vs $\mathcal{Q}$) |
| **4. Cross-Talk Atemporal Composition (H4)** | Discrete local I/O maps $f_k$ + parallel joint cross-wiring | **Fixed global causal DAGs** (`ns`, `1->2->3`) from cross-talk stability | Opposite-order 2-party pairs, `bfw`, AND dynamic `cswitch` | **New exact finite discrete audit (Theorems H4.1–H4.2)** contrasting cross-talk vs. factorized copies | Spacetime laboratories with free multi-system joint operations | **Distinguishable in principle** if loophole-free causal inequality is violated (falsifies cross-talk rigidity or factorized assumption) |
| **5. Static Pairing & Projective Invariance (H5)** | Linear pairing $M = S E^\top$ up to $GL(d,\mathbb{R})$ | Projective Hilbert cross-ratio, face lattice, $\dim \operatorname{Aut}(C)$ | Metric/Euclidean artifacts (`GL` non-invariant) | Refines GPT gauge analysis via Theorem H5.1 discrete + cone underdetermination | Operational state–effect tomography | Underdetermines dynamics without `RCA-2/5` |

---

## What Remains Invariant When Probability, Geometry and Temporal Orientation Are Changed?

Across all seven phases and all four Phase H tracks, only **four structural invariants** survive *simultaneously* when probability ($\mathbb{R}_{\ge 0} \to \mathbb{B}, \mathbb{R}_{\max}, \mathbb{R}$), coordinate geometry ($GL(d,\mathbb{R})$ gauge), and temporal/causal orientation (reordering or removing $c_{\text{in}} \to c_{\text{out}}$) are altered:

1. **Undirected Exclusion & Hypergraph Cover Topology ($\mathcal{H} = (V, \mathcal{E})$):** Which joint outcomes can or cannot co-occur inside a shared measurement context—and how contexts overlap on shared sub-measurements—remains invariant across all four semirings, all $GL$ coordinate changes, and all causal reorderings.
2. **Extension-Gluing Thresholds Relative to a Fixed Interface Class:** Whether local valid assignments extend consistently to a wider cover ($\mathcal{U}$), to $k$ simultaneous copies, or to factorized vs. cross-wired multi-party compositions depends purely on overlap combinatorics and the chosen composition interface—never on coordinate bases.
3. **Order-Theoretic / Projective-Lattice Equivalence Classes:** When we pass to continuous cones, Euclidean distances and inner products (`G > 0`) are gauge artifacts, whereas the **exposed-face lattice**, **bipartite pairing ranks ($M = S E^\top$)**, **projective cross-ratios**, and **continuous automorphism dimensions** survive every invertible change of representation.
4. **Operational Quotient Congruence (Equivalence Under All Admissible Tests):** Two configurations remain indistinguishable iff no admissible test/context in the theory's closed interface can separate them—whether formalized qualitatively (Park–Milner bisimulation on directed transitions, Birkhoff polarity on binary supports) or quantitatively (final coalgebra / dual-cone equivalence).

Conversely, **probability ($I_{4422}$, NRH $-1/10, -2/75$), Euclidean self-duality (`G > 0`), and fixed causal arrows ($c \to c'$)** are **NOT invariants of bare relational compatibility**: probabilistic NRH requires **non-idempotent positive conservation** ($\mathbb{R}_{\ge 0}$); metric geometry requires **dynamical symmetry** beyond static pairing; and fixed causal order requires **unrestricted cross-copy composition**.

---

## Reproducibility & Pure-Stdlib Verification Ledger

```bash
# Pure Python stdlib verification (zero third-party packages):
/usr/bin/python3 experiments/verify_phase_h_certificates.py
/usr/bin/python3 experiments/verify_gw1_nrh_certificate.py
/usr/bin/python3 experiments/verify_phase_e_certificates.py
/usr/bin/python3 experiments/verify_phase_f_certificates.py
/usr/bin/python3 experiments/verify_phase_g_certificates.py

# Full Phase H numerical + symbolic regeneration (in scientific venv):
python experiments/phase_h_atemporal_reconstruction.py
python experiments/phase_h_semiring_separation.py
python experiments/phase_h_threshold_staircase.py
python experiments/phase_h_atemporal_causal.py
python experiments/phase_h_geometry_dynamics.py
```

All five pure-stdlib verifiers returned exit code `0` (`[OK]` across Tasks H2, H3, H4, H5 and Phases D–G).
