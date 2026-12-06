# Counterexamples: Two-Copy Local Orthogonality ($\text{LO}^2$) and Certified Almost-Quantum Separation ($\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$)

All values below are verified by [`experiments/grf_workbench.py`](../experiments/grf_workbench.py), [`experiments/verify_aq_certificate.py`](../experiments/verify_aq_certificate.py) (exact rational SymPy check), [`experiments/phase_b_composition.py`](../experiments/phase_b_composition.py), [`experiments/phase_c_ic_2026.py`](../experiments/phase_c_ic_2026.py), [`experiments/verify_aq_ic_certificate.py`](../experiments/verify_aq_ic_certificate.py) (exact rational + 30-digit `mpmath.iv` interval check), and [`experiments/phase_c_nrh_tripartite.py`](../experiments/phase_c_nrh_tripartite.py).

---

## 1. Two-Copy Local Orthogonality ($\text{LO}^2$): 5-Event Clique vs. Full 256-Vertex Graph (E4b)

**Literature credit:** Fritz, Sainz, Augusiak, Brask, Chaves, Leverrier, & Acín (2013), *Nature Communications* 4, 2263 (`https://doi.org/10.1038/ncomms3263`).

### 1.1 Five-event PR-support clique (necessary test, not all of $\text{LO}^2$)
On two independent copies $P^{\otimes 2}$, the 5-event clique
$$e_0 = (0,0|0,0)\times(0,0|0,0),\quad e_1 = (0,0|0,1)\times(1,1|0,0),\quad e_2 = (0,1|1,1)\times(1,1|0,1),$$
$$e_3 = (1,1|0,0)\times(1,0|1,1),\quad e_4 = (1,1|1,0)\times(0,0|1,0)$$
has all $\binom{5}{2}=10$ pairs locally orthogonal and yields on the isotropic family $P_v$:
$$I_{\text{LO}^2}^{(5)}(P_v) = \frac{5(1+v)^2}{16} \le 1 \implies v \le v_{\text{crit}}^{(5)} = \frac{4\sqrt{5}}{5} - 1 \approx 0.78885438.$$
- Excludes PR box ($v=1 \mapsto \frac{5}{4}$) and $v=0.8$ ($\frac{81}{80}$).
- **Important scope note:** Passing this 5-event inequality (as $v=0.75$ does at $\frac{245}{256} \approx 0.9570$) does **not** imply satisfying all $\text{LO}^2$ inequalities.

### 1.2 Full 256-vertex $\text{LO}^2$ MILP & the 10-event clique
Enumerating the exact maximum-weight clique across **all** 256 events of $P^{\otimes 2}$ via HiGHS MILP (`full_lo2_max_clique`) reveals a 10-event clique with all $\binom{10}{2}=45$ pairs locally orthogonal:
```text
((0,0,0,0),(1,1,0,0)), ((0,0,0,1),(1,0,0,0)), ((0,0,1,0),(0,0,0,1)),
((0,1,0,0),(0,1,1,0)), ((0,1,0,1),(1,0,0,0)), ((0,1,1,0),(1,1,1,0)),
((1,0,0,0),(1,0,0,1)), ((1,0,1,1),(0,0,0,0)), ((1,1,0,1),(0,1,1,1)),
((1,1,1,0),(1,1,1,0))
```
On the isotropic family $P_v$, this 10-event inequality evaluates to:
$$I_{\text{LO}^2}^{(10)}(P_v) = \frac{5 + 2v + 3v^2}{8} \le 1 \implies v \le v_{\text{crit}}^{\text{full}} = \frac{\sqrt{10}-1}{3} \approx 0.72075922 \quad (\text{CHSH} \approx 2.883037).$$
- **$v = 0.75$ ($\text{CHSH} = 3.0$) fails full $\text{LO}^2$:** $I_{\text{LO}^2}^{(10)}(P_{0.75}) = \frac{131}{128} = 1.0234375 > 1$.
- **$v = 0.715$ ($\text{CHSH} = 2.86 > 2\sqrt{2}$):** HiGHS MILP max across all 256 vertices $= 1.00000000$, yet lies outside $\mathcal{Q}_1, \tilde{\mathcal{Q}}, \mathcal{Q}_2$ and is rejected by Information Causality ($U_{\text{IC}} = 1.02245 > 1$).
- **Important certification qualification:** Exact symbolic formulas verify specific cliques ($I_{\text{LO}^2}^{(5)}$ and $I_{\text{LO}^2}^{(10)}$), whereas claiming no *other* clique among the 256-vertex graph exceeds $1$ on $P_{0.715}$ or $P_{\text{cert}}$ relies on the HiGHS MILP solver rather than a standalone solver-free exhaustive enumeration certificate.

---

## 2. Solver-Free Exact Rational Certificate for $P_{\text{cert}} \in \tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$ (E4c)

**Literature credit:** Navascués, Guryanova, Hoban, & Acín (2015), *Nature Communications* 6, 6288 (`https://doi.org/10.1038/ncomms7288`).

In 8-dimensional Collins–Gisin coordinates $\vec{v}(P) = [P_A(0|0), P_A(0|1), P_B(0|0), P_B(0|1), P(0,0|0,0), P(0,0|0,1), P(0,0|1,0), P(0,0|1,1)]$, define the integer Bell witness:
$$W(P) = \vec{c} \cdot \vec{v}(P), \qquad \vec{c} = [-8,\; -3,\; -4,\; -1,\; 4,\; 8,\; 7,\; -4].$$

### Cross-Solver Numerical Benchmarks (`CLARABEL` vs. `SCS`, `eps=1e-9`)
| NPA Level | `CLARABEL` | `SCS` | `|Δ|` |
|---|---:|---:|---:|
| $\mathcal{Q}_1$ | `0.30012738` | `0.30012738` | `1.77e-09` |
| $\tilde{\mathcal{Q}} = \mathcal{Q}^{1+AB}$ | `0.04087635` | `0.04087633` | `1.30e-08` |
| $\mathcal{Q}_2 \supseteq \mathcal{Q}$ | `0.03772201` | `0.03772201` | `7.28e-09` |

### Solver-Free Exact Rational Certificate (`experiments/aq_exact_certificate.json`)
Verified with zero floating-point optimization by [`experiments/verify_aq_certificate.py`](../experiments/verify_aq_certificate.py) using SymPy exact `Rational` arithmetic:
1. **Primal interior witness in $\tilde{\mathcal{Q}}$:** Exact rational moment vector $y_{\text{cert}} \in \mathbb{Q}^{20}$ gives $\Gamma^{(1+AB)}(y_{\text{cert}}) \succ 0$ (all 9 exact $LDL^\top$ pivots $> 0$, $\min = 2.042\times 10^{-5}$), all 16 probabilities $> 0$, exact nonsignalling $= 0$, full $\text{LO}^2$ max $= 1.0000$, and
   $$L_{\text{cert}} = W(P_{\text{cert}}) \approx 0.0405268966.$$
2. **Dual certificate for $\mathcal{Q}_2$:** Exact rational $(Z_{\text{cert}}, \lambda_{\text{cert}}) \in \mathbb{Q}^{13\times 13} \times \mathbb{Q}_{\ge 0}^{16}$ satisfies $Z_{\text{cert}} \succ 0$ (all 13 exact $LDL^\top$ pivots $> 0$, $\min = 3.095\times 10^{-5}$) and all 30 dual equality constraints $\operatorname{Tr}(Z_{\text{cert}} F_k) - \lambda_{\text{cert}}^\top A_{:,k} = -c_k$ with **exact zero residual**, yielding:
   $$\max_{P \in \mathcal{Q}} W(P) \le \max_{P \in \mathcal{Q}_2} W(P) \le U_{\text{cert}} = \operatorname{Tr}(Z_{\text{cert}} F_0) + \lambda_{\text{cert}}^\top b \approx 0.0377710074.$$
3. **Certified gap in $\mathbb{Q}$:**
   $$L_{\text{cert}} - U_{\text{cert}} \approx 0.0027558892 > 0.$$

This provides a **solver-independent mathematical proof** that $P_{\text{cert}} \in \tilde{\mathcal{Q}} \setminus \mathcal{Q}_2 \subsetneq \tilde{\mathcal{Q}} \setminus \mathcal{Q}$. Furthermore, `phase_b_composition.py` shows that $P_{\text{cert}}$ passes our implemented $(2,2,2,2)$ IC tests ($U_{\text{IC}} \approx 0.8410 \le 1$, $I_1 \approx 0.6774 \le 1$).

### Scope Qualification & Phase C Certified $\mathrm{IC}_\infty^{A \to B}$ Witness (`P_{AQ-IC}`)
- **Important IC scope qualification:** Passing the implemented $(2,2,2,2)$ IC tests does **not** prove $P_{\text{cert}}$ satisfies IC under all possible protocols (`arXiv:2610.41444`, `arXiv:2610.06604`). In fact, `phase_c_ic_2026.py` finds that raw $P_{\text{cert}}$ **fails** Pompili & Weilenmann's (2026) sufficient KL-contraction condition (row sum `1.0345 > 1` in $A \to B$, `1.0182 > 1` in $B \to A$).
- **Certified Phase C intersection point (`experiments/aq_ic_certificate.json`):** Defining $P_{\text{AQ-IC}} := \operatorname{swap}_{A \leftrightarrow B}(\frac{117}{125} P_{\text{cert}} + \frac{8}{125} P_{\text{bary}})$ gives a solver-free exact + interval-certified proof (`experiments/verify_aq_ic_certificate.py`) that:
  - $P_{\text{AQ-IC}} \in \tilde{\mathcal{Q}}^{(2,2,2,2)}$ (9/9 exact rational $LDL^\top$ pivots $> 0$, $\min = 6.189\times 10^{-5}$),
  - $W^{\text{swap}}(P_{\text{AQ-IC}}) \approx 0.03793318 > U_{\text{cert}} \approx 0.03777101$ (exact gap $+1.6217\times 10^{-4} > 0 \implies P_{\text{AQ-IC}} \notin \mathcal{Q}_2$), and
  - 30-digit `mpmath.iv` interval upper bounds confirm $\bar{\eta}_{00}+\bar{\eta}_{01} \le 0.999596 < 1$ and $\bar{\eta}_{10}+\bar{\eta}_{11} \le 0.906685 < 1$, proving $P_{\text{AQ-IC}} \in \mathrm{IC}_\infty^{(2,2,2,2),\,A\to B}$ across all database lengths $n$ and adaptive multi-copy protocols (directional caveat: reverse $B \to A$ bound is `1.0166 > 1`).

---

## 3. Tripartite GPT NRH Obstruction against $\tilde{\mathcal{Q}}$ (`phase_c_nrh_tripartite.py`)

**Literature credit:** Sainz, Guryanova, Acín, & Navascués (2018), *PRL* 120, 200402 (`https://doi.org/10.1103/PhysRevLett.120.200402`).
- Strictly normalized bipartite NBFs $U_{0|0}^{\text{strict}}, U_{0|1}^{\text{strict}}$ on $(2,3,2)$ and $V^{\text{strict}}$ on $(2,2,2)$ compose into $W^{\text{strict}}$ on $(3,(3,3,2),2)$ with exhaustive classical lower bound $\min_{\mathcal{L}} W^{\text{strict}} = +0.010308 \ge 0$.
- Cross-solver AQ SDPs (`CLARABEL` and `SCS`, `48x48` matrix) yield $\min_{\tilde{\mathcal{Q}}} W^{\text{strict}} = -0.003089 < 0$, and an explicit interior strictly PSD point $\Gamma_{\text{feas}}$ ($\lambda_{\min} = 7.38\times 10^{-7} > 0$, $\min p = 6.99\times 10^{-3} > 0$) attains $W^{\text{strict}}(p_{\text{feas}}) = -0.003043 < 0$.
- **Distinction from Phase B hyperplane:** Phase B's bipartite $\Phi(P) = U_{\text{cert}} - W(P)$ separates $\mathcal{Q}_2$ from $P_{\text{cert}}$, whereas Sainz et al.'s tripartite wiring obstruction proves no GPT obeying the No-Restriction Hypothesis can realize (or approximate) $\tilde{\mathcal{Q}}$. (Even so, NRH alone still admits classical $\mathcal{L}$ and Boxworld $\mathcal{NS}$.)
