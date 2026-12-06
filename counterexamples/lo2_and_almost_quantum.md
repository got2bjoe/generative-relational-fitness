# Counterexamples: Two-Copy Local Orthogonality ($\text{LO}^2$) and Certified Almost-Quantum Separation ($\tilde{\mathcal{Q}} \setminus \mathcal{Q}_2$)

All values below are verified by [`experiments/grf_workbench.py`](../experiments/grf_workbench.py), [`experiments/verify_aq_certificate.py`](../experiments/verify_aq_certificate.py) (exact rational SymPy check), and [`experiments/phase_b_composition.py`](../experiments/phase_b_composition.py).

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
- **$v = 0.715$ ($\text{CHSH} = 2.86 > 2\sqrt{2}$) passes ALL 256-vertex $\text{LO}^2$ cliques:** exact MILP max $= 1.00000000$, yet lies outside $\mathcal{Q}_1, \tilde{\mathcal{Q}}, \mathcal{Q}_2$ and is rejected by Information Causality ($U_{\text{IC}} = 1.02245 > 1$).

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

This provides a **solver-independent mathematical proof** that $P_{\text{cert}} \in \tilde{\mathcal{Q}} \setminus \mathcal{Q}_2 \subsetneq \tilde{\mathcal{Q}} \setminus \mathcal{Q}$. Furthermore, `phase_b_composition.py` shows that $P_{\text{cert}}$ also satisfies standard $(2,2,2,2)$ Information Causality ($U_{\text{IC}} \approx 0.8410 \le 1$, $I_1 \approx 0.6774 \le 1$), demonstrating that neither full $\text{LO}^2$ nor standard van Dam IC eliminates $P_{\text{cert}}$.
