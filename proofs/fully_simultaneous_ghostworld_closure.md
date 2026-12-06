# Phase G3 — Fully Simultaneous Multipartite Ghostworld & Recursive Closure

In plain English: Phase D proved that *marginal* 1-Ghostworld (`GW_1^marg`) breaks tripartite No-Restriction (`RCA-1`) at `m = 3`, and Phase F proved that *simultaneous-AB* 1-Ghostworld (`GW_1^{sim-AB}`) breaks it at `m = 4` (`W_442 = -2/75`). Here we ask what happens when **all three parties (`A, B, C`) are simultaneously 1-copy extended together** ($\mathrm{GW}_1^{\text{sim},(3,(m_A, m_B, m_C), 2)}$).

All computations are verified in [`experiments/phase_g_simultaneous_closure.py`](../experiments/phase_g_simultaneous_closure.py) (`phase_g_closure_results.json`) using interior-point `highs-ipm` (`time_limit = 15.0s`).

---

## 1. Theorem G3.1 — Analytic One-Wing Closure Under Simultaneous Tripartite Extensions

**Theorem G3.1.** *Let $Q \in \mathrm{GW}_1^{\text{sim},(3,(m_A, m_B, m_C),2)}$ be any fully simultaneous 6-party 1-copy nonsignalling twin extension on $(A_0, A_1, B_0, B_1, C_0, C_1)$, and let $\{U_{\alpha|\xi}\}_{\alpha,\xi}$ be any linear bipartite normalized functional (NBF) satisfying $0 \le U_{\alpha|\xi}(\tilde{P}) \le 1$ on every bipartite $\tilde{P} \in \mathrm{GW}_1^{\text{sim},(m_A, m_B, 2)}$ (expressed homogeneously on unnormalized cones so $U_{\alpha|\xi}^{\text{hom}}(0) = 0$). Then the effective composed behavior $\tilde{P}((AB)_{\text{eff}}, C)$ admits a valid nonsignalling Charlie-wing extension $\tilde{Q}_C \in \mathrm{GW}_1^{C\text{-only},(m_{\text{eff}}, m_C, 2)}$. Consequently, **no** outer NBF $V$ valid on $\mathrm{GW}_1^{C\text{-only},(m_{\text{eff}}, m_C, 2)}$ (including all CHSH, $I_{3322}$, and $I_{4422}$ outer Bell NBFs) can yield a tripartite NRH violation on $\mathrm{GW}_1^{\text{sim},(3,(m_A, m_B, m_C),2)}$!*

*Proof.* Fixing any twin pair $(z_0, z_1)$ and outcome pair $(c_0, c_1)$ for Charlie defines an unnormalized 4-party behavior $Q(\cdot, c_0, c_1 \mid \cdot, z_0, z_1)$ satisfying every single-twin no-signalling equality on $(A_0, A_1)$ and $(B_0, B_1)$. Applying the homogeneous linear functional $U_{\alpha|\xi}^{\text{hom}}$ across the $(A, B)$ marginals defines
$$\tilde{Q}_C(\alpha, c_0, c_1 \mid \xi, z_0, z_1) := U_{\alpha|\xi}^{\text{hom}}\!\big(P_{AB}(\cdot \mid \cdot, c_0, c_1, z_0, z_1)\big).$$
Because $Q$ lies in $\mathrm{GW}_1^{\text{sim},(m_A, m_B, 2)}$ up to scalar weight $P_C(c_0, c_1 \mid z_0, z_1) \ge 0$, validity of $U_{\alpha|\xi}$ ensures $\tilde{Q}_C \ge 0$; completeness $\sum_\alpha U_{\alpha|\xi}^{\text{hom}} = \sum_{a,b} P(a,b \mid x_0,y_0)$ gives normalization matching $P_C(c_0,c_1 \mid z_0,z_1)$; single-twin no-signalling on $Q$ in $(C_0, C_1)$ commutes with linear evaluation on $(A, B)$ to preserve Charlie-twin NS and no-signalling from $\xi$ to $C$. Therefore $\tilde{P} \in \mathrm{GW}_1^{C\text{-only}}$, so every one-wing-valid outer $V$ evaluates non-negatively. $\square$

---

## 2. Numerical Confirmation & Bounded Scope Note

1. **Full 6-party `(3,(4,4,3),2)` (`6,912` vars):** $(A,B)$ marginal attains exact `max I_4422 = 0.250000` (retaining nonlocality on $A,B$!), yet outer `I_3322([XOR22, XOR33, U_I4], C)` gives `0.000000 <= 1/3` cleanly inside Theorem G3.1.
2. **Bounded probe on full 6-party `(3,(4,4,4),2)` (`13,824` vars, `highs-ipm`):** Representative outer `I_4422` tests `[A0, A1, A2, U_I4]` (`max = 0.04 <= 0.25`) and `[XOR00, XOR11, XOR22, U_I4]` (`max = 0.08 <= 0.25`) terminate at optimality well inside the `1/4` bound of Theorem G3.1.
3. **Methodological Caution:** Theorem G3.1 closes **all** one-wing-valid outer bipartite NBFs cleanly; however, we do **not** claim recursive Ghostworld exclusions converge to quantum theory $\mathcal{Q}$ (explicit counterexample: Pompili & Weilenmann Oct 2026 show $\mathrm{GW}_1$ has bipartite points outside $\tilde{\mathcal{Q}}$, and Lang–Vértesi–Navascués 2014 show symmetric-extension tiers sit strictly outside $\mathcal{Q}$ unless taken to $\infty$ with additional positivity structure).
