# Phase G2 — Generalized Observational Blindness

In plain English: A recurring lesson of quantum contextuality is that measurements can look completely classical inside small windows while harboring incompatible structure across the full experiment. Phase G2 investigates the exact quantitative structure of this phenomenon in our four-setting simultaneous Ghostworld box $P^* \in \mathrm{GW}_1^{\text{sim},(4,4,2)}$.

All numerical checks and rational decompositions are verified in [`experiments/phase_g_observational_blindness.py`](../experiments/phase_g_observational_blindness.py) and checked solver-free in [`experiments/verify_phase_g_certificates.py`](../experiments/verify_phase_g_certificates.py).

---

## 1. Theorem G2.1 — Exact Positive Rational LHV Realizations on All 16 `(3,3,2)` Sub-Tables

Consider $P^*(a,b \mid x,y)$ (`P_A(0|x) = 3/4`, `P_B(0|y) = 1/4`, `P(0,0|x,y) = 1/4` except `0` at `(1,3), (2,2), (3,1)`). Using exact integer/rational `DomainMatrix` RREF over $\mathbb{Q}$ on the `64` deterministic vertices of $\mathcal{L}^{(3,2)}$, [`experiments/phase_g_blindness_results.json`](../experiments/phase_g_blindness_results.json) exhibits **16 explicit positive rational convex decompositions** (verified in pure Python stdlib `fractions`) realizing EVERY `3 x 3` setting restriction $P^*|_{X \times Y}$ ($|X| = |Y| = 3$) as a classical local hidden-variable mixture—even though Theorem G1.1 and Theorem F4.1 prove $P^*$ itself lies strictly outside $\mathcal{Q}_1^{(4,4,2)}$ and $\tilde{\mathcal{Q}}^{(4,4,2)}$!

---

## 2. Parametric Visibility Slice (`100%` `3x3`-Classical Throughout)

Consider the one-parameter family with constant marginals ($P_A = 3/4, P_B = 1/4$):
$$P_v := v P^* + (1 - v) P_{\text{prod}}, \qquad P_{\text{prod}}(0,0 \mid x,y) = \frac{3}{16}, \qquad v \in [0, 1].$$
Because $P_{\text{prod}} \in \mathcal{L}$ and every `3x3` sub-table of $P^*$ lies in $\mathcal{L}^{(3,2)}$, **every `3x3` sub-table of $P_v$ is classical for every $v \in [0, 1]$**. Yet globally on `(4,4,2)`, `phase_g_observational_blindness.py` computes three sharp thresholds:
- **Classical local boundary ($\mathcal{L}^{(4,4,2)}$):** $v_{\mathcal{L}} \approx 0.789474$ ($\le 15/19$ by checking `I_{4422} = 0` vs full 256-vertex LP),
- **Almost-Quantum boundary ($\tilde{\mathcal{Q}}^{(4,4,2)}$):** $v_{\tilde{\mathcal{Q}}} \approx 0.858338$,
- **NPA Level 1 boundary ($\mathcal{Q}_1^{(4,4,2)}$):** $v_{\mathcal{Q}_1} \approx 0.961132 < 1.0$.

---

## 3. Theorem G2.2 — The Higher-Copy Simultaneous Collapse Ladder (`k = 2` kills `I_4422` at `m = 4`)

Moving from `k = 1` twin copy per party to **`k = 2` twin copies per party** on `(4,4,2)` ($\mathrm{GW}_2^{\text{sim},(4,4,2)}$, `1,024` variables over `(x0 < x1 < x2, y0 < y1 < y2)`), [`experiments/phase_g_q1_sdp_certificate.py`](../experiments/phase_g_q1_sdp_certificate.py) discovers and `verify_phase_g_certificates.py` proves solver-free:
$$\max_{P \in \mathrm{GW}_2^{\text{sim},(4,4,2)}} I_{4422}(P) = 0$$
via an exact rational Farkas dual (`1,024/1,024` slacks $\ge 0$, $b^\top y = 0$). Combined with Lang–Vértesi–Navascués (2014 Proposition / simultaneous bipartite threshold), increasing simultaneous copies $k$ pushes nonlocality invisibility monotonically higher (`k=1` is blinded up to `m=3` and violates at `m=4`; `k=2` suppresses `I_4422` back to `0` at `m=4`).

---

## 4. Prior-Art Audit

The mathematical phenomenon of locally consistent distributions admitting no global joint distribution (or sheaf global section) is classical: **Vorob'ev (1962)** on acyclic marginal covers, **Fine (1982)** on Bell/CHSH, **Abramsky & Brandenburger (2011, *NJP* 13, 113036)** on sheaf-theoretic contextuality, **Fritz & Chaves (2013)** on entropic marginal problems, **Lang, Vértesi, & Navascués (2014)** on shareability hierarchies, and **Budroni et al. (2022, *Rev. Mod. Phys.* 94, 045007)** on Kochen–Specker contextuality. GRF does **not** claim to invent observational blindness or marginal obstruction theory; what is specific and original here is the explicit **exact-rational witness** $P^* \in (\mathrm{GW}_1^{\text{sim},(4,4,2)} \setminus \mathcal{Q}_1)$ certified by an integer $9\times 9$ PD dual (`tr = -18`) whose `16/16` `(3,3,2)` restrictions all admit explicit exact rational LHV decompositions.
