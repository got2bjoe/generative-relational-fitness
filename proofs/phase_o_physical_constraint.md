# Phase O — Formal Proofs & Counterexamples: Relational Fitness as a Physical Constraint

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Status:** Canonical Research Proof Archive (Markdown — Machine-Checked in Core Lean 4 `v4.36.0` + Pure-Stdlib Python Certificates).  
**Governing Charter & Context:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](../docs/FOUNDATIONAL_RESEARCH_CHARTER.md) (strictly secular scientific and philosophical scope).  
**Formal Lean 4 Modules & Python Verifier:**
- [`lean/GRF/CompositionalExtension.lean`](../lean/GRF/CompositionalExtension.lean) (**O1**)
- [`lean/GRF/PhysicalDiscrimination.lean`](../lean/GRF/PhysicalDiscrimination.lean) (**O2**, **`CE13`**)
- [`lean/GRF/ExplanatoryNecessity.lean`](../lean/GRF/ExplanatoryNecessity.lean) (**O3**, **`CE14–CE15`**)
- [`experiments/phase_o_compositional_extension.py`](../experiments/phase_o_compositional_extension.py) & [`experiments/phase_o_results.json`](../experiments/phase_o_results.json) (**O2 / O4** exact rational cross-checks)

---

## Plain-English Summary of Phase O Proofs

Phase O tests whether the relational-fitness definition (*"the relational fitness through which possibilities can become coherent, consequential, and capable of further becoming"*) produces genuine **physical constraints** beyond philosophical prose when applied to **atemporal compositional extension**—how compatible descriptions behave when joined across multiple contexts, copies, or parallel interfaces rather than judged in isolation:

1. **O1 — Atemporal Compositional Extension Without Clocks (`GRF.CompositionalExtension`):**
   - `o1_copy_extension_threshold_lower_bound` (`0` axioms) proves that whenever measurement settings $m \le k + 1$, a single $(k+1)$-tuple simultaneously covers all settings—so symmetric $k$-copy observational blindness requires at least $m \ge k + 2$ settings (formalizing Phase H3's analytic lower bound).
   - Over Baumeler–Feix–Wolf's (`bfw`) causally non-separable 3-party deterministic process, `o1_bfw_single_copy_consistent` (`0` axioms) proves exact `1`-fixed-point consistency across all $2^6 = 64$ single-copy interventions, yet `o1_bfw_cross_copy_grandfather_paradox` (`0` axioms) and `o1_bfw_cross_copy_bootstrap_paradox` (`0` axioms) prove that unrestricted parallel composition `bfw ⊗ bfw` produces `0`-fixed-point and `2`-fixed-point paradoxes, while `o1_fixed_dag_survives_all_cross_talk` (`0` axioms) proves acyclic DAGs retain a unique fixed point under every cross-talk intervention.
2. **O2 — Physical Discrimination & Bell Monogamy (`GRF.PhysicalDiscrimination`, `CE13`):**
   - Counterexample **`CE13`** (`o2_ce13_symmetric_bob_extension_forces_chsh_le_two`, zero `Classical.choice`) proves via two exact linear identities (`o2_sym_bob_ext_exact_identities`) that requiring unrestricted $1 \to 2$ symmetric no-signaling copy extension collapses *every* bipartite correlation to `|CHSH| ≤ 2 * D`, rejecting both PR boxes (`4 * D`) and quantum entanglement (`chsh = 2828` at `D = 1000`, strictly below Tsirelson's $2\sqrt{2}$)!
   - By contrast, the pure-stdlib verifier (`phase_o_compositional_extension.py`) shows compositional interface No-Restriction (`P-O3` / `RCA-1`) rejects **Almost-Quantum** (`L_cert > 0` under `P_{AQ-IC}` and `-0.003043` under tripartite NRH), **Marginal `GW_1`** (`W = -1/10`), **Simultaneous-AB `GW_1`** (`W_{442} = -2/75`), and **post-$\mathcal{Q}_1$ `P*`** (`tr(Z_int G_1(P*)) = -18 < 0`) while admitting $\mathbb{C}$-QT; adding bilateral reversible entangling continuation (`P-O4` / `RCA-2`) + non-holistic local tomography (`P-O5` / `RCA-4`) uniquely selects $\mathbb{C}$-QT among all 6 tested model classes.
3. **O3 — Exact Necessity & Independence Barrier (`GRF.ExplanatoryNecessity`, `CE14–CE15`):**
   - **Qualitative relational fitness does NOT exclude post-quantum correlations (`CE14`):** `G_PR` satisfies universal coherence, full continuation (`FitProj`), and differentiation (`HasArticulation`) at `0` axioms while achieving `CHSH = 4 > 2√2`.
   - **Boolean / possibilistic fitness is blind to NRH (`CE15`):** Boolean OR/AND bilinear evaluation decouples idempotently inside `{false, true}` (`0` violations), whereas integer-scaled additive conservation (`× 10`) yields `9 - 10 = -1 < 0` on the identical Boolean support. Thus excluding Ghostworld/AQ strictly depends on independent quantitative axioms (`\mathbb{R}_{\ge 0}` additive conservation + positivity + reversible/tomographic postulates).

---

## Established Literature & Attribution Boundaries

- **Bell Monogamy & Shareability:** Terhal, Doherty & Spedalieri (2003); Toner (2009); Navascués, Pironio & Acín (2008). Our Lean theorem `o2_sym_bob_ext_exact_identities` gives a direct `Prop`-level integer proof of Toner's CHSH monogamy identity on `SymBobExt`.
- **GPT Reconstruction Principles (`RCA-1..5` correspondence):** Hardy (2001); Masanes & Müller (2011); Chiribella, D'Ariano & Perinotti (2011); Barnum, Müller & Ududec (2014); Gross et al. (2010) (`Boxworld` non-entanglement); Sainz et al. (2018) (Almost-Quantum tripartite NRH).
- **Observational Blindness & Process Composition:** Lang, Vértesi & Navascués (2014); Zambrini Cruzeiro & Gisin (2019); Baumeler, Feix & Wolf (2014); Jia & Sakharwade (2018); Guérin, Krumm, Budroni & Brukner (2019).
- **Honest Novelty Assessment:** All quantum exclusion inequalities (`CHSH`, `I_4422`, `I_5522`, `W = -1/10`, `Z_int`, `bfw`) connect back to prior GPT/contextuality literature or our verified Phase A–H certificates. Phase O's contribution is proving formally in Core Lean 4 (`0` `Classical.choice`) the exact **logical separation** between: (i) too-weak qualitative fitness (`CE14–CE15`), (ii) too-strong symmetric copy-extension (`CE13`), and (iii) the known GPT quantitative axioms needed to isolate $\mathbb{C}$-QT cleanly.

---

## 1. O1 — Formal Theorems (`GRF.CompositionalExtension`, all `0` axioms `[]`)

- **Theorem O1.1 (`o1_copy_extension_threshold_lower_bound`, `[]`):** If $m \le k + 1$, the index embedding `Fin m → Fin (k + 1)` is injective (`∀ i j, f i = f j → i = j`), so all $m$ settings fit simultaneously inside one $(k+1)$-tuple.
- **Theorem O1.2a (`o1_bfw_single_copy_consistent`, `[]`):** Using `allBool6` + constructive `Nat.eq_of_beq_eq_true`, `count8 (bfwSingleFP ...)` equals `1` identically across all $2^6 = 64$ single-copy deterministic 1-bit intervention triples on `bfw`.
- **Theorems O1.2b–c (`o1_bfw_cross_copy_grandfather_paradox` & `o1_bfw_cross_copy_bootstrap_paradox`, `[]`):**
  - Under `(ctSwap, ctSwap, ctSwapNot)`, `bfwTwoCopyFP` evaluates to `false` across all $64$ joint configurations ($0$ fixed points).
  - Under `(ctSwap, ctSwapNot, ctNotBothSwap)`, both `(false, false, false, true, false, false)` and `(false, false, true, false, false, false)` satisfy `bfwTwoCopyFP ... = true` ($2$ distinct fixed points).
- **Theorem O1.3 (`o1_fixed_dag_survives_all_cross_talk`, `[]`):** Any pair of acyclic $1 \to 2 \to 3$ processes (`c1A, g2A, g3A` and `c1B, g2B, g3B`) admits a constructively computed **unique** 6-bit fixed point under arbitrary 2-copy cross-talk maps `F1, F2, F3`.

---

## 2. O2 — Bell Monogamy Exact Proof (`GRF.PhysicalDiscrimination`, `[propext, Quot.sound]`)

For any non-negative integer-scaled tripartite no-signaling extension `SymBobExt D P0 P1` (`P0(a, b0, b1)`, `P1(a, b0, b1)` summing to `D` with shared `(b0, b1)` marginal `ns`), direct polynomial grouping (`o2_sym_bob_ext_exact_identities`, zero `Classical.choice`) proves:
$$2 D - \mathrm{chshExt}(P_0, P_1) = 4 \big(P_0(T,F,F) + P_0(F,T,T) + P_1(T,F,T) + P_1(F,T,F)\big),$$
$$2 D + \mathrm{chshExt}(P_0, P_1) = 4 \big(P_0(F,F,F) + P_0(T,T,T) + P_1(F,F,T) + P_1(T,T,F)\big).$$
Nonnegativity (`Int.add_nonneg`, `Int.mul_nonneg`) immediately gives **Counterexample `CE13`** (`-2D ≤ chshExt ≤ 2D`), and `o2_quantum_tsirelson_and_pr_exclude_sym_bob_ext` shows this blocks quantum-attainable `2828` at `D = 1000` (`2828^2 < 8 \cdot 1000^2`) as well as PR (`4D`).

---

## 3. O3 — Why Qualitative Relational Fitness Needs Independent Quantitative Axioms (`GRF.ExplanatoryNecessity`, `0` Choice)

- **Counterexample CE14 (`o3_ce14_qualitative_fitness_admits_pr_box`, `[]`):** Setting `G_PR (x, y) (a, b) c' := (xor a b = (x && y)) ∧ c' = (a, b)` satisfies universal coherence, full `FitProj` continuation on every valid outcome (`c' = (a, b)` sustains `(false, a && b)`), and `HasArticulation`, while enforcing `sgnOut a * sgnOut b = ±1` summing to `CHSH = 4 > 2√2`.
- **Counterexample CE15 (`o3_ce15_boolean_fitness_blind_to_nrh_obstruction`, `[]`):** `boolBilinear eA eB P` returns strictly in `{false, true}`, whereas signed integer conservation on the identical `triBoolSupport` (`100%` `true`) separates `(3 + 3 + 3) - 10 = -1 < 0` (Phase D `W = -1/10`).
