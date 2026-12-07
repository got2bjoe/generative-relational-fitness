# Formal Proofs: Phase S — Structural Closure, Intrinsic Measurement, and Compositional Fitness

**Copyright (c) 2026 Joseph Michael Garrity. All Rights Reserved.**  
**Governing Charter:** [`docs/FOUNDATIONAL_RESEARCH_CHARTER.md`](../docs/FOUNDATIONAL_RESEARCH_CHARTER.md) (strictly secular scientific, mathematical, and philosophical terminology; all earlier manuscripts, Phase A–Q proofs, and dual-scope licenses remain untouched).  
**Machine-Checked Kernel Modules (`0` `Classical.choice` across all `13` theorems):** [`lean/GRF/DistillationAndSymmetry.lean`](../lean/GRF/DistillationAndSymmetry.lean), [`lean/GRF/StructuralViabilityTheory.lean`](../lean/GRF/StructuralViabilityTheory.lean), [`lean/GRF/EmergentGenerativeCapacity.lean`](../lean/GRF/EmergentGenerativeCapacity.lean).  
**Pure-Stdlib Computational Suite:** [`experiments/phase_s_structural_closure.py`](../experiments/phase_s_structural_closure.py) → [`experiments/phase_s_results.json`](../experiments/phase_s_results.json).

---

## S1 — Exact Operational Derivation & Attribution Audit of BS09 Nonlocality Distillation

### Theorem S1.1 (`s1_bs09_symmetric_distillation_exact`, `['propext', 'Quot.sound']`)
Let `mixSym D p a b x y` denote the `2*D`-scaled joint probability distribution $P_{\mathrm{sym}}(\varepsilon) = \varepsilon\,\mathrm{PR} + (1 - \varepsilon)\,P_C$ where $\varepsilon = p/D$ and $P_C(a,b|x,y) = \tfrac{1}{2}\delta_{a,b}$ is the maximally correlated symmetric local box. Under the exact two-copy parity wiring of Brunner & Skrzypczyk (2009, *Phys. Rev. Lett.* **102**, 160403, Eqs. 5–6):
$$x_1 = x, \quad y_1 = y, \quad x_2 = x \cdot a_1, \quad y_2 = y \cdot b_1, \quad a = a_1 \oplus a_2, \quad b = b_1 \oplus b_2,$$
1. **All-16-Entry Exact Identity:** For all $D, p \in \mathbb{Z}$ and all $a, b, x, y \in \{0, 1\}$,
   $$\mathrm{wireBS09}\,(\mathrm{mixSym}\,D\,p)\,\mathrm{false}\,a\,b\,x\,y = \mathrm{mixSym}\,(2 D^2)\,(p(3D - p))\,a\,b\,x\,y,$$
   corresponding exact-rationally to $\varepsilon' = \frac{\varepsilon(3 - \varepsilon)}{2}$.
2. **All-Scale Strict Amplification:** For every $0 < p < D$, $2 D p < p(3D - p) < 2 D^2$ (strictly increasing $\varepsilon' > \varepsilon$ below $\mathrm{PR}$).
3. **Exact Witness (`p_0 = 414, D_0 = 1000`):** Starts at $\mathrm{CHSH}_0 = 707/250 = 2.828 < 2\sqrt{2}$ (`707² = 499849 < 500000 = 8·250²`) and distills in one operational BS09 step to $\varepsilon_1 = 267651/500000$ with
   $$\mathrm{CHSH}_1 = \frac{767651}{250000} = 3.070604 > 2\sqrt{2} \qquad \bigl(767651^2 > 8 \cdot 250000^2\bigr).$$
   Exhaustive search over all `256` (`16 × 16`) deterministic 2-copy XOR-output wirings in `phase_s_structural_closure.py` proves `767651/250000` is strictly optimal on $P_{\mathrm{sym}}(0.414)$.

### Theorem S1.2 (`s1_biased_p11_flipped_wiring_realizes_two_minus_eps`, `['propext', 'Quot.sound']`)
Let `mixBiased D p` encode $P_{\mathrm{det}}(\varepsilon) = \varepsilon\,\mathrm{PR} + (1 - \varepsilon)\,P_{11}$ ($P_{11}(a,b|x,y) = \delta_{a,1}\delta_{b,1}$), and apply the admissible local bit-flipped parity wiring $a = 1 \oplus a_1 \oplus a_2$, $b = 1 \oplus b_1 \oplus b_2$ (`wireBS09 ... true`):
$$\mathrm{wireBS09}\,(\mathrm{mixBiased}\,D\,p)\,\mathrm{true}\,a\,b\,x\,y = 2 \cdot \mathrm{mixBiased}\,(D^2)\,(p(2D - p))\,a\,b\,x\,y.$$
This establishes operationally across all `16` joint entries that Phase R's algebraic map $\varepsilon' = \varepsilon(2 - \varepsilon)$ (`CHSH_1 = 414151/125000 = 3.313208`) belongs to **biased deterministic-local boxes** under flipped parity wiring—clarifying and correcting Phase R's attribution of $\varepsilon(2-\varepsilon)$ to BS09 Eqs. 5–6.

---

## S2 — All-`n` Graph Viability Theory in `GRF-Core`

### Theorem S2.1 (`s2_symmetric_inverse_hub_mutual_reachability`, `0` axioms)
For any abstract system `G : GRFSpace W P` admitting relational transition inverses (`∀ u p v, Fit u p v → ∃ q, Fit v q u`) and universal reachability to a hub state (`∀ w, ∃ n, ReachN G n w hub`), together with at least one edge:
1. All states mutually reach one another (`∀ u v, ∃ m, ReachN G m u v`)—forming **one single strongly connected component**; and
2. `ViableKernel G (fun _ => True)` holds everywhere.
Because `prune_chord` is the exact transition inverse of `close_bridge` on every connected graph $G$ of fixed vertex order $k \ge 3$, and any non-complete connected graph reaches the complete graph $K_k$ by iterating open 2-path closures, every $\mathrm{Conn}(k)$ ($k \ge 3$) is a single mutually reachable SCC.

### Theorem S2.2 (`s2_non_regular_implies_multi_orbit`, `0` axioms)
For any graph adjacency `adj` and vertex degree `deg`, `deg u ≠ deg v` constructively precludes any graph automorphism `σ` mapping `u` to `v`. Coupled with finite enumeration checks in `experiments/phase_s_structural_closure.py`, this characterizes every `GRF-Core` ceiling $n_{\max} \ge 4$ cleanly:
$$\mathrm{Viable}(n_0..n_{\max}) = \bigsqcup_{k=n_0}^{n_{\max}} \mathrm{Conn}(k), \qquad \mathrm{DiffViable}(n_0..n_{\max}) = \bigsqcup_{k=\max(4, n_0)}^{n_{\max}} \bigl(\mathrm{Conn}(k) \setminus \mathrm{VT}(k)\bigr),$$
explaining the exact empirical counts `0` ($k=3$), `4` ($k=4$: $6 - 2$), `23` ($k=5$: $4 + (21 - 2)$), and `130` ($k=6$: $23 + (112 - 5)$) out of `141` viable (`183` reachable, `42` sinks), as well as `P4_n4_no_spawn` yielding `(9, 3, 6, 4)` (`0.16s`). `P_3` is non-vertex-transitive at `k=3` (`deg(1)=2, deg(0)=1`), yet belongs to **no** differentiated viability kernel because both its outgoing transitions reach only vertex-transitive graphs (`K_3` and `C_4`), so its differentiated kernel requires mediator spawning (`0` vs `23` under `n≤5`).

---

## S3 — Symmetry Obstruction, CE28 Witness, and Intrinsic Probes

### Theorem S3.1 (`s3_symmetry_obstruction_no_equivariant_choice`, `0` axioms)
No symmetry-equivariant deterministic choice `f` (`σ f = f`) can exist over any eligible domain on which a nontrivial relabeling `σ` acts freely (`∀ x, Elig x → σ x ≠ x`).

### Counterexample CE28 (`s3_ce28_lex_probe_breaks_relabeling_invariance`, `0` axioms)
Verified constructively via structural `Nat` list recursion (zero `Fin`, zero `Classical.choice`):
- On `origEdgesS3 = [(0,1),(0,2),(0,3),(0,4),(1,5),(3,5)]` vs. the `0 ↔ 2` isomorphic swap `relabEdgesS3 = [(1,2),(0,2),(2,3),(2,4),(1,5),(3,5)]` over region `A = {0,1,2}`:
  - Phase R lexicographic selection (`lexOutcomeA`) flips outcome from `0` to `1` (`0 ≠ 1`);
  - Intrinsic simultaneous closure (`allCloseOutcomeA`, adding all eligible pairs at once) yields **`0 = 0`** across all `36` (`3! × 3!`) region-preserving relabelings;
  - Intrinsic symmetry-preserving distribution (`symCountsA`, uniform over eligible transitions) yields **`(2, 4, 6)`** i.e. **`{0: 1/3, 1: 2/3}`** identically across all `36` relabelings.

---

## S4 — Separation of Differentiation/Continuation Levels & Weakest Congruence (`CE29`)

### Counterexample CE29 (`s4_ce29_multi_role_viable_region_need_not_preserve_differentiation`, `['propext', 'Quot.sound']`)
On `ce29Graph : GRFSpace (Fin 3) Bool`, the entire carrier satisfies `ViableKernel` and separates `0` from `1` (`¬ ObsEquiv ce29Graph 0 1`), yet both transition irreversibly into state `2` where `∀ p q, ¬ Differentiates ce29Graph 2 p q`. Thus **local `role_count ≥ 2` inside a viable region does not guarantee ongoing consequential differentiation**. The full 5-level separation verified by Python + Lean 4 is:
$$\mathrm{DiffViableKernel} \subsetneq \mathrm{MultiRoleViable} \subsetneq \mathrm{GuarViable} \subsetneq \mathrm{ViableKernel} \subsetneq \mathrm{HasFuture}.$$

### Theorem S4.1 (`s4_full_bisim_preserves_guar_viable_and_coupled_congruence`, `0` axioms)
1. Any `FullBisim G R` preserves `GuarViable` universally (`GuarViable G S → GuarViable G (SatR R S)`).
2. `ForwardSim` alone strictly fails preservation on `fwdOnlyGraph` (`fwdRel` pairs `0 → 0` with `1 → {0, 2}`, leaving `SatR fwdRel {0} = {0, 1}` un-guaranteed at `1 → 2`).
3. `FullBisim` lifts constructively as a **compositional congruence** across arbitrary coupled interfaces `CoupledGRF G1 G2 C`, establishing the strict equivalence hierarchy:
   $$\mathrm{ObsEquiv} \subsetneq \mathrm{ForwardSim} \subsetneq \mathrm{FullBisim} \subseteq \mathrm{CompCong}.$$

---

## S5 — Classicality of Factorized Intrinsic Graph Probes

### Theorem S5.1 (`s5_factorized_intrinsic_symprobe_forces_classical_chsh_le_two`, `['propext', 'Quot.sound']`)
For ANY integer denominator scale $D \ge 0$ and any locally bounded party expectations $e_{A0}, e_{A1}, e_{B0}, e_{B1} \in [-D, D]$ generated by independent intrinsic probes (`SymProbe` or `AllClose`) on disjoint regions ($E_{AB} = \emptyset$),
$$-(2 D^2) \le e_{A0} e_{B0} + e_{A0} e_{B1} + e_{A1} e_{B0} - e_{A1} e_{B1} \le 2 D^2.$$
In `experiments/phase_s_structural_closure.py`, `SymProbe` over all disjoint subgraphs factorizes identically (`disjoint_symprobe_factorizes_all_pairs = true`), whereas on the bridge-coupled path `P_6` (`E_{AB} = {(2,3)}`) `SymProbe` preserves **relabeling-invariant causal signaling** (`P(b=1|x=0,y=1) = 1` vs `P(b=1|x=1,y=1) = 1/2`, and symmetrically `B → A`), proving that nonclassical Bell violation cannot arise from factorized concrete graph probes—matching the Phase R inner-product boundary cleanly.

---

## S6 — Emergent Generative Capacity & Cross-Scale Constitution (`CE30`)

Four positive constructive discoveries (`0` axioms / `0` `Classical.choice`) verify when relational fitness generates strictly richer capacity than isolated parts:
1. **Emergent Viability (`s6_emergent_viability_from_nonviable_constituents`, `0` axioms — positive dual to `CE24`):** Isolated constituents `IsoA` and `IsoB` have zero admissible futures anywhere (`∀ w, ¬ HasFuture`), yet coupled mutual enabling `MutualAB` (`(false, false) ↔ (true, true)`) forms an indefinitely continuing viability kernel (`∀ n, ∃ s', ReachN MutualAB n (false, false) s'`).
2. **Emergent Differentiation (`s6_emergent_differentiation_from_symmetric_parts`, `0` axioms):** Isolated single-role degenerate parts (`SymPart`, where `∀ u v, ObsEquiv SymPart u v`) constitute distinct roles (`¬ ObsEquiv RelComp (false, false) (false, true)`) and genuine differentiation (`Differentiates RelComp (false, false) false true`) under compatible relational pairing `RelComp`.
3. **Generative Amplification & Unbounded Recursive Enabling (`s6_recursive_enabling_unbounded_ladder`, `0` axioms):** In `GRF-Core`, differentiated viability exhibits a sharp structural threshold at **$n_{\mathrm{crit}} = 4$** (`0 → 4 → 23 → 130` for $k = 3, 4, 5, 6$). On `enablingLadder`, every viable transition `n → n + 1` constructs a new participation capability `Admissible enablingLadder (n + 1) (n + 1)` that did not exist before that transition (`¬ Admissible enablingLadder n (n + 1)`).
4. **Counterexample CE30 (`s6_cross_scale_constitution_vs_one_way_aggregation`, `0` axioms):** On `CrossScaleGRF`, macro context `s.2` genuinely reconditions micro admissibility (`¬ Admissible (false, false) true ∧ Admissible (false, true) true`), so **no** macro-independent local model `microG` can match `CrossScaleGRF`, separating reciprocal cross-scale constitution from `OneWayAgg` (where macro state leaves micro admissibility invariant everywhere).
