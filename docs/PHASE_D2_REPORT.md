# Phase D2 Technical Report — Morality as Applied Wisdom, Moral Patiency & Contestable Governance

**Date:** `2026-12-29`  
**Toolchain:** `leanprover/lean4:v4.36.0` (`-DwarningAsError=true`)  
**Lean Module:** [`lean/GRF/D2AppliedWisdomAndMoralParticipation.lean`](../lean/GRF/D2AppliedWisdomAndMoralParticipation.lean) (`14` audited theorems; `0` `Classical.choice`, `0` `sorry`, `0` custom axioms)  
**Upstream Dependencies:** [`lean/GRF/ProcessDiscoveryFoundations.lean`](../lean/GRF/ProcessDiscoveryFoundations.lean), [`lean/GRF/E2InternalPolarityAndGenerativeInnocence.lean`](../lean/GRF/E2InternalPolarityAndGenerativeInnocence.lean), [`lean/GRF/F2WisdomIndividuationAndNovelty.lean`](../lean/GRF/F2WisdomIndividuationAndNovelty.lean)

---

## 1. Scope & Methodological Guardrail

Phase D2 formalizes a **non-reductive normative-to-operative interface** linking F2's multi-clause wisdom and E2's cross-scope polarity/repair distinctions to supplied moral patiency, harm/benefit vectors, accountability, tragic conflicts, and contestable evaluator-inside-the-system governance. It explicitly does **not** derive "ought" from descriptive graphs alone, establish a scalar moral score, prove universal moral truth, or infer consciousness in any substrate.

## 2. Formal Results (`d2_t1`–`d2_t14`)

| Theorem | Summary | Axioms |
| --- | --- | --- |
| `d2_t1_same_descriptive_graph_distinct_supplied_obligations` | Identical descriptive admissibility structures carry incompatible supplied obligations (no derivation from descriptive admissibility alone). | `[]` |
| `d2_t2_normative_constraint_can_forbid_descriptively_fitting_act` | Supplied normative constraint can forbid a descriptively admissible/fitting act (`nonmoral wisdom ≠ moral permissibility`). | `[]` |
| `d2_t3_patiency_and_agency_four_way_separation` | All four `(hasPatiency, hasAgency)` combinations are pairwise distinct; neither entails the other. | `[]` |
| `d2_t4_substrate_independence_without_consciousness_claim` | Care duties depend strictly on supplied status rather than `substrateTag`, while identical output across substrates can carry distinct supplied patiency statuses. | `[]` |
| `d2_t5_scalar_sum_masks_vulnerable_participant_foreclosure` | Higher aggregate gain (`10 > 6`) masks vulnerable-patient foreclosure, refuting scalar moral aggregation. | `[]` |
| `d2_t6_local_win_incompatible_with_cross_scope_ethical_participation` | Links E2's `mixedThreeScopeField` (`e2_t1`) to vulnerable-scope obstruction violating `EthicallyFitsAcrossScopes`. | `[propext]` |
| `d2_t7_same_action_diverges_on_intent_knowledge_and_outcome` | Identical external action (`actionId = 7`) diverges pairwise across `(intent, knowledge, outcome)`. | `[]` |
| `d2_t8_accountability_and_restitution_distinct_from_descriptive_repair` | Reuses E2's `e2_t14`: identical descriptive repair traces carry distinct restitution records. | `[]` |
| `d2_t9_tragic_conflict_no_harm_free_option_without_collapse` | Finite conflict where every option harms at least one moral patient (zero fabricated harm-free winner). | `[]` |
| `d2_t10_epistemic_uncertainty_forbids_premature_moral_closure` | Reuses `classifyClosureWithDomain`: mixed benefit + uncertain-harm outcome fibers stay `.openPartial`, never `.closedUnique`. | `[propext]` |
| `d2_t11_anti_self_certification_forbids_evaluator_self_approval` | `proposer ≠ reviewer` strictly blocks any evaluator from certifying its own revision. | `[]` |
| `d2_t12_appeal_exit_and_provenance_mutually_independent` | Independent reviewer, provenance, appeal path, and exit path are mutually independent safeguards. | `[]` |
| `d2_t13_contestable_challenge_without_bypass` | Any actively challenged ruling suspends admission (`¬ AdmitsRevision`) without bypass. | `[]` |
| `d2_t14_applied_wisdom_interface_integrates_f2_wisdom_and_d2_patiency` | Integrates F2's `SatisfiesAllWisdomClauses`, D2's `respectsPatiency`, and `AdmitsRevision` — jointly satisfiable and mutually non-reducible. | `[]` |

## 3. Scope & Open Limitations

- Empirical determination of moral patiency remains an independent inquiry outside Lean.
- No normative framework is reduced to descriptive relational fitness or replaced by an optimization target.
