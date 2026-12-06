"""Phase I3 (Track C) — Mathematical Archaeology: Auditing Formal Foundations.

Pure Python standard library (zero probability, zero third-party packages).
Audits what existing mathematical formalisms import vs. eliminate, strictly
avoiding overgeneralization:
1. Theorem I3.1 (Spatial vs. Pointless Boundary):
   - Birkhoff Duality holds on D_4 = {0, a, b, 1}: 2/16 {0,1}-lattice
     homomorphisms recover exact element/point representation.
   - Fails completely on M_3 diamond (0/32 homomorphisms) and Specker 3-cycle
     edge-exclusivity condition (0/8 valuations): non-trivial relational
     compatibility exists strictly without classical point-individuals.
2. Theorem I3.2 (Aczel AFA / Coalgebraic Co-Constitution Without Regress):
   - Explicit mutual-determination coalgebra (Fitting <-> Articulation) has a
     unique canonical 2-class bisimulation quotient in 1 refinement step.
3. Chu / Birkhoff Polarity Symmetry:
   - Exact order-reversing isomorphism between B(X, T, R) and B(T, X, R^T) on
     an asymmetric 4 x 3 participation table.
4. Structured 6-Formalism Archaeological Audit Table.

Exports `experiments/phase_i_archaeology_results.json`.
MIT License (Joseph Michael Garrity, 2026) — applies to original code in experiments/.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT_JSON = HERE / "phase_i_archaeology_results.json"


def verify_spatial_vs_pointless_boundary() -> dict:
    """Theorem I3.1: Birkhoff spatial recovery on D_4 vs zero points on M_3 and Specker-3."""
    # 1. D_4 = {0, a, b, 1} distributive Boolean lattice
    d4_elems = ["0", "a", "b", "1"]
    def d4_meet(x, y):
        if x == y: return x
        if x == "0" or y == "0": return "0"
        if x == "1": return y
        if y == "1": return x
        return "0"
    def d4_join(x, y):
        if x == y: return x
        if x == "1" or y == "1": return "1"
        if x == "0": return y
        if y == "0": return x
        return "1"

    d4_homs = []
    for bits in itertools.product((0, 1), repeat=4):
        h = dict(zip(d4_elems, bits))
        if h["0"] != 0 or h["1"] != 1:
            continue
        if all(
            h[d4_meet(x, y)] == (h[x] & h[y]) and h[d4_join(x, y)] == (h[x] | h[y])
            for x in d4_elems for y in d4_elems
        ):
            d4_homs.append(h)
    assert len(d4_homs) == 2
    # Check Birkhoff reconstruction: x -> {h in points : h(x) == 1} is injective & order-isomorphic
    sigs = {x: tuple(h[x] for h in d4_homs) for x in d4_elems}
    assert len(set(sigs.values())) == 4

    # 2. M_3 diamond = {0, a, b, c, 1}
    m3_elems = ["0", "a", "b", "c", "1"]
    def m3_meet(x, y):
        if x == y: return x
        if x == "1": return y
        if y == "1": return x
        return "0"
    def m3_join(x, y):
        if x == y: return x
        if x == "0": return y
        if y == "0": return x
        return "1"

    m3_homs = []
    for bits in itertools.product((0, 1), repeat=5):
        h = dict(zip(m3_elems, bits))
        if h["0"] != 0 or h["1"] != 1:
            continue
        if all(
            h[m3_meet(x, y)] == (h[x] & h[y]) and h[m3_join(x, y)] == (h[x] | h[y])
            for x in m3_elems for y in m3_elems
        ):
            m3_homs.append(h)
    assert len(m3_homs) == 0

    # 3. Specker 3-cycle exclusivity frame: 3 edges (0,1), (1,2), (0,2), require x_i + x_j == 1 on each edge
    specker_points = [
        bits for bits in itertools.product((0, 1), repeat=3)
        if (bits[0] + bits[1] == 1) and (bits[1] + bits[2] == 1) and (bits[0] + bits[2] == 1)
    ]
    assert len(specker_points) == 0

    return {
        "D4_distributive_points": len(d4_homs),
        "D4_birkhoff_injective_recovery": len(set(sigs.values())) == 4,
        "M3_diamond_lattice_points": len(m3_homs),
        "Specker_3cycle_points": len(specker_points),
        "scope_note": "Set-element recovery fails specifically on non-distributive/contextual covers (M_3, Specker-3), NOT on distributive finite covers (D_4).",
    }


def verify_coalgebraic_coconstitution() -> dict:
    """Theorem I3.2: Mutual Fitting <-> Articulation co-constitution stabilizes
    canonically in 1 refinement step without infinite regress or ungrounded atoms.
    """
    states = ["Fitting", "Articulation"]
    trans = {
        "Fitting": {"fit": "Articulation"},
        "Articulation": {"art": "Fitting"},
    }
    # Partition refinement by observable actions + target class:
    part = {s: 0 for s in states}
    steps = 0
    while True:
        steps += 1
        sigs = {
            s: tuple(sorted((act, part[tgt]) for act, tgt in trans[s].items()))
            for s in states
        }
        uniq = sorted(set(sigs.values()))
        new_part = {s: uniq.index(sigs[s]) for s in states}
        if new_part == part:
            break
        part = new_part
    assert len(set(part.values())) == 2
    return {
        "states": states,
        "mutual_transition_graph": trans,
        "refinement_convergence_steps": steps,
        "canonical_quotient_classes": len(set(part.values())),
        "epistemic_caveat": "Shows circular mutual dependence is mathematically coherent; does not establish physical/ontological reality on its own.",
    }


def verify_chu_polarity_symmetry() -> dict:
    """Verify exact Birkhoff formal concept lattice duality B(X, T, R) ~= B(T, X, R^T)^op
    on an asymmetric 4 x 3 table (neither X nor T is forced mathematically primary).
    """
    X = [0, 1, 2, 3]
    T = ["t0", "t1", "t2"]
    R = {
        (0, "t0"),
        (1, "t0"), (1, "t1"),
        (2, "t1"), (2, "t2"),
        (3, "t2"),
    }

    def close_X(A: frozenset) -> tuple[frozenset, frozenset]:
        B = frozenset(t for t in T if all((x, t) in R for x in A))
        A2 = frozenset(x for x in X if all((x, t) in R for t in B))
        return A2, B

    def close_T(B: frozenset) -> tuple[frozenset, frozenset]:
        A = frozenset(x for x in X if all((x, t) in R for t in B))
        B2 = frozenset(t for t in T if all((x, t) in R for x in A))
        return B2, A

    concepts_XT = {
        close_X(frozenset(sub))
        for r in range(len(X) + 1)
        for sub in itertools.combinations(X, r)
    }
    concepts_TX = {
        close_T(frozenset(sub))
        for r in range(len(T) + 1)
        for sub in itertools.combinations(T, r)
    }
    # Check exact dual bijection (A, B) in concepts_XT <-> (B, A) in concepts_TX
    flipped = {(B, A) for (A, B) in concepts_XT}
    assert flipped == concepts_TX
    return {
        "X_size": len(X),
        "T_size": len(T),
        "R_edges": len(R),
        "concept_lattice_size": len(concepts_XT),
        "exact_order_reversing_duality_holds": flipped == concepts_TX,
    }


def archaeological_audit_table() -> list[dict]:
    return [
        {
            "formalism": "ZFC Set Theory (Extensionality + Foundation)",
            "silently_imports": "Pre-individuated elements x in X prior to any relation; acyclic membership epsilon-wellfoundedness.",
            "what_it_illuminates": "Exact finite combinatorics, quotients X/~, canonical refutation via finite countermodels.",
            "scoped_limit_for_grf": "Cannot derive first individuation without circularity; excludes mutual co-constitution at the primitive membership layer unless quotiented or modeled externally.",
        },
        {
            "formalism": "Standard Category Theory / Coalgebras",
            "silently_imports": "Fixed ambient objects, morphism equality, associative composition, or fixed behavioral functor F.",
            "what_it_illuminates": "Bisimulation identity, structural invariance up to isomorphism, universal lifting (Theorem I1.1).",
            "scoped_limit_for_grf": "Closed Hom-sets pull open reconditioning back into pre-enumerated transition libraries.",
        },
        {
            "formalism": "Chu Spaces & Birkhoff Galois Polarity",
            "silently_imports": "Stipulated dual carrier sets (X, T) and evaluation target K = {0,1} or [0,1].",
            "what_it_illuminates": "Symmetric co-determination without forcing objects before tests (exact B(X,T,R) ~= B(T,X,R^T)^op).",
            "scoped_limit_for_grf": "Too permissive on its own; requires external compositional/constraint-closure exclusions.",
        },
        {
            "formalism": "Point-Free Frames & Orthomodular Lattices",
            "silently_imports": "Background lattice meet/join/orthocomplement operations and distributivity or orthomodularity.",
            "what_it_illuminates": "Exact pointless compatibility without classical elements (Theorem I3.1: 0 points on M_3 and Specker-3).",
            "scoped_limit_for_grf": "Birkhoff duality recovers points on distributive finite covers (D_4), so pointlessness is regime-specific.",
        },
        {
            "formalism": "Non-Wellfounded Sets (Aczel AFA)",
            "silently_imports": "Axiom of Anti-Foundation bisimulation equality on accessible pointed graphs.",
            "what_it_illuminates": "Mathematically coherent mutual co-constitution without first-atom regress (Theorem I3.2).",
            "scoped_limit_for_grf": "Proves logical consistency of circular co-definition, NOT empirical/ontological necessity.",
        },
        {
            "formalism": "Homotopy Type Theory (Univalence)",
            "silently_imports": "Stratified type universes, path induction, and identity eliminators.",
            "what_it_illuminates": "Native representational invariance (equivalent structures are identical).",
            "scoped_limit_for_grf": "Still stipulates base types before relational co-determination can articulate them.",
        },
    ]


def main() -> None:
    print("=== Phase I3 (Track C): Mathematical Archaeology ===")
    sp = verify_spatial_vs_pointless_boundary()
    print(f"1. Theorem I3.1: D4 points={sp['D4_distributive_points']} (Birkhoff={sp['D4_birkhoff_injective_recovery']}); M3 points={sp['M3_diamond_lattice_points']}; Specker-3 points={sp['Specker_3cycle_points']}.")

    co = verify_coalgebraic_coconstitution()
    print(f"2. Theorem I3.2: Mutual Fitting<->Articulation quotient converged in {co['refinement_convergence_steps']} step(s) -> {co['canonical_quotient_classes']} canonical roles.")

    chu = verify_chu_polarity_symmetry()
    print(f"3. Chu/Birkhoff duality on {chu['X_size']}x{chu['T_size']} table: {chu['concept_lattice_size']} concepts, dual isomorphism={chu['exact_order_reversing_duality_holds']}.")

    audit = archaeological_audit_table()
    payload = {
        "theorem_I3_1_spatial_vs_pointless": sp,
        "theorem_I3_2_afa_coconstitution": co,
        "chu_polarity_symmetry": chu,
        "six_formalism_audit": audit,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Exported -> {OUT_JSON.name}")


if __name__ == "__main__":
    main()
