"""Phase I2 (Track B) — Multiscale Generative Fitness & Constraint Closure.

Pure Python standard library (zero probability, zero quantum mechanics, zero
scalar wisdom score, zero third-party packages). Engages Montevil-Mossio (2015)
constraint closure and Kolchinsky-Wolpert (2018) semantic viability directly
across nested scales S_1 subset S_2.

Proves and exports:
1. Theorem I2.1 (Six-Way Structural Independence): Six exact archetypes
   (`crystal`, `noise`, `monoculture`, `parasite`, `collapse`, `generative_fit`)
   yield 6 strictly distinct Boolean 6-tuples across:
   (Coh_S1, Closed_S1, Conseq_S1, Gen_S1, Closed_S2, Gen_S2).
2. Theorem I2.2 (Faithful Coarsening Invariance): Merging symmetric micro-roles
   via an exact bisimulation quotient (6 -> 4 nodes) preserves closure and
   generativity, whereas a non-faithful (lossy) merge destroys them.
3. Theorem I2.3 (Multiscale Partial-Order Incomparability): Two genuine
   multiscale-generative models (`gen_A`, `gen_B`) satisfy all 6 properties yet
   reverse rank between micro-differentiation (2 vs 3) and macro-resilience
   (3 vs 2), proving non-total comparability and exposing the boundary-selection
   problem.

Exports `experiments/phase_i_multiscale_results.json`.
MIT License (Joseph Michael Garrity, 2026) — applies to original code in experiments/.
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT_JSON = HERE / "phase_i_multiscale_results.json"


def quotient_count(X: list, T: list, R: dict[tuple, int]) -> int:
    profs = {frozenset(t for t in T if R.get((x, t), 0) == 1) for x in X}
    return len(profs)


def is_coherent(X: list, T: list, R: dict[tuple, int], excl_pairs: list[tuple]) -> bool:
    """Coherence: at least one realization has non-empty admissible participation
    and no single realization simultaneously activates an excluded test pair.
    """
    if not X:
        return False
    has_active = any(any(R.get((x, t), 0) == 1 for t in T) for x in X)
    if not has_active:
        return False
    for x in X:
        for t1, t2 in excl_pairs:
            if R.get((x, t1), 0) == 1 and R.get((x, t2), 0) == 1:
                return False
    return True


def is_constraint_closed(C_scale: set[str], edges: list[tuple[str, str]], broken_nodes: set[str]) -> bool:
    """Montevil-Mossio (2015) organizational closure at scale C_scale:
    Non-empty, contains zero broken constraints, and every constraint c in C_scale
    has at least one internal maintainer (c', c) in edges with c' in C_scale.
    """
    if not C_scale or any(c in broken_nodes for c in C_scale):
        return False
    maintainers = {c: False for c in C_scale}
    for src, dst in edges:
        if src in C_scale and dst in C_scale and src not in broken_nodes and dst not in broken_nodes:
            maintainers[dst] = True
    return all(maintainers.values())


def evaluate_multiscale_system(sys_def: dict) -> dict:
    C1 = set(sys_def["C1"])
    C2 = set(sys_def["C2"])
    assert C1.issubset(C2)
    edges = [tuple(e) for e in sys_def["enables"]]
    broken = set(sys_def.get("broken_nodes", []))
    X = sys_def["X"]
    T1 = sys_def["T1"]
    R1 = {tuple(k.split("|")): v for k, v in sys_def["R1"].items()}
    T2 = sys_def["T2"]
    R2 = {tuple(k.split("|")): v for k, v in sys_def["R2"].items()}
    excl1 = [tuple(p) for p in sys_def.get("excl1", [])]
    excl2 = [tuple(p) for p in sys_def.get("excl2", [])]

    coh1 = is_coherent(X, T1, R1, excl1)
    closed1 = coh1 and is_constraint_closed(C1, edges, broken)
    q1 = quotient_count(X, T1, R1)
    conseq1 = q1 >= 2

    coh2 = is_coherent(X, T2, R2, excl2)
    closed2 = coh2 and is_constraint_closed(C2, edges, broken)
    q2 = quotient_count(X, T2, R2)

    valid_gen1 = 0
    valid_gen2 = 0
    for p in sys_def.get("reconditionings", []):
        p_edges = [tuple(e) for e in p["enables"]]
        p_broken = set(p.get("broken_nodes", []))
        p_T1 = p["T1"]
        p_R1 = {tuple(k.split("|")): v for k, v in p["R1"].items()}
        p_T2 = p["T2"]
        p_R2 = {tuple(k.split("|")): v for k, v in p["R2"].items()}
        p_excl1 = [tuple(x) for x in p.get("excl1", [])]
        p_excl2 = [tuple(x) for x in p.get("excl2", [])]

        ok1 = (
            is_coherent(X, p_T1, p_R1, p_excl1)
            and is_constraint_closed(C1, p_edges, p_broken)
            and quotient_count(X, p_T1, p_R1) >= 2
            and (p_R1 != R1 or p_T1 != T1)
        )
        ok2 = (
            ok1
            and is_coherent(X, p_T2, p_R2, p_excl2)
            and is_constraint_closed(C2, p_edges, p_broken)
            and quotient_count(X, p_T2, p_R2) >= 2
        )
        if ok1:
            valid_gen1 += 1
        if ok2:
            valid_gen2 += 1

    sig = (coh1, closed1, conseq1, valid_gen1 >= 1, closed2, valid_gen2 >= 1)
    return {
        "signature": list(sig),
        "Coh_S1": coh1,
        "Closed_S1": closed1,
        "Conseq_S1": conseq1,
        "Gen_S1": valid_gen1 >= 1,
        "Closed_S2": closed2,
        "Gen_S2": valid_gen2 >= 1,
        "q_S1_classes": q1,
        "q_S2_classes": q2,
        "valid_S1_reconditionings": valid_gen1,
        "valid_S2_reconditionings": valid_gen2,
    }


def build_six_archetypes() -> dict:
    """Theorem I2.1: Six finite systems producing 6 strictly distinct signatures."""
    X3 = ["x0", "x1", "x2"]
    # 1. Crystal: coherent & closed across S1, S2, zero consequentiality (1 class), zero recond
    crystal = {
        "C1": ["c1", "c2"],
        "C2": ["c1", "c2", "c3"],
        "enables": [["c1", "c2"], ["c2", "c1"], ["c2", "c3"], ["c3", "c2"]],
        "X": X3,
        "T1": ["u"],
        "R1": {f"{x}|u": 1 for x in X3},
        "T2": ["u", "w"],
        "R2": {**{f"{x}|u": 1 for x in X3}, **{f"{x}|w": 1 for x in X3}},
        "reconditionings": [],
    }
    # 2. Noise: raw differences (3 classes) yet violates exclusion (x0 hits u & v!) & ungrounded
    noise = {
        "C1": ["c1", "c2"],
        "C2": ["c1", "c2", "c3"],
        "enables": [["c1", "c2"]],  # c1 has no maintainer -> unclosed!
        "X": X3,
        "T1": ["u", "v"],
        "R1": {"x0|u": 1, "x0|v": 1, "x1|u": 1, "x2|v": 1},
        "excl1": [["u", "v"]],
        "T2": ["u", "v"],
        "R2": {"x0|u": 1, "x0|v": 1, "x1|u": 1, "x2|v": 1},
        "excl2": [["u", "v"]],
        "reconditionings": [],
    }
    # 3. Monoculture: coherent + closed + locally consequential, ZERO closure-preserving reconds
    monoculture = {
        "C1": ["c1", "c2"],
        "C2": ["c1", "c2", "c3"],
        "enables": [["c1", "c2"], ["c2", "c1"], ["c2", "c3"], ["c3", "c2"]],
        "X": X3,
        "T1": ["u", "v"],
        "R1": {"x0|u": 1, "x1|u": 1, "x2|v": 1},
        "T2": ["u", "v", "w"],
        "R2": {"x0|u": 1, "x1|u": 1, "x2|v": 1, "x2|w": 1},
        "reconditionings": [
            # Attempted perturbation breaks c2 maintainer -> fails closure!
            {
                "enables": [["c1", "c2"], ["c2", "c3"]],
                "T1": ["u", "v", "p"],
                "R1": {"x0|u": 1, "x1|u": 1, "x1|p": 1, "x2|v": 1},
                "T2": ["u", "v", "w", "p"],
                "R2": {"x0|u": 1, "x1|u": 1, "x1|p": 1, "x2|v": 1},
            }
        ],
    }
    # 4. Parasite: coherent, closed, consequential AND locally generative in S1,
    #    yet kills host node h in S2 (broken_nodes=['h'] -> Closed_S2=False, Gen_S2=False)!
    parasite = {
        "C1": ["p1", "p2"],
        "C2": ["p1", "p2", "h"],
        "enables": [["p1", "p2"], ["p2", "p1"], ["h", "p1"], ["p2", "h"]],
        "broken_nodes": ["h"],  # parasite degrades host h at macro scale S2
        "X": X3,
        "T1": ["u", "v"],
        "R1": {"x0|u": 1, "x1|u": 1, "x2|v": 1},
        "T2": ["u", "v", "w"],
        "R2": {"x0|u": 1, "x1|u": 1, "x2|v": 1, "x0|w": 1},
        "reconditionings": [
            {
                "enables": [["p1", "p2"], ["p2", "p1"], ["h", "p1"], ["p2", "h"]],
                "broken_nodes": ["h"],
                "T1": ["u", "v", "m"],
                "R1": {"x0|u": 1, "x1|u": 1, "x1|m": 1, "x2|v": 1},
                "T2": ["u", "v", "w", "m"],
                "R2": {"x0|u": 1, "x1|u": 1, "x1|m": 1, "x2|v": 1, "x0|w": 1},
            }
        ],
    }
    # 5. Collapse: internally coherent (no excl), consequential (2 classes), yet unclosed at S1 & S2
    collapse = {
        "C1": ["c1", "c2"],
        "C2": ["c1", "c2", "c3"],
        "enables": [["c1", "c2"]],  # c1 not maintained even in S1!
        "X": X3,
        "T1": ["u", "v"],
        "R1": {"x0|u": 1, "x1|u": 1, "x2|v": 1},
        "T2": ["u", "v", "w"],
        "R2": {"x0|u": 1, "x1|u": 1, "x2|v": 1, "x2|w": 1},
        "reconditionings": [],
    }
    # 6. Generative Fit: coherent, closed at S1 & S2, consequential, AND admits grammar-expanding
    #    reconditioning preserving closure at BOTH S1 and S2!
    generative_fit = {
        "C1": ["m1", "m2", "a"],
        "C2": ["m1", "m2", "a", "b", "h1", "h2"],
        "enables": [
            ["m1", "a"], ["m2", "a"], ["a", "m1"], ["a", "m2"],
            ["a", "b"], ["b", "h1"], ["b", "h2"], ["h1", "a"], ["h2", "a"],
        ],
        "X": X3,
        "T1": ["u", "v"],
        "R1": {"x0|u": 1, "x1|u": 1, "x2|v": 1},
        "T2": ["u", "v", "w"],
        "R2": {"x0|u": 1, "x1|u": 1, "x2|v": 1, "x0|w": 1},
        "reconditionings": [
            {
                "enables": [
                    ["m1", "a"], ["m2", "a"], ["a", "m1"], ["a", "m2"],
                    ["a", "b"], ["b", "h1"], ["b", "h2"], ["h1", "a"], ["h2", "a"],
                ],
                "T1": ["u", "v", "g1"],
                "R1": {"x0|u": 1, "x1|u": 1, "x1|g1": 1, "x2|v": 1},
                "T2": ["u", "v", "w", "g1"],
                "R2": {"x0|u": 1, "x1|u": 1, "x1|g1": 1, "x2|v": 1, "x0|w": 1},
            }
        ],
    }

    archetypes = {
        "crystal": crystal,
        "noise": noise,
        "monoculture": monoculture,
        "parasite": parasite,
        "collapse": collapse,
        "generative_fit": generative_fit,
    }
    evals = {k: evaluate_multiscale_system(v) for k, v in archetypes.items()}
    sigs = {k: tuple(res["signature"]) for k, res in evals.items()}
    assert len(set(sigs.values())) == 6, f"Expected 6 distinct signatures, got {sigs}"
    assert sigs["crystal"] == (True, True, False, False, True, False)
    assert sigs["noise"] == (False, False, True, False, False, False)
    assert sigs["monoculture"] == (True, True, True, False, True, False)
    assert sigs["parasite"] == (True, True, True, True, False, False)
    assert sigs["collapse"] == (True, False, True, False, False, False)
    assert sigs["generative_fit"] == (True, True, True, True, True, True)
    return {"raw_defs": archetypes, "evaluations": evals}


def verify_coarsening_invariance(gen_fit_def: dict) -> dict:
    """Theorem I2.2: Faithful bisimulation coarsening (6 -> 4 nodes) preserves all
    multiscale closure & generativity invariants; non-faithful coarsening breaks them.
    """
    orig = evaluate_multiscale_system(gen_fit_def)

    # Faithful coarsening pi: {m1, m2} -> m, {h1, h2} -> h (6 -> 4 nodes)
    pi = {"m1": "m", "m2": "m", "a": "a", "b": "b", "h1": "h", "h2": "h"}
    coarsened = dict(gen_fit_def)
    coarsened["C1"] = sorted({pi[c] for c in gen_fit_def["C1"]})
    coarsened["C2"] = sorted({pi[c] for c in gen_fit_def["C2"]})
    coarsened["enables"] = sorted({(pi[u], pi[v]) for u, v in gen_fit_def["enables"]})
    coarsened["reconditionings"] = [
        {
            **r,
            "enables": sorted({(pi[u], pi[v]) for u, v in r["enables"]}),
        }
        for r in gen_fit_def["reconditionings"]
    ]
    eval_faithful = evaluate_multiscale_system(coarsened)
    assert eval_faithful["signature"] == orig["signature"] == [True, True, True, True, True, True]

    # Non-faithful (lossy) coarsening: drops b->h link (representing improper boundary collapse)
    bad = dict(coarsened)
    bad["enables"] = [e for e in coarsened["enables"] if e[1] != "h"]
    eval_bad = evaluate_multiscale_system(bad)
    assert eval_bad["Closed_S2"] is False and eval_bad["signature"] != orig["signature"]

    return {
        "orig_nodes": len(gen_fit_def["C2"]),
        "faithful_coarsened_nodes": len(coarsened["C2"]),
        "signature_invariant_under_faithful_coarsening": eval_faithful["signature"] == orig["signature"],
        "signature_broken_under_lossy_coarsening": eval_bad["signature"] != orig["signature"],
        "faithful_signature": eval_faithful["signature"],
        "lossy_signature": eval_bad["signature"],
    }


def verify_partial_order_incomparability() -> dict:
    """Theorem I2.3: Two multiscale-generative systems gen_A and gen_B reverse ranks
    between micro-differentiation (q_S1: 2 vs 3) and macro-resilience (valid S2 reconds: 3 vs 2).
    """
    X3 = ["x0", "x1", "x2"]
    base_edges = [["c1", "c2"], ["c2", "c1"], ["c2", "h"], ["h", "c1"]]

    # gen_A: 2 classes at S1, 3 distinct valid S2 reconditionings
    gen_A = {
        "C1": ["c1", "c2"],
        "C2": ["c1", "c2", "h"],
        "enables": base_edges,
        "X": X3,
        "T1": ["u", "v"],
        "R1": {"x0|u": 1, "x1|u": 1, "x2|v": 1},  # 2 classes
        "T2": ["u", "v", "w"],
        "R2": {"x0|u": 1, "x1|u": 1, "x2|v": 1, "x0|w": 1},
        "reconditionings": [
            {"enables": base_edges, "T1": ["u", "v", "g1"], "R1": {"x0|u": 1, "x1|u": 1, "x1|g1": 1, "x2|v": 1}, "T2": ["u", "v", "w", "g1"], "R2": {"x0|u": 1, "x1|u": 1, "x1|g1": 1, "x2|v": 1}},
            {"enables": base_edges, "T1": ["u", "v", "g2"], "R1": {"x0|u": 1, "x1|u": 1, "x0|g2": 1, "x2|v": 1}, "T2": ["u", "v", "w", "g2"], "R2": {"x0|u": 1, "x1|u": 1, "x0|g2": 1, "x2|v": 1}},
            {"enables": base_edges, "T1": ["u", "v", "g3"], "R1": {"x0|u": 1, "x1|u": 1, "x2|g3": 1, "x2|v": 1}, "T2": ["u", "v", "w", "g3"], "R2": {"x0|u": 1, "x1|u": 1, "x2|g3": 1, "x2|v": 1}},
        ],
    }
    # gen_B: 3 classes at S1, 2 distinct valid S2 reconditionings
    gen_B = {
        "C1": ["c1", "c2"],
        "C2": ["c1", "c2", "h"],
        "enables": base_edges,
        "X": X3,
        "T1": ["u", "v"],
        "R1": {"x0|u": 1, "x1|u": 1, "x1|v": 1, "x2|v": 1},  # 3 classes!
        "T2": ["u", "v", "w"],
        "R2": {"x0|u": 1, "x1|u": 1, "x1|v": 1, "x2|v": 1, "x0|w": 1},
        "reconditionings": [
            {"enables": base_edges, "T1": ["u", "v", "g1"], "R1": {"x0|u": 1, "x1|u": 1, "x1|v": 1, "x0|g1": 1, "x2|v": 1}, "T2": ["u", "v", "w", "g1"], "R2": {"x0|u": 1, "x1|u": 1, "x1|v": 1, "x0|g1": 1, "x2|v": 1}},
            {"enables": base_edges, "T1": ["u", "v", "g2"], "R1": {"x0|u": 1, "x1|u": 1, "x1|v": 1, "x2|g2": 1, "x2|v": 1}, "T2": ["u", "v", "w", "g2"], "R2": {"x0|u": 1, "x1|u": 1, "x1|v": 1, "x2|g2": 1, "x2|v": 1}},
        ],
    }
    eA = evaluate_multiscale_system(gen_A)
    eB = evaluate_multiscale_system(gen_B)
    assert eA["signature"] == eB["signature"] == [True, True, True, True, True, True]
    assert eA["q_S1_classes"] == 2 < 3 == eB["q_S1_classes"]
    assert eA["valid_S2_reconditionings"] == 3 > 2 == eB["valid_S2_reconditionings"]
    return {
        "gen_A": eA,
        "gen_B": eB,
        "strictly_incomparable": True,
        "open_problem": "Boundary-selection problem: what independently justifies S_2 as evaluation horizon?",
    }


def main() -> None:
    print("=== Phase I2 (Track B): Multiscale Generative Fitness & Constraint Closure ===")
    arch = build_six_archetypes()
    for name, res in arch["evaluations"].items():
        print(f"  {name:15s}: sig={res['signature']}")
    print("1. Theorem I2.1: All 6 structural archetypes strictly separated across 6 Boolean criteria.")

    coars = verify_coarsening_invariance(arch["raw_defs"]["generative_fit"])
    print(f"2. Theorem I2.2: Faithful coarsening ({coars['orig_nodes']}->{coars['faithful_coarsened_nodes']} nodes) invariant={coars['signature_invariant_under_faithful_coarsening']}; lossy broken={coars['signature_broken_under_lossy_coarsening']}.")

    pord = verify_partial_order_incomparability()
    print(f"3. Theorem I2.3: gen_A (S1={pord['gen_A']['q_S1_classes']}, S2_rec={pord['gen_A']['valid_S2_reconditionings']}) vs gen_B (S1={pord['gen_B']['q_S1_classes']}, S2_rec={pord['gen_B']['valid_S2_reconditionings']}) strictly incomparable.")

    payload = {
        "theorem_I2_1_six_archetypes": arch["evaluations"],
        "theorem_I2_2_coarsening_invariance": coars,
        "theorem_I2_3_partial_order_incomparability": pord,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Exported -> {OUT_JSON.name}")


if __name__ == "__main__":
    main()
