"""Pure-stdlib Probability-Free Formal Separation Suite for GRF Foundations.

Imports ONLY Python standard library modules (`itertools`, `json`, `pathlib`,
`sys`) — ZERO third-party packages, ZERO probability, ZERO quantum premises.

Verifies two sets of finite probability-free constructions:
A. The four formal constructions of *Before Information* Section 7:
   - Model 1 (§7.1 Props 1 & 2): Contextual quotient determination & bijection invariance.
   - Model 2 (§7.2): Admissibility does not entail generative continuation repertoire.
   - Model 3 (§7.3): Identical internal ordering does not entail contextual fitting.
   - Model 4 (§7.5): Canonical refinement surjection X/~_U ->> X/~_T (3 -> 2).
B. Four deeper non-reducibility / explanatory-asymmetry countermodels testing
   GRF against Strong Information-First and scalar local-viability accounts:
   - Model 5 (Quotient Non-Invertibility): Distinct contextual structures R_1, R_2
     induce isomorphic 2-class informational quotients on T yet split (2 vs 4 classes)
     under wider participation U supset T.
   - Model 6 (Finite Lawvere-Cantor Diagonal Non-Closure): Across ALL (2^3)^3 = 512
     possible internal encodings c : X -> (X -> {0,1}), the diagonal contextual test
     t_diag(x) = 1 - c(x)(x) is NEVER contained in c(X).
   - Model 7 (Cross-Scale Parasite Partial-Order Conflict): Local continuation rank
     in C (p: 3 > q: 2) reverses in wider context D (p: 1 < q: 3), ruling out a
     context-free scalar fitness rank and separating local viability from fitting.
   - Model 8 (Second-Order Reconditioning R -> R'): Separates trivializing collapse
     (2 -> 1 classes) from coherence-preserving generative reconditioning (2 -> 3).

Exports `experiments/foundational_grf_separations_results.json`.
MIT License (Joseph Michael Garrity, 2026) — applies to original code in experiments/.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT_JSON = HERE / "foundational_grf_separations_results.json"


def quotient_classes(X: list, T: list, R: dict[tuple, int]) -> list[tuple]:
    profiles = {x: frozenset(t for t in T if R.get((x, t), 0) == 1) for x in X}
    groups: dict[frozenset, list] = {}
    for x in X:
        groups.setdefault(profiles[x], []).append(x)
    return sorted(tuple(sorted(g)) for g in groups.values())


def verify_model_1_section_7_1() -> dict:
    """Propositions 1 & 2: Contextual determination & representational bijection invariance."""
    X = ["a", "b", "c"]
    T = ["u", "v"]
    R_flat = {(x, "u"): 1 for x in X}
    R_diff = {("a", "u"): 1, ("b", "v"): 1, ("c", "u"): 1, ("c", "v"): 1}

    q_flat = quotient_classes(X, T, R_flat)
    q_diff = quotient_classes(X, T, R_diff)
    assert len(q_flat) == 1 and len(q_diff) == 3

    # Verify Proposition 2 over all 3! x 2! = 12 label bijections
    bijections_checked = 0
    for px in itertools.permutations(X):
        map_x = dict(zip(X, px))
        for pt in itertools.permutations(T):
            map_t = dict(zip(T, pt))
            R_iso = {(map_x[x], map_t[t]): v for (x, t), v in R_diff.items()}
            q_iso = quotient_classes(X, T, R_iso)
            expected = sorted(tuple(sorted(map_x[x] for x in cls)) for cls in q_diff)
            assert q_iso == expected
            # Verify profile subset inclusions are preserved
            prof_orig = {x: {t for t in T if R_diff.get((x, t), 0) == 1} for x in X}
            prof_iso = {map_x[x]: {map_t[t] for t in T if R_iso.get((map_x[x], map_t[t]), 0) == 1} for x in X}
            for x1 in X:
                for x2 in X:
                    inc_orig = prof_orig[x1].issubset(prof_orig[x2])
                    inc_iso = prof_iso[map_x[x1]].issubset(prof_iso[map_x[x2]])
                    assert inc_orig == inc_iso
            bijections_checked += 1
    assert bijections_checked == 12
    return {
        "q_flat_classes": [list(c) for c in q_flat],
        "q_diff_classes": [list(c) for c in q_diff],
        "bijections_verified": bijections_checked,
    }


def verify_model_2_section_7_2() -> dict:
    """Section 7.2: Identical initial binary admissibility != continuation repertoire."""
    R_init = {("a", "u"): 1, ("b", "u"): 1}
    E = {("a", "k"): {"z0"}, ("b", "k"): {"z0", "z1"}}
    proj = {"z0": "C0", "z1": "C1"}
    H_a = sorted({proj[z] for z in E[("a", "k")]})
    H_b = sorted({proj[z] for z in E[("b", "k")]})
    assert R_init[("a", "u")] == R_init[("b", "u")] == 1
    assert H_a == ["C0"] and H_b == ["C0", "C1"] and len(H_a) < len(H_b)
    return {"admissible_in_u": True, "H_a_k": H_a, "H_b_k": H_b}


def verify_model_3_section_7_3() -> dict:
    """Section 7.3: Identical internal ordering rule != contextual fitness."""
    internal_partition = {"r1": [0, 1], "r2": [0, 1]}
    internal_rule = {"r1": (0, 1), "r2": (0, 1)}
    wider_fit_k = {"r1": True, "r2": False}
    assert internal_partition["r1"] == internal_partition["r2"]
    assert internal_rule["r1"] == internal_rule["r2"]
    assert wider_fit_k["r1"] != wider_fit_k["r2"]
    return {"identical_internal_ordering": True, "wider_fit_k": wider_fit_k}


def verify_model_4_section_7_5() -> dict:
    """Section 7.5: Refinement surjection X/~_U ->> X/~_T when T subset U."""
    X = ["a", "b", "c"]
    T = ["u", "w"]
    U = ["u", "w", "v"]
    R_U = {
        ("a", "u"): 1,
        ("c", "u"): 1,
        ("c", "v"): 1,
        ("b", "w"): 1,
    }
    R_T = {(x, t): v for (x, t), v in R_U.items() if t in T}
    q_T = quotient_classes(X, T, R_T)
    q_U = quotient_classes(X, U, R_U)
    assert q_T == [("a", "c"), ("b",)]
    assert q_U == [("a",), ("b",), ("c",)]
    # Verify canonical surjection mapping each U-class to a unique T-class containing it
    surj = {}
    for cu in q_U:
        matches = [ct for ct in q_T if set(cu).issubset(set(ct))]
        assert len(matches) == 1
        surj[str(list(cu))] = list(matches[0])
    assert {tuple(v) for v in surj.values()} == set(q_T)
    return {"q_T_classes": [list(c) for c in q_T], "q_U_classes": [list(c) for c in q_U], "canonical_surjection": surj}


def verify_model_5_quotient_non_invertibility() -> dict:
    """Model 5: Two distinct relations R_1, R_2 on X={0,1,2,3} have ISOMORPHIC 2-class
    informational quotients on T yet diverge (2 vs 4 classes) under wider context U supset T.
    """
    X = [0, 1, 2, 3]
    T = ["t0", "t1"]
    U = ["t0", "t1", "t2"]
    base = {(0, "t0"): 1, (1, "t0"): 1, (2, "t1"): 1, (3, "t1"): 1}
    R1_U = dict(base)
    R2_U = {**base, (0, "t2"): 1, (2, "t2"): 1}

    q1_T = quotient_classes(X, T, base)
    q2_T = quotient_classes(X, T, base)
    assert q1_T == q2_T == [(0, 1), (2, 3)]

    q1_U = quotient_classes(X, U, R1_U)
    q2_U = quotient_classes(X, U, R2_U)
    assert len(q1_U) == 2 and len(q2_U) == 4
    return {
        "quotients_on_T_identical": True,
        "R1_U_classes": [list(c) for c in q1_U],
        "R2_U_classes": [list(c) for c in q2_U],
    }


def verify_model_6_lawvere_cantor_diagonal() -> dict:
    """Model 6: Exhaustively proves over ALL (2^3)^3 = 512 encodings c : X -> (X -> {0,1})
    that the diagonal test t_diag(x) = 1 - c(x)(x) never belongs to c(X).
    """
    all_tests = list(itertools.product((0, 1), repeat=3))  # 8 tests
    total = 0
    excluded = 0
    for c in itertools.product(all_tests, repeat=3):
        total += 1
        t_diag = tuple(1 - c[x][x] for x in range(3))
        if t_diag not in c:
            excluded += 1
    assert total == 512 and excluded == 512
    return {
        "carrier_size": 3,
        "total_internal_encodings_checked": total,
        "diagonal_excluded_count": excluded,
        "self_contained_informational_closure_possible": False,
    }


def verify_model_7_cross_scale_parasite() -> dict:
    """Model 7: Cross-scale partial-order reversal separating local viability in C
    from wider generative participation in D supset C.
    """
    # Continuation repertoires and host viability:
    repertoire_C = {"p_parasite": 3, "q_mutualist": 2}
    repertoire_D = {"p_parasite": 1, "q_mutualist": 3}
    assert repertoire_C["p_parasite"] > repertoire_C["q_mutualist"]
    assert repertoire_D["p_parasite"] < repertoire_D["q_mutualist"]
    # Neither strictly dominates the other across (C, D) -> genuinely incomparable partial order
    p_dom_q = (repertoire_C["p_parasite"] >= repertoire_C["q_mutualist"]) and (repertoire_D["p_parasite"] >= repertoire_D["q_mutualist"])
    q_dom_p = (repertoire_C["q_mutualist"] >= repertoire_C["p_parasite"]) and (repertoire_D["q_mutualist"] >= repertoire_D["p_parasite"])
    assert not p_dom_q and not q_dom_p
    return {
        "local_C_repertoire": repertoire_C,
        "wider_D_repertoire": repertoire_D,
        "total_scalar_order_possible": False,
    }


def verify_model_8_second_order_reconditioning() -> dict:
    """Model 8: Second-order reconditioning R -> R' contrasting trivializing collapse
    (2 -> 1 class) against coherence-preserving generative reconditioning (2 -> 3 classes).
    """
    X = ["a", "b", "c"]
    T0 = ["u", "v"]
    R0 = {("a", "u"): 1, ("b", "u"): 1, ("c", "v"): 1}
    q0 = quotient_classes(X, T0, R0)
    assert q0 == [("a", "b"), ("c",)]

    # Reconditioning 1: Collapse (merges distinctions into degenerate single universal pass)
    T_col = ["u_merged"]
    R_col = {(x, "u_merged"): 1 for x in X}
    q_col = quotient_classes(X, T_col, R_col)
    assert q_col == [("a", "b", "c")]

    # Reconditioning 2: Generative extension preserves T0 distinctions while opening w
    T_gen = ["u", "v", "w"]
    R_gen = {**R0, ("a", "w"): 1, ("c", "w"): 1}
    q_gen = quotient_classes(X, T_gen, R_gen)
    assert q_gen == [("a",), ("b",), ("c",)]
    return {
        "initial_R0_classes": [list(c) for c in q0],
        "collapse_R_col_classes": [list(c) for c in q_col],
        "generative_R_gen_classes": [list(c) for c in q_gen],
    }


def main() -> None:
    print("=== Probability-Free Foundational GRF Separation Suite ===")
    m1 = verify_model_1_section_7_1()
    m2 = verify_model_2_section_7_2()
    m3 = verify_model_3_section_7_3()
    m4 = verify_model_4_section_7_5()
    m5 = verify_model_5_quotient_non_invertibility()
    m6 = verify_model_6_lawvere_cantor_diagonal()
    m7 = verify_model_7_cross_scale_parasite()
    m8 = verify_model_8_second_order_reconditioning()

    print(f"[OK] Model 1 (Sec 7.1 Props 1-2): {len(m1['q_flat_classes'])} vs {len(m1['q_diff_classes'])} classes; {m1['bijections_verified']}/12 bijections invariant.")
    print(f"[OK] Model 2 (Sec 7.2): identical initial admissibility in u; continuation sizes {len(m2['H_a_k'])} vs {len(m2['H_b_k'])}.")
    print(f"[OK] Model 3 (Sec 7.3): identical internal order; wider compatibility differs {m3['wider_fit_k']}.")
    print(f"[OK] Model 4 (Sec 7.5): canonical surjection {len(m4['q_U_classes'])} -> {len(m4['q_T_classes'])} classes.")
    print(f"[OK] Model 5 (Quotient Non-Invertibility): identical 2-class quotients on T split to {len(m5['R1_U_classes'])} vs {len(m5['R2_U_classes'])} on U.")
    print(f"[OK] Model 6 (Lawvere-Cantor Diagonal): {m6['diagonal_excluded_count']}/{m6['total_internal_encodings_checked']} encodings fail closure.")
    print(f"[OK] Model 7 (Cross-Scale Partial Order): C {m7['local_C_repertoire']} reverses in D {m7['wider_D_repertoire']}.")
    print(f"[OK] Model 8 (Second-Order Reconditioning): R0 (2) -> collapse (1) vs generative (3).")

    payload = {
        "model_1_section_7_1": m1,
        "model_2_section_7_2": m2,
        "model_3_section_7_3": m3,
        "model_4_section_7_5": m4,
        "model_5_quotient_non_invertibility": m5,
        "model_6_lawvere_cantor_diagonal": m6,
        "model_7_cross_scale_parasite": m7,
        "model_8_second_order_reconditioning": m8,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Exported -> {OUT_JSON.name}")


if __name__ == "__main__":
    main()
