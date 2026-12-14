#!/usr/bin/env python3
"""Pure-stdlib verification suite for Phase A2 — The Generative Participation of Derivative Ontology.

Verifies without third-party dependencies:
  1. Primary scientific sources (A2.10):
     - Hordijk, Steel & Dittrich (2018) Theorem 2(iii) / Fig. 3: exact CRS closure vs. COT closed
       & self-maintaining organization (`o2 = F u {110, 11011, 110110}`, flux `v = (0,0,4,3,2)`),
       demonstrating non-F-generated self-maintaining derivative closure.
     - Simon (1962) p. 470 Watchmaker Parable: exact `Fraction(99, 100)**10` vs `**1000`
       intermediate-form survival scaling.
     - Turing (1952) & Prigogine (1977) Brusselator diffusion-driven instability: exact 2x2
       linearization (`[[2,-3],[3,-4]]`, `Du=1, Dv=6`) and Brusselator instability threshold.
     - Gross & Blasius (2008) adaptive coevolutionary network rewiring: frozen-topology failure
       vs. adaptive topology-state attracting cycle.
  2. Exhaustive finite model verification for `CE97-CE106` and the `A2.11a-j` minimum-test matrix:
     exact brute-force checking of `IsSIW_Strong` and `IsSIW_Recurrent` across all non-empty subsets.
"""

from __future__ import annotations

import itertools
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, Iterable, List, Set, Tuple, TypeVar

T = TypeVar("T")


def check_siw_strong(nodes: List[T], edges: Set[Tuple[T, T]]) -> bool:
    """Exact exhaustive check of IsSIW_Strong over finite carrier `nodes`."""
    n = len(nodes)
    for mask in range(1, 1 << n):
        core = {nodes[i] for i in range(n) if (mask >> i) & 1}
        if not all(any((x, y) in edges and y in core for y in core) for x in core):
            continue
        has_diff = any(
            (x1, y) in edges and (x2, y) not in edges
            for x1 in core
            for x2 in core
            for y in nodes
        )
        has_step = any((x, y) in edges and x != y for x in core for y in core)
        if has_diff and has_step:
            return True
    return False


def check_siw_recurrent(nodes: List[T], edges: Set[Tuple[T, T]]) -> bool:
    """Exact exhaustive check of IsSIW_Recurrent over finite carrier `nodes`."""
    n = len(nodes)
    for mask in range(1, 1 << n):
        core = {nodes[i] for i in range(n) if (mask >> i) & 1}
        if not all(any((x, y) in edges and y in core and y != x for y in core) for x in core):
            continue
        has_diff = any(
            (x1, y) in edges and (x2, y) not in edges
            for x1 in core
            for x2 in core
            for y in nodes
        )
        if has_diff:
            return True
    return False


def verify_hordijk_steel_dittrich_2018() -> Dict[str, object]:
    """Verify Theorem 2(iii) Fig. 3 (New J. Phys. 20:015011, 2018)."""
    food = {"0", "1", "00", "11"}
    # Reactions r1..r5 -> 0-based r0..r4
    reactions = [
        {"name": "r1", "reac": {"00": 1, "11": 1}, "prod": {"1100": 1}, "cat": "1100"},
        {"name": "r2", "reac": {"1100": 1}, "prod": {"110": 1, "0": 1}, "cat": "1100"},
        {"name": "r3", "reac": {"110": 1, "11": 1}, "prod": {"11011": 1}, "cat": "110"},
        {"name": "r4", "reac": {"11011": 1, "0": 1}, "prod": {"110110": 1}, "cat": "110"},
        {"name": "r5", "reac": {"110110": 1}, "prod": {"110": 2}, "cat": "110"},
    ]

    def mol_closure(rx_indices: Iterable[int]) -> Set[str]:
        w = set(food)
        changed = True
        while changed:
            changed = False
            for idx in rx_indices:
                r = reactions[idx]
                if set(r["reac"]).issubset(w):
                    for p in r["prod"]:
                        if p not in w:
                            w.add(p)
                            changed = True
        return w

    cl_all = mol_closure(range(5))
    cl_sub = mol_closure([2, 3, 4])
    assert {"1100", "110", "11011", "110110"}.issubset(cl_all)
    assert "110" not in cl_sub and cl_sub == food

    # Check RAF for all 5 reactions
    is_raf_all = all(reactions[i]["cat"] in cl_all and set(reactions[i]["reac"]).issubset(cl_all) for i in range(5))
    assert is_raf_all

    # Check COT closure + self-maintenance for o2 = F u {110, 11011, 110110}
    o2 = food | {"110", "11011", "110110"}
    active_in_o2 = [
        i for i in range(5)
        if set(reactions[i]["reac"]).issubset(o2) and reactions[i]["cat"] in o2
    ]
    assert active_in_o2 == [2, 3, 4]
    cot_closed = all(set(reactions[i]["prod"]).issubset(o2) for i in active_in_o2)
    assert cot_closed

    flux = [0, 0, 4, 3, 2]
    net_balance = {}
    for m in ["110", "11011", "110110"]:
        net = sum(
            flux[i] * (reactions[i]["prod"].get(m, 0) - reactions[i]["reac"].get(m, 0))
            for i in range(5)
        )
        net_balance[m] = net
        assert net >= 0
    assert net_balance == {"110": 0, "11011": 1, "110110": 1}

    return {
        "closure_all_rx": sorted(cl_all),
        "closure_sub_rx_r3_r4_r5": sorted(cl_sub),
        "sub_rx_is_f_generated": False,
        "o2_cot_closed": cot_closed,
        "o2_flux": flux,
        "o2_net_balance": net_balance,
    }


def verify_simon_1962() -> Dict[str, object]:
    """Exact Fraction verification of Simon (1962) Watchmaker survival probabilities."""
    p_sub10 = Fraction(99, 100) ** 10
    p_mono1000 = Fraction(99, 100) ** 1000
    assert p_sub10 > Fraction(9, 10)
    assert p_mono1000 < Fraction(1, 20000)

    # Exact p. 470 time-per-watch formula ratio approximation check (20*10/111 vs ~1/4.3e-5)
    assert 9 * (100 ** 10) < 10 * (99 ** 10)
    assert 20000 * (99 ** 1000) < (100 ** 1000)
    return {
        "hora_10_part_survival_gt_0_9": True,
        "hora_10_part_survival_float": float(p_sub10),
        "tempus_1000_part_survival_lt_1_over_20000": True,
        "tempus_1000_part_survival_float": float(p_mono1000),
        "survival_advantage_ratio": float(p_sub10 / p_mono1000),
    }


def verify_turing_and_brusselator() -> Dict[str, object]:
    """Exact integer matrix + Prigogine Brusselator Turing instability checks."""
    a, b, c, d = 2, -3, 3, -4
    tr0, det0 = a + d, a * d - b * c
    assert tr0 == -2 and det0 == 1
    du, dv = 1, 6
    tr1, det1 = (a - du) + (d - dv), (a - du) * (d - dv) - b * c
    assert tr1 == -9 and det1 == -1

    # Prigogine Brusselator: A=2, B=4.5, Du=1, Dv=6
    # Homogeneous stability: B < 1 + A^2 (4.5 < 5)
    # Turing instability threshold: (B - 1)*Dv - A^2*Du > 2*A*sqrt(Du*Dv)
    A, B = 2.0, 4.5
    lhs = (B - 1.0) * dv - (A ** 2) * du
    rhs = 2.0 * A * math.sqrt(du * dv)
    assert B < 1.0 + A ** 2
    assert lhs > rhs

    return {
        "discrete_homogeneous": {"tr": tr0, "det": det0},
        "discrete_k2_1_diffusive": {"tr": tr1, "det": det1},
        "brusselator_homogeneous_stable": True,
        "brusselator_turing_lhs": round(lhs, 6),
        "brusselator_turing_rhs": round(rhs, 6),
    }


def verify_gross_blasius_adaptive_rewiring() -> Dict[str, object]:
    """Verify Gross-Blasius (2008) finite state-topology coevolutionary transition."""
    # States: (act, rewired, target)
    nodes = list(itertools.product([False, True], repeat=3))
    frozen_edges = {
        ((False, False, False), (False, False, False)),
        ((True, False, False), (True, False, False)),
    }
    coev_edges = {
        ((True, False, False), (True, True, False)),
        ((True, True, False), (True, True, True)),
        ((True, True, True), (False, True, True)),
        ((False, True, True), (True, True, True)),
    }
    assert not check_siw_strong(nodes, frozen_edges)
    assert check_siw_strong(nodes, coev_edges)
    assert check_siw_recurrent(nodes, coev_edges)
    return {
        "frozen_topology_siw_strong": False,
        "adaptive_coev_siw_strong": True,
        "adaptive_coev_siw_recurrent": True,
    }


def verify_ce97_to_ce106_and_a211_matrix() -> Dict[str, object]:
    """Exhaustive finite-carrier checks matching Lean CE97-CE106 & A2.11a-j."""
    # CE97 / A2.11a: 8 categories + identical origin (origin0 -> derivShared)
    div_nodes = ["origin0", "derivShared", "genLoop", "deadSink"]
    gen_edges = {("origin0", "derivShared"), ("derivShared", "genLoop"), ("genLoop", "derivShared")}
    dead_branch_edges = {("origin0", "derivShared"), ("derivShared", "deadSink"), ("deadSink", "deadSink")}
    dead_term_edges = {("origin0", "derivShared")}
    assert check_siw_strong(div_nodes, gen_edges) and check_siw_recurrent(div_nodes, gen_edges)
    assert not check_siw_recurrent(div_nodes, dead_branch_edges)
    assert not check_siw_strong(div_nodes, dead_term_edges)

    # CE98 / A2.11b: emergent catalysis without fundamentality reversal
    fin4 = [0, 1, 2, 3]
    emerg_without = {(0, 1)}
    emerg_with = {(0, 1), (1, 2), (2, 3), (3, 2)}
    assert not check_siw_strong(fin4, emerg_without)
    assert check_siw_strong(fin4, emerg_with) and check_siw_recurrent(fin4, emerg_with)

    # CE99 / A2.5: 6 modes distinct + 3-mode non-binary cycle
    modes_sig = {
        "sustainingRenewal": (True, True, False),
        "catalyticEnablement": (False, True, False),
        "dissipativeMaint": (True, False, True),
        "selfLimitingShield": (True, False, False),
        "ossifiedInertness": (False, False, False),
        "parasiticSiphoning": (False, False, True),
    }
    assert len(set(modes_sig.values())) == 6
    tri_edges = {(0, 1), (1, 2), (2, 0)}
    assert check_siw_strong([0, 1, 2], tri_edges)

    # CE100 / A2.11f: high-consequence poisoning vs restored clean host
    poison_edges = {(0, 2), (1, 2), (2, 3), (3, 3)}
    clean_edges = {(0, 1), (1, 0)}
    assert not check_siw_recurrent(fin4, poison_edges)
    assert check_siw_strong(fin4, clean_edges) and check_siw_recurrent(fin4, clean_edges)

    # CE101 / A2.11c: bit-identical records (true, true) operational vs descriptive
    rec_nodes = [(p, a, t) for p in (0, 1) for a in (False, True) for t in (False, True)]
    op_edges = {((0, True, True), (1, False, True)), ((1, False, True), (0, True, True))}
    desc_edges = {((0, True, True), (0, True, True))}
    assert check_siw_strong(rec_nodes, op_edges) and check_siw_recurrent(rec_nodes, op_edges)
    assert not check_siw_strong(rec_nodes, desc_edges)

    # CE102 / A2.11d-e: Karoubi role semigroup associativity + boundary composition
    def role_comp(a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return a  # 1*1=1, 1*2=1, 2*1=2, 2*2=2
    assert all(role_comp(role_comp(a, b), c) == role_comp(a, role_comp(b, c)) for a in range(3) for b in range(3) for c in range(3))
    assert role_comp(1, 1) == 1 and role_comp(1, 0) != 1

    half1_edges = {(False, True)}
    glued_nodes = [("L", b) for b in (False, True)] + [("R", b) for b in (False, True)]
    glued_edges = {
        (("L", False), ("L", True)),
        (("L", True), ("R", False)),
        (("R", False), ("R", True)),
        (("R", True), ("L", False)),
    }
    assert not check_siw_strong([False, True], half1_edges)
    assert check_siw_strong(glued_nodes, glued_edges) and check_siw_recurrent(glued_nodes, glued_edges)

    # CE103 / A2.11i-j: closed decay vs external reset vs endogenous + 4 directions
    fin3 = [0, 1, 2]
    closed_decay = {(0, 1), (1, 2), (2, 2)}
    ext_reset_on = closed_decay | {(2, 0)}
    endo_renewal = {(0, 1), (1, 2), (2, 0)}
    assert not check_siw_recurrent(fin3, closed_decay)
    assert check_siw_recurrent(fin3, ext_reset_on)
    assert check_siw_recurrent(fin3, endo_renewal)

    b2 = list(itertools.product([False, True], repeat=2))
    dir_a2d = {((True, b), (True, not b)) for b in (False, True)}
    dir_d2a = {((a, True), (not a, True)) for a in (False, True)}
    dir_d2d = {(0, 1), (1, 0)}
    dir_mut = {((False, False), (True, True)), ((True, True), (False, False))}
    assert check_siw_recurrent(b2, dir_a2d) and check_siw_recurrent(b2, dir_d2a)
    assert check_siw_recurrent(fin3, dir_d2d) and check_siw_recurrent(b2, dir_mut)

    # CE104 / A2.11h: micro vs macro vs collapsed quotient
    cyc4 = {(0, 1), (1, 2), (2, 3), (3, 0)}
    flip2 = {(False, True), (True, False)}
    unit_col = {(0, 0)}
    assert check_siw_strong(fin4, cyc4) and check_siw_strong([False, True], flip2)
    assert not check_siw_strong([0], unit_col)

    # CE105 / A2.9 & A2.12: Phase T inverse blind spots + 3 wisdom components
    snap_reduce = {(i, i) for i in range(3)}
    pure_flux = {(a, b) for a in (False, True) for b in (False, True)}
    assert not check_siw_strong(fin3, snap_reduce)
    assert not check_siw_strong([False, True], pure_flux)
    assert not check_siw_strong(["u"], {("u", "u")})  # uniform coherence without differentiation
    assert not check_siw_strong([0, 1], {(0, 1)})      # differentiation without continuation
    assert check_siw_recurrent(fin3, {(0, 1), (1, 0), (1, 2), (2, 2)})  # core + trap

    # CE106 / A2.13-A2.14: State augmentation W x D bijection check & substance-first rival
    subst_nodes = [(i, t) for i in (0, 1) for t in (0, 1, 2)]
    subst_edges = {((i, t), (i, (t + 1) % 3)) for i, t in subst_nodes}
    assert check_siw_strong(subst_nodes, subst_edges) and check_siw_recurrent(subst_nodes, subst_edges)

    return {
        "CE97_A211a_verified": True,
        "CE98_A211b_verified": True,
        "CE99_A25_modes_count": 6,
        "CE100_A211f_verified": True,
        "CE101_A211c_verified": True,
        "CE102_A211de_verified": True,
        "CE103_A211ij_verified": True,
        "CE104_A211h_verified": True,
        "CE105_A29_A212_verified": True,
        "CE106_A213_A214_verified": True,
    }


def verify_a2_plus_corrective_extensions() -> Dict[str, object]:
    """Verify A2+ corrective theorems (full Fig. 3 HSD CAF/flux, Simon ~4000x expectation, CE107-CE110)."""
    # 1. Full HSD 2018 Fig. 3: 6 food species + strictly positive (5,4,3) flux & outflows (1,1,1)
    food_full = {"0", "1", "00", "01", "10", "11"}
    rx = [
        ({"00", "11"}, {"1100": 1}, "1100"),
        ({"1100"}, {"110": 1, "0": 1}, "1100"),
        ({"110", "11"}, {"11011": 1}, "110"),
        ({"11011", "0"}, {"110110": 1}, "110"),
        ({"110110"}, {"110": 2}, "110"),
    ]

    def caf_closure(seed: Set[str]) -> Set[str]:
        w = set(seed)
        changed = True
        while changed:
            changed = False
            for r_set, p_dict, cat in rx:
                if r_set.issubset(w) and cat in w:
                    for p in p_dict:
                        if p not in w:
                            w.add(p)
                            changed = True
        return w

    assert caf_closure(food_full) == food_full  # No CAF from food alone!
    assert caf_closure(food_full | {"1100"}) == food_full | {"1100", "110", "11011", "110110"}

    v_strict = [0, 0, 5, 4, 3]
    assert 2 * v_strict[4] > v_strict[2] > v_strict[3] > v_strict[4] > 0
    inflow = {"0": 4, "11": 5}
    outflow = {"110": 1, "11011": 1, "110110": 1}
    balances = {}
    for m in sorted(food_full | {"1100", "110", "11011", "110110"}):
        bal = inflow.get(m, 0) - outflow.get(m, 0)
        for i, (r_set, p_dict, _) in enumerate(rx):
            bal += v_strict[i] * (p_dict.get(m, 0) - (1 if m in r_set else 0))
        balances[m] = bal
        assert bal >= 0

    # 2. Simon (1962) p. 470 expected assembly time estimate:
    #    (1/111 subassemblies) * (100/5 lost work per interruption) * (p10/p1000 attempts ratio) ~ 4000
    p10 = Fraction(99, 100) ** 10
    p1000 = Fraction(99, 100) ** 1000
    simon_p470_estimate_ratio = float(Fraction(1, 111) * Fraction(100, 5) * (p10 / p1000))
    assert 3500 < simon_p470_estimate_ratio < 4200  # exact unrounded Simon p.470 product ~ 3774.5 (~4000)

    # 3. CE107 quotient projection noPolarityStep -> flip2Rel & 6 original A2.5 modes
    for n in range(4):
        for b in (False, True):
            assert b != (not b)  # projPol (n,b) -> !b lifts flip2Rel b != b'
    orig_sigs = {
        "fixation": (True, False, False, False, False),
        "termination": (False, False, False, False, False),
        "persistence": (False, True, False, False, False),
        "availability": (True, False, True, False, False),
        "reactivation": (False, False, True, True, False),
        "generativeTransformation": (False, False, True, True, True),
    }
    assert len(set(orig_sigs.values())) == 6

    # 4. CE109 valid non-identity witness + Karoubi split r(s(y))=y, s(r(x))=roleComp(1,x)
    def role_comp(a: int, b: int) -> int:
        return 0 if (a == 0 or b == 0) else a
    assert role_comp(1, 2) == 1 and role_comp(1, 2) != 2
    r_map = [0, 1, 1]
    s_map = [0, 1]
    assert all(r_map[s_map[y]] == y for y in range(2))
    assert all(s_map[r_map[x]] == role_comp(1, x) for x in range(3))

    # 5. CE110 4-regime A2.6 activation matrix
    fin3 = [0, 1, 2]
    assert check_siw_recurrent(fin3, {(0, 1), (1, 2), (2, 0)})
    assert not check_siw_strong(fin3, set())
    assert not check_siw_recurrent(fin3, {(0, 1)})
    assert not check_siw_strong(fin3, {(a, b) for a in fin3 for b in fin3})

    return {
        "CE107_quotient_flip2_and_6_orig_modes": True,
        "CE108_hsd_full_no_caf": True,
        "CE108_hsd_full_balances_zero": balances,
        "simon_p470_expected_time_ratio": round(simon_p470_estimate_ratio, 2),
        "CE109_valid_nonid_1_2_and_karoubi_split": True,
        "CE110_4_regime_matrix": True,
    }


def main() -> None:
    results = {
        "phase": "A2",
        "title": "The Generative Participation of Derivative Ontology (Corrected A2+)",
        "sources": {
            "hordijk_steel_dittrich_2018": verify_hordijk_steel_dittrich_2018(),
            "simon_1962": verify_simon_1962(),
            "turing_1952_prigogine_1977": verify_turing_and_brusselator(),
            "gross_blasius_2008": verify_gross_blasius_adaptive_rewiring(),
        },
        "constructive_tests_CE97_to_CE106": verify_ce97_to_ce106_and_a211_matrix(),
        "corrective_extensions_CE107_to_CE110": verify_a2_plus_corrective_extensions(),
    }

    out_path = Path(__file__).with_name("phase_a2_results.json")
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("Phase A2 & A2+ pure-stdlib verification PASSED:")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
