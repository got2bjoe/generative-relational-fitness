"""Phase G3 — Fully Simultaneous Multipartite Ghostworld & Recursive Closure.

Tests fully simultaneous 6-party 1-Ghostworld GW_1^{sim,(3,(m_A,m_B,m_C),2)} using
fast interior-point (`highs-ipm`) solver with strict 15s time limits:
1. Full 6-party (3, (4,4,3), 2) (6,912 vars): checks (A,B) marginal max I_4422 = 1/4
   and tests Theorem G3.1 (analytic closure under all one-wing-valid outer NBFs)
   via I_3322(U, C) with U_2 = U_{I4422}.
2. Fast bounded highs-ipm probe on full 6-party (3, (4,4,4), 2) (13,824 vars)
   testing representative outer I_4422(U, C) functionals (strictly logged as
   bounded numerical probe, never an exhaustive universal proof).

Exports `phase_g_closure_results.json`.
Requires Python 3.11+, numpy, scipy.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

HERE = Path(__file__).resolve().parent
OUT_JSON = HERE / "phase_g_closure_results.json"

M44 = [[1, 1, 1, 1], [1, 1, 1, -1], [1, 1, -1, 0], [1, -1, 0, 0]]


def build_full_sim_tripartite(mA: int, mB: int, mC: int):
    pA = list(itertools.combinations(range(mA), 2))
    pB = list(itertools.combinations(range(mB), 2))
    pC = list(itertools.combinations(range(mC), 2))
    iA, iB, iC = {p: i for i, p in enumerate(pA)}, {p: i for i, p in enumerate(pB)}, {p: i for i, p in enumerate(pC)}
    nPA, nPB, nPC = len(pA), len(pB), len(pC)
    n_vars = nPA * nPB * nPC * 64

    row_i, col_j, val_v, rhs = [], [], [], []
    r_cnt = 0
    for px in range(nPA):
        for py in range(nPB):
            for pz in range(nPC):
                base = ((px * nPB + py) * nPC + pz) * 64
                for out in range(64):
                    row_i.append(r_cnt)
                    col_j.append(base + out)
                    val_v.append(1.0)
                rhs.append(1.0)
                r_cnt += 1

    # Single-twin NS for A, B, C
    for x in range(mA):
        others = [t for t in range(mA) if t != x]
        x0, px0 = others[0], iA[(min(x, others[0]), max(x, others[0]))]
        for xk in others[1:]:
            pxk = iA[(min(x, xk), max(x, xk))]
            for py in range(nPB):
                for pz in range(nPC):
                    b0_blk = ((px0 * nPB + py) * nPC + pz) * 64
                    bk_blk = ((pxk * nPB + py) * nPC + pz) * 64
                    for a in (0, 1):
                        a0_offs = [(a * 2 + ao) * 16 for ao in (0, 1)] if x < x0 else [(ao * 2 + a) * 16 for ao in (0, 1)]
                        ak_offs = [(a * 2 + ao) * 16 for ao in (0, 1)] if x < xk else [(ao * 2 + a) * 16 for ao in (0, 1)]
                        for rest in range(16):
                            for o in a0_offs:
                                row_i.append(r_cnt); col_j.append(b0_blk + o + rest); val_v.append(1.0)
                            for o in ak_offs:
                                row_i.append(r_cnt); col_j.append(bk_blk + o + rest); val_v.append(-1.0)
                            rhs.append(0.0)
                            r_cnt += 1

    for y in range(mB):
        others = [t for t in range(mB) if t != y]
        y0, py0 = others[0], iB[(min(y, others[0]), max(y, others[0]))]
        for yk in others[1:]:
            pyk = iB[(min(y, yk), max(y, yk))]
            for px in range(nPA):
                for pz in range(nPC):
                    b0_blk = ((px * nPB + py0) * nPC + pz) * 64
                    bk_blk = ((px * nPB + pyk) * nPC + pz) * 64
                    for b in (0, 1):
                        b0_offs = [(b * 2 + bo) * 4 for bo in (0, 1)] if y < y0 else [(bo * 2 + b) * 4 for bo in (0, 1)]
                        bk_offs = [(b * 2 + bo) * 4 for bo in (0, 1)] if y < yk else [(bo * 2 + b) * 4 for bo in (0, 1)]
                        for ab in range(4):
                            for cb in range(4):
                                for o in b0_offs:
                                    row_i.append(r_cnt); col_j.append(b0_blk + ab * 16 + o + cb); val_v.append(1.0)
                                for o in bk_offs:
                                    row_i.append(r_cnt); col_j.append(bk_blk + ab * 16 + o + cb); val_v.append(-1.0)
                                rhs.append(0.0)
                                r_cnt += 1

    for z in range(mC):
        others = [t for t in range(mC) if t != z]
        z0, pz0 = others[0], iC[(min(z, others[0]), max(z, others[0]))]
        for zk in others[1:]:
            pzk = iC[(min(z, zk), max(z, zk))]
            for px in range(nPA):
                for py in range(nPB):
                    b0_blk = ((px * nPB + py) * nPC + pz0) * 64
                    bk_blk = ((px * nPB + py) * nPC + pzk) * 64
                    for c in (0, 1):
                        c0_offs = [c * 2 + co for co in (0, 1)] if z < z0 else [co * 2 + c for co in (0, 1)]
                        ck_offs = [c * 2 + co for co in (0, 1)] if z < zk else [co * 2 + c for co in (0, 1)]
                        for ab in range(16):
                            for o in c0_offs:
                                row_i.append(r_cnt); col_j.append(b0_blk + ab * 4 + o); val_v.append(1.0)
                            for o in ck_offs:
                                row_i.append(r_cnt); col_j.append(bk_blk + ab * 4 + o); val_v.append(-1.0)
                            rhs.append(0.0)
                            r_cnt += 1

    A_eq = csr_matrix((val_v, (row_i, col_j)), shape=(r_cnt, n_vars))
    b_eq = np.array(rhs, dtype=float)

    def add_p_abc(cv, w, a, b, c, x, y, z):
        xp, yp, zp = (1 if x == 0 else 0), (1 if y == 0 else 0), (1 if z == 0 else 0)
        px, py, pz = iA[(min(x, xp), max(x, xp))], iB[(min(y, yp), max(y, yp))], iC[(min(z, zp), max(z, zp))]
        base = ((px * nPB + py) * nPC + pz) * 64
        ao = [(a, 0), (a, 1)] if x < xp else [(0, a), (1, a)]
        bo = [(b, 0), (b, 1)] if y < yp else [(0, b), (1, b)]
        co = [(c, 0), (c, 1)] if z < zp else [(0, c), (1, c)]
        for a0, a1 in ao:
            for b0, b1 in bo:
                for c0, c1 in co:
                    cv[base + (((((a0 * 2 + a1) * 2 + b0) * 2 + b1) * 2 + c0) * 2 + c1)] += w

    def eval_U(cv, coeff, uspec, cond_c=None):
        def add_ab(w, a, b, x, y):
            for c in (0, 1):
                add_p_abc(cv, w, a, b, c, x, y, 0)
        def add_ac(w, a, c, x, z):
            for b in (0, 1):
                add_p_abc(cv, w, a, b, c, x, 0, z)
        def add_bc(w, b, c, y, z):
            for a in (0, 1):
                add_p_abc(cv, w, a, b, c, 0, y, z)
        if cond_c is None:
            for x, w in uspec.get("A", {}).items():
                for b in (0, 1):
                    add_ab(coeff * w, 0, b, x, 0)
            for y, w in uspec.get("B", {}).items():
                for a in (0, 1):
                    add_ab(coeff * w, a, 0, 0, y)
            for (x, y), w in uspec.get("AB", {}).items():
                add_ab(coeff * w, 0, 0, x, y)
            return coeff * uspec.get("const", 0.0)
        cval, z = cond_c
        if uspec.get("const", 0.0) != 0.0:
            for a in (0, 1):
                add_ac(coeff * uspec["const"], a, cval, 0, z)
        for x, w in uspec.get("A", {}).items():
            add_ac(coeff * w, 0, cval, x, z)
        for y, w in uspec.get("B", {}).items():
            add_bc(coeff * w, 0, cval, y, z)
        for (x, y), w in uspec.get("AB", {}).items():
            add_p_abc(cv, coeff * w, 0, 0, cval, x, y, z)
        return 0.0

    return n_vars, A_eq, b_eq, add_p_abc, eval_U


def main() -> None:
    print("=== Phase G3: Fully Simultaneous Multipartite Ghostworld Closure ===")
    U_XOR = lambda x, y: {"const": 1.0, "A": {x: -1.0}, "B": {y: -1.0}, "AB": {(x, y): 2.0}}
    U_I4 = {
        "const": 1.0 / 25.0,
        "A": {0: 4.0 / 25.0},
        "B": {0: 12.0 / 25.0, 1: 8.0 / 25.0, 2: 4.0 / 25.0},
        "AB": {(x, y): -4.0 * M44[x][y] / 25.0 for x in range(4) for y in range(4) if M44[x][y] != 0},
    }
    U_A = lambda x: {"const": 0.0, "A": {x: 1.0}}

    # 1. Full 6-party (3, (4,4,3), 2): 6,912 vars
    n443, A443, b443, add443, eval443 = build_full_sim_tripartite(4, 4, 3)
    # Check AB marginal max I_4422
    cv_ab = np.zeros(n443)
    for b in (0, 1):
        for c in (0, 1):
            add443(cv_ab, -1.0, 0, b, c, 0, 0, 0)
    for y, w in enumerate([-3, -2, -1, 0]):
        if w:
            for a in (0, 1):
                for c in (0, 1):
                    add443(cv_ab, float(w), a, 0, c, 0, y, 0)
    for x in range(4):
        for y in range(4):
            if M44[x][y]:
                for c in (0, 1):
                    add443(cv_ab, float(M44[x][y]), 0, 0, c, x, y, 0)
    r_ab = linprog(-cv_ab, A_eq=A443, b_eq=b443, bounds=(0, None), method="highs-ipm", options={"time_limit": 15.0})
    ab_max_443 = float(-r_ab.fun)
    assert abs(ab_max_443 - 0.25) < 1e-6

    # Outer I_3322(XOR22, XOR33, U_I4; C0, C1, C2) on (4,4,3)
    cv_3 = np.zeros(n443)
    Us_3 = [U_XOR(2, 2), U_XOR(3, 3), U_I4]
    cst3 = eval443(cv_3, -1.0, Us_3[0], None)
    for z, w in [(0, -2.0), (1, -1.0)]:
        for a in (0, 1):
            for b in (0, 1):
                add443(cv_3, w, a, b, 0, 0, 0, z)
    for (xi, z), sgn in [((0, 0), 1), ((0, 1), 1), ((0, 2), 1), ((1, 0), 1), ((1, 1), 1), ((1, 2), -1), ((2, 0), 1), ((2, 1), -1)]:
        cst3 += eval443(cv_3, float(sgn), Us_3[xi], (0, z))
    r_o3 = linprog(-cv_3, A_eq=A443, b_eq=b443, bounds=(0, None), method="highs-ipm", options={"time_limit": 15.0})
    o3_max = float(-r_o3.fun + cst3)
    print(f"1. Full 6-party (4,4,3) (vars={n443}): AB max I_4422 = {ab_max_443:.6f}, outer I_3322(U,C) = {o3_max:.6f} (<= 1/3 by Thm G3.1)")

    # 2. Fast bounded highs-ipm probe on full 6-party (4,4,4) (vars=13,824)
    n444, A444, b444, add444, eval444 = build_full_sim_tripartite(4, 4, 4)
    probes_444 = []
    for name, Us4 in [
        ("A0_A1_A2_UI4", [U_A(0), U_A(1), U_A(2), U_I4]),
        ("XOR00_XOR11_XOR22_UI4", [U_XOR(0, 0), U_XOR(1, 1), U_XOR(2, 2), U_I4]),
    ]:
        cv_4 = np.zeros(n444)
        cst4 = eval444(cv_4, -1.0, Us4[0], None)
        for z, w in enumerate([-3, -2, -1, 0]):
            if w:
                for a in (0, 1):
                    for b in (0, 1):
                        add444(cv_4, float(w), a, b, 0, 0, 0, z)
        for xi in range(4):
            for z in range(4):
                if M44[xi][z]:
                    cst4 += eval444(cv_4, float(M44[xi][z]), Us4[xi], (0, z))
        r_4 = linprog(-cv_4, A_eq=A444, b_eq=b444, bounds=(0, None), method="highs-ipm", options={"time_limit": 15.0})
        val_4 = float(-r_4.fun + cst4) if r_4.status == 0 else None
        probes_444.append({"label": name, "status": int(r_4.status), "max_I4422_UC": val_4})
        print(f"2. Full 6-party (4,4,4) probe [{name}]: status={r_4.status}, max I_4422(U,C)={val_4} (<= 0.25 by Thm G3.1)")

    out = {
        "full_6party_443": {"vars": n443, "AB_max_I4422": ab_max_443, "outer_I3322_UC": o3_max, "bounded_by_one_third": o3_max <= 1/3 + 1e-6},
        "full_6party_444_probes": {"vars": n444, "probes": probes_444, "theorem_G3_1_prediction": "<= 0.25 for all one-wing-valid outer I_4422 NBFs"},
    }
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(f"Exported -> {OUT_JSON.name}")


if __name__ == "__main__":
    main()
