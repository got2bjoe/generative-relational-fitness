"""Reproducible contextual-fraction LP calculation for isotropic CHSH boxes.

Reproduces established sheaf-theoretic contextual-fraction results for the
(2,2,2,2) scenario. No claimed new physics. Requires numpy and scipy.
"""
import itertools
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

OUT = Path(__file__).resolve().parent / "contextual_fraction_results.json"

# No-signalling isotropic CHSH box indexed by context (x, y) and outcomes (a, b) in {-1, +1}
ctx = list(itertools.product(range(2), repeat=2))
outs = list(itertools.product((-1, 1), repeat=2))
assign = list(itertools.product((-1, 1), repeat=4))  # (a0, a1, b0, b1)

A = []
for x, y in ctx:
    for a, b in outs:
        A.append([int(s[x] == a and s[2 + y] == b) for s in assign])
A = np.array(A, float)


def run(v: float) -> dict:
    p = np.array([(1 + a * b * ((-1) ** (x * y)) * v) / 4 for x, y in ctx for a, b in outs])
    sol = linprog(-np.ones(16), A_ub=A, b_ub=p, bounds=(0, None), method="highs")
    assert sol.success, sol.message
    cf = 1 + sol.fun
    cf_formula = max(0, 2 * v - 1)
    assert abs(cf - cf_formula) < 1e-9, f"LP ({cf}) != formula ({cf_formula})"
    assert p.min() >= -1e-12, f"Negative probability: {p.min()}"
    norm = float(sum(p) / 4)
    assert abs(norm - 1.0) < 1e-12, f"Normalization error: {norm}"
    S = 4 * v
    return {
        "visibility": v,
        "CHSH": S,
        "contextual_fraction_LP": round(cf, 10),
        "contextual_fraction_formula": round(cf_formula, 10),
        "prob_min": float(p.min()),
        "normalization": norm,
    }


results = [run(v) for v in [0, 0.25, 0.5, 1 / np.sqrt(2), 0.8, 1.0]]
for r in results:
    print(r)
OUT.write_text(json.dumps(results, indent=2))
