"""Finite verification of the quantum-middle diagnostic examples.

Reproduces normalization, nonsignalling, independent-extension, and boundary
Gram checks for the isotropic PR-box family. Requires numpy.
"""
import itertools
import json
from pathlib import Path

import numpy as np

OUT = Path(__file__).resolve().parent / "quantum_middle_results.json"


def box(t: float, a: int, b: int, x: int, y: int) -> float:
    parity = x * y
    return (1 - t) / 4 + (t / 2 if (a ^ b) == parity else 0)


def check(t: float) -> dict:
    max_ns = 0.0
    max_norm = 0.0
    for x, y in itertools.product(range(2), repeat=2):
        max_norm = max(
            max_norm,
            abs(sum(box(t, a, b, x, y) for a, b in itertools.product(range(2), repeat=2)) - 1),
        )
    for x, a in itertools.product(range(2), repeat=2):
        max_ns = max(
            max_ns,
            abs(sum(box(t, a, b, x, 0) for b in range(2)) - sum(box(t, a, b, x, 1) for b in range(2))),
        )
    for y, b in itertools.product(range(2), repeat=2):
        max_ns = max(
            max_ns,
            abs(sum(box(t, a, b, 0, y) for a in range(2)) - sum(box(t, a, b, 1, y) for a in range(2))),
        )
    E = {
        (x, y): sum(((-1) ** (a + b)) * box(t, a, b, x, y) for a, b in itertools.product(range(2), repeat=2))
        for x, y in itertools.product(range(2), repeat=2)
    }
    chsh = E[0, 0] + E[0, 1] + E[1, 0] - E[1, 1]
    extmax = 0.0
    for x, y, z, a, b, c in itertools.product(range(2), repeat=6):
        extmax = max(extmax, abs(sum(box(t, a, b, x, y) * 0.5 for c in range(2)) - box(t, a, b, x, y)))

    assert max_norm < 1e-12, f"Normalization error {max_norm} at t={t}"
    assert max_ns < 1e-12, f"Nonsignalling error {max_ns} at t={t}"
    assert extmax < 1e-12, f"Independent extension error {extmax} at t={t}"

    return {
        "visibility": t,
        "normalization_error": max_norm,
        "nonsignalling_error": max_ns,
        "independent_extension_error": extmax,
        "CHSH": chsh,
        "exceeds_quantum_bound": bool(chsh > 2 * np.sqrt(2) + 1e-9),
    }


result = [check(t) for t in (0.0, 0.5, 1 / np.sqrt(2), 0.8, 1.0)]

# Geometric candidate when t = 1 / sqrt(2)
u0 = np.array([1.0, 0.0])
u1 = np.array([0.0, 1.0])
v0 = np.array([1.0, 1.0]) / np.sqrt(2)
v1 = np.array([1.0, -1.0]) / np.sqrt(2)
M = np.stack([u0, u1, v0, v1])
gram = M @ M.T
eigvals = np.linalg.eigvalsh(gram)
assert eigvals.min() > -1e-10, f"Gram matrix not PSD: min eig = {eigvals.min()}"

result2 = {
    "Gram_eigenvalues": [0.0 if abs(float(x)) < 1e-12 else float(x) for x in eigvals.round(10)],
    "cross_correlations": (M[:2] @ M[2:].T).round(10).tolist(),
}

payload = {"boxes": result, "boundary_Gram": result2}
OUT.write_text(json.dumps(payload, indent=2))
print(json.dumps(payload, indent=2))
