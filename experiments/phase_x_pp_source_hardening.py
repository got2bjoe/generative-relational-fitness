#!/usr/bin/env python3
"""Pure-stdlib verification suite for Phase X++ (Source-Grounded Hardening).

Reconstructs and verifies numerical certificates from the live Phase X primary PDFs
on DGX Spark (/home/got2bjoe/research-sources/xyz/X/):
  1. Thomas Noll (2005), "The Topos of Triads" (`X-F9` pp. 2, 4):
     - Exhaustive 144-element affine scan on Z_12 extracting the 8-element stabilizer
       A({0, 1, 4}) = {(0,0),(0,1),(0,4),(1,0),(1,3),(4,0),(4,8),(4,9)}, its full 8x8
       closure table, non-commutativity, single invertible element (0,1), and unique
       fifth-pair violator (1, 11) mapping E=4 -> 9=Eb.
  2. William A. Sethares (2004), "Tuning, Timbre, Spectrum, Scale" (`X-F4` §6.3, Eq. 6.1):
     - Plomp-Levelt-Sethares sensory dissonance curves for harmonic vs tritonic timbres,
       demonstrating exact fifth vs tritone stability role reversal.
  3. Ernest G. McClain (1978), "The Pythagorean Plato" (`X-F2` pp. 59-62, 85-86):
     - Exact rational Timaeus World-Soul leimma (256/243) and Critias Atlantis
       harbor channel diaschisma (2048/2025).
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple


def aff_apply(t: int, s: int, z: int) -> int:
    return (s * z + t) % 12


def aff_comp(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    t1, s1 = a
    t2, s2 = b
    return ((t1 + s1 * t2) % 12, (s1 * s2) % 12)


def check_noll_topos_monoid() -> Dict[str, object]:
    """Verify Noll (2005) 8-element affine stabilizer A({0, 1, 4}) across all 144 affine maps."""
    triad = {0, 1, 4}
    all_maps = [(t, s) for t in range(12) for s in range(12)]
    stabilizers = [m for m in all_maps if all(aff_apply(m[0], m[1], z) in triad for z in triad)]
    expected = [(0, 0), (0, 1), (0, 4), (1, 0), (1, 3), (4, 0), (4, 8), (4, 9)]
    assert stabilizers == expected
    assert len(stabilizers) == 8

    # Check 8x8 closure & count invertible elements inside Aff12
    stab_set = set(stabilizers)
    for a in stabilizers:
        for b in stabilizers:
            assert aff_comp(a, b) in stab_set
    invertibles = [a for a in stabilizers if any(aff_comp(a, b) == (0, 1) for b in all_maps)]
    assert invertibles == [(0, 1)]

    # Check non-commutativity (1,3) o (4,8) != (4,8) o (1,3)
    c1 = aff_comp((1, 3), (4, 8))
    c2 = aff_comp((4, 8), (1, 3))
    assert c1 != c2

    # Check overtone orbit under (1, 3): 0 -> 1 -> 4 -> 1
    assert aff_apply(1, 3, 0) == 1
    assert aff_apply(1, 3, 1) == 4
    assert aff_apply(1, 3, 4) == 1

    # Check fifth-pair maps {0,1} -> {0,1,4}: 9 total, 8 stabilize triad, ONLY (1,11) violates
    fifth_pair = [
        m for m in all_maps if aff_apply(m[0], m[1], 0) in triad and aff_apply(m[0], m[1], 1) in triad
    ]
    assert len(fifth_pair) == 9
    violators = [m for m in fifth_pair if m not in stab_set]
    assert violators == [(1, 11)]
    assert aff_apply(1, 11, 4) == 9

    return {
        "total_affine_maps": len(all_maps),
        "stabilizer_count": len(stabilizers),
        "stabilizers": [list(m) for m in stabilizers],
        "invertible_elements_in_stabilizer": [list(m) for m in invertibles],
        "non_commuting_pair_images": {"(1,3)o(4,8)": list(c1), "(4,8)o(1,3)": list(c2)},
        "fifth_pair_total": len(fifth_pair),
        "fifth_pair_violators": [list(m) for m in violators],
        "violator_1_11_image_of_4": aff_apply(1, 11, 4),
    }


def _plomp_levelt_pair(f1: float, f2: float, v1: float, v2: float) -> float:
    fmin = min(f1, f2)
    df = abs(f2 - f1)
    if df < 1e-12:
        return 0.0
    s = 0.24 / (0.0207 * fmin + 18.96)
    return min(v1, v2) * 5.0 * (math.exp(-3.5 * s * df) - math.exp(-5.75 * s * df))


def _dyad_dissonance(partials: List[Tuple[float, float]], alpha: float, f0: float = 261.63) -> float:
    freqs1 = [(r * f0, a) for r, a in partials]
    freqs2 = [(alpha * r * f0, a) for r, a in partials]
    combined = freqs1 + freqs2
    total = 0.0
    for i in range(len(combined)):
        for j in range(i + 1, len(combined)):
            total += _plomp_levelt_pair(combined[i][0], combined[j][0], combined[i][1], combined[j][1])
    return total


def check_sethares_dissonance_reversal() -> Dict[str, object]:
    """Verify Sethares (X-F4 §6.3) fifth vs tritone sensory dissonance reversal across timbres."""
    harm_partials = [(float(k), 0.88 ** (k - 1)) for k in range(1, 7)]
    trit_partials = [(1.0, 1.0), (math.sqrt(2.0), 0.9), (2.0, 0.8), (2.0 * math.sqrt(2.0), 0.7)]

    r_fifth = 1.5
    r_tritone = math.sqrt(2.0)

    d_harm_fifth = _dyad_dissonance(harm_partials, r_fifth)
    d_harm_tritone = _dyad_dissonance(harm_partials, r_tritone)

    d_trit_fifth = _dyad_dissonance(trit_partials, r_fifth)
    d_trit_tritone = _dyad_dissonance(trit_partials, r_tritone)

    assert d_harm_fifth < d_harm_tritone
    assert d_trit_tritone < d_trit_fifth

    return {
        "harmonic_6partial_fifth": round(d_harm_fifth, 6),
        "harmonic_6partial_tritone": round(d_harm_tritone, 6),
        "tritonic_4partial_fifth": round(d_trit_fifth, 6),
        "tritonic_4partial_tritone": round(d_trit_tritone, 6),
        "role_reversal_verified": True,
    }


def check_plato_leimma_and_atlantis_diaschisma() -> Dict[str, object]:
    """Verify exact rational Timaeus 256:243 leimma & Atlantis 2048:2025 diaschisma (X-F2)."""
    leimma = Fraction(4, 3) / (Fraction(9, 8) ** 2)
    assert leimma == Fraction(256, 243)
    assert 3 ** 5 == 243 and 2 ** 8 == 256
    leimma_cents = 1200.0 * math.log2(float(leimma))

    diaschisma = Fraction(2 ** 11, 45 ** 2)
    assert diaschisma == Fraction(2048, 2025)
    assert 2 * (32 ** 2) == 2048 and 45 ** 2 == 2025
    diaschisma_cents = 1200.0 * math.log2(float(diaschisma))

    return {
        "timaeus_leimma_fraction": str(leimma),
        "timaeus_leimma_cents": round(leimma_cents, 6),
        "atlantis_diaschisma_fraction": str(diaschisma),
        "atlantis_diaschisma_cents": round(diaschisma_cents, 6),
    }


def main() -> None:
    payload = {
        "phase": "X++",
        "noll_topos_monoid": check_noll_topos_monoid(),
        "sethares_role_reversal": check_sethares_dissonance_reversal(),
        "plato_intervals": check_plato_leimma_and_atlantis_diaschisma(),
        "all_checks_passed": True,
    }
    out_path = Path(__file__).with_name("phase_x_pp_results.json")
    out_path.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Phase X++ verification suite PASSED -> {out_path.name}")
    print(f"  Noll A({{0,1,4}}) count = {payload['noll_topos_monoid']['stabilizer_count']}/144")
    print(
        f"  Sethares: harm(5th={payload['sethares_role_reversal']['harmonic_6partial_fifth']}) < "
        f"harm(trit={payload['sethares_role_reversal']['harmonic_6partial_tritone']}), "
        f"tritonic reverses!"
    )
    print(
        f"  Plato leimma = {payload['plato_intervals']['timaeus_leimma_fraction']} "
        f"({payload['plato_intervals']['timaeus_leimma_cents']} cents); "
        f"diaschisma = {payload['plato_intervals']['atlantis_diaschisma_fraction']} "
        f"({payload['plato_intervals']['atlantis_diaschisma_cents']} cents)"
    )


if __name__ == "__main__":
    main()
