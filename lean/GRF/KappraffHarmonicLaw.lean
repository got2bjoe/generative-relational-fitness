/-
  GRF/KappraffHarmonicLaw.lean

  Phase X9 Independent Stage-1 Reconstruction (ZERO GRF Imports, ZERO `Classical.choice`):
  Jay Kappraff, "The Arithmetic of Ancient Harmonic Law" / "Ancient Harmonic Law"
  (Bridges 2006 pp. 481–490 & Bridges 2007 pp. 311–312).

  Reconstructs purely mathematical constructions from Kappraff (2006, 2007) while strictly
  separating formal integer/rational arithmetic from historical/cultural interpretations:
    1. `x9_kappraff_nicomachus_triple_mean_table` (Kappraff 2007 Table 1):
       - For EVERY `(p, q) : Nat × Nat`, cell `nicoVal p q := 2^p * 3^q` inside the infinite
         2-3 Nicomachus matrix simultaneously realizes all three classical means at `(p+2, q+1)`:
         * Geometric mean (horizontal row neighbors `(p+1, q+1)` and `(p+3, q+1)`);
         * Arithmetic mean (row above: `(p+3, q)` and `(p+4, q)`);
         * Harmonic mean (row below: `(p, q+2)` and `(p+1, q+2)`).
    2. `x9_kappraff_spiral_fifths_vs_just_numerosity_and_triads` (Kappraff 2007 Tables 1 & 2, 2006 §5):
       - Spiral-of-fifths 12-tone numerosity reaches `3^12 = 531441` (`524288 = 2^19 < 531441`,
         Pythagorean comma `531441 : 524288`);
       - Introducing prime `5` (McClain–Kappraff Table 2, `360:720` octave) encloses all 14
         Just-tuning integers `[360, 720)` strictly below `720 < 531441` and exhibits exact major
         (`4:5:6`) and minor (`10:12:15`) triadic lattice triangles.
    3. `x9_kappraff_tritone_bracket_49_50_and_pythagorean_enclosure` (Kappraff 2006 §6):
       - Proves reciprocal proportion `35 * 70 = 49 * 50 = 2450`, exact `√2` enclosure
         `49² < 2 * 35² < 50²` (`2401 < 2450 < 2500`), and proves the Pythagorean tritone
         `729 / 512 = 3^6 / 2^9` sits strictly inside `49/35 < 729/512 < 50/35`
         (`25088 < 25515 < 25600`).

  Strictly ZERO `GRF.*` imports and ZERO `Classical.choice` (`['propext']` or `[]`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.KappraffHarmonicLaw

/-! ### 1. Kappraff (2007) Table 1 — Nicomachus `2^p * 3^q` Triple-Mean Matrix -/

/-- Entry `(p, q)` of Nicomachus's `2^p * 3^q` harmonic multiplication table (`Kappraff 2007`, Table 1). -/
def nicoVal (p q : Nat) : Nat :=
  2 ^ p * 3 ^ q

/-- Helper: universal identity `2^(p+1) * 3^q = 2 * (2^p * 3^q)`. -/
private theorem nico_step_2 (p q : Nat) : nicoVal (p + 1) q = 2 * nicoVal p q := by
  unfold nicoVal
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ p) 2, Nat.mul_assoc]

/-- Helper: universal identity `2^p * 3^(q+1) = 3 * (2^p * 3^q)`. -/
private theorem nico_step_3 (p q : Nat) : nicoVal p (q + 1) = 3 * nicoVal p q := by
  unfold nicoVal
  rw [Nat.pow_succ, Nat.mul_comm (3 ^ q) 3, Nat.mul_left_comm (2 ^ p) 3 (3 ^ q)]

private theorem geom_mul_id (x : Nat) : x * (2 * (2 * x)) = (2 * x) * (2 * x) := by
  rw [← Nat.mul_assoc x 2 (2 * x), Nat.mul_comm x 2]

private theorem harm_mul_id (y : Nat) :
    (4 * y) * (3 * y + 2 * (3 * y)) = 2 * (3 * y) * (2 * (3 * y)) := by
  have hSum : 3 * y + 2 * (3 * y) = 9 * y := by omega
  have hL : (4 * y) * (9 * y) = (4 * 9) * (y * y) := by ac_rfl
  have hR : 2 * (3 * y) * (2 * (3 * y)) = (2 * 3 * (2 * 3)) * (y * y) := by ac_rfl
  rw [hSum, hL, hR]

/-- Kappraff (2007, Table 1) Universal Triple-Mean Theorem (`0` `Classical.choice`):
    For EVERY `p q : Nat`, entry `C = nicoVal (p + 2) (q + 1)` simultaneously realizes:
    1. Geometric mean of horizontal neighbors `L = nicoVal (p+1) (q+1)` and `R = nicoVal (p+3) (q+1)`:
       `L * R = C * C`;
    2. Arithmetic mean of upper-row entries `A1 = nicoVal (p+3) q` and `A2 = nicoVal (p+4) q`:
       `2 * C = A1 + A2`;
    3. Harmonic mean of lower-row entries `H1 = nicoVal p (q+2)` and `H2 = nicoVal (p+1) (q+2)`:
       `C * (H1 + H2) = 2 * H1 * H2`. -/
theorem x9_kappraff_nicomachus_triple_mean_table (p q : Nat) :
    (nicoVal (p + 1) (q + 1) * nicoVal (p + 3) (q + 1) =
      nicoVal (p + 2) (q + 1) * nicoVal (p + 2) (q + 1)) ∧
    (2 * nicoVal (p + 2) (q + 1) = nicoVal (p + 3) q + nicoVal (p + 4) q) ∧
    (nicoVal (p + 2) (q + 1) * (nicoVal p (q + 2) + nicoVal (p + 1) (q + 2)) =
      2 * nicoVal p (q + 2) * nicoVal (p + 1) (q + 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hC : nicoVal (p + 2) (q + 1) = 2 * nicoVal (p + 1) (q + 1) := nico_step_2 (p + 1) (q + 1)
    have hR : nicoVal (p + 3) (q + 1) = 2 * (2 * nicoVal (p + 1) (q + 1)) := by
      rw [nico_step_2 (p + 2) (q + 1), hC]
    rw [hC, hR]
    exact geom_mul_id (nicoVal (p + 1) (q + 1))
  · have h1 : nicoVal (p + 3) q = 2 * nicoVal (p + 2) q := nico_step_2 (p + 2) q
    have h2 : nicoVal (p + 4) q = 4 * nicoVal (p + 2) q := by
      rw [nico_step_2 (p + 3) q, h1]; omega
    have hC : nicoVal (p + 2) (q + 1) = 3 * nicoVal (p + 2) q := nico_step_3 (p + 2) q
    rw [h1, h2, hC]
    omega
  · have hH2 : nicoVal (p + 1) (q + 2) = 2 * nicoVal p (q + 2) := nico_step_2 p (q + 2)
    have hPq1 : nicoVal p (q + 2) = 3 * nicoVal p (q + 1) := nico_step_3 p (q + 1)
    have hC1 : nicoVal (p + 1) (q + 1) = 2 * nicoVal p (q + 1) := nico_step_2 p (q + 1)
    have hC2 : nicoVal (p + 2) (q + 1) = 4 * nicoVal p (q + 1) := by
      rw [nico_step_2 (p + 1) (q + 1), hC1]; omega
    rw [hH2, hPq1, hC2]
    exact harm_mul_id (nicoVal p (q + 1))

/-! ### 2. Kappraff (2007) Table 2 — Spiral Fifths (`531,441`) vs `360:720` Just Lattice & Triads -/

/-- The 14 Just-scale integer string-length values from Kappraff (2007) Table 2 inside `[360, 720)`. -/
def kappraffTable2Entries : List Nat :=
  [360, 384, 400, 405, 432, 450, 480, 512, 540, 576, 600, 640, 648, 675]

/-- Kappraff (2007 Tables 1 & 2, 2006 §5) Spiral-Fifth Numerosity vs Just-Tuning Self-Limitation (`0` axioms):
    1. 12th Pythagorean fifth yields `3^12 = 531441` exceeding `2^19 = 524288` (`8^3 = 512`, `3^6 = 729`);
    2. Introducing factor `5` encloses all 14 chromatic degrees in `360 ≤ v < 720 < 531441`;
    3. Exact Just major triad `4:5:6` (`360:450:540` and `480:600:720`) and minor triad `10:12:15`
       (`400:480:600` and `450:540:675`) ratios appear cleanly in Table 2. -/
theorem x9_kappraff_spiral_fifths_vs_just_numerosity_and_triads :
    (3 ^ 12 = 531441 ∧ 2 ^ 19 = 524288 ∧ 2 ^ 19 < 3 ^ 12 ∧ 8 ^ 3 = 512 ∧ 3 ^ 6 = 729) ∧
    (kappraffTable2Entries.length = 14 ∧
      kappraffTable2Entries.all (fun v => decide (360 ≤ v ∧ v < 720)) = true ∧
      720 < 3 ^ 12) ∧
    ((360 * 5 = 450 * 4 ∧ 450 * 6 = 540 * 5) ∧
      (480 * 5 = 600 * 4 ∧ 600 * 6 = 720 * 5) ∧
      (400 * 12 = 480 * 10 ∧ 480 * 15 = 600 * 12) ∧
      (450 * 12 = 540 * 10 ∧ 540 * 15 = 675 * 12)) := by
  refine ⟨⟨rfl, rfl, by decide, rfl, rfl⟩, ⟨rfl, rfl, by decide⟩,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

/-! ### 3. Kappraff (2006 §6) `35:49::50:70` Tritone Bracket & `729/512` Enclosure -/

/-- Kappraff (2006, §6) Exact Tritone Bracket Theorem (`0` axioms `[]`):
    1. Reciprocal proportion `35 * 70 = 49 * 50 = 2450`;
    2. `(49/35)² < 2 < (50/35)²` (`2401 < 2450 < 2500`), bracketing `√2` strictly between `49/35` and `50/35`;
    3. Pythagorean tritone `729/512 = 3^6 / 2^9` satisfies strict inequality `49/35 < 729/512 < 50/35`
       cleared constructively as `25088 < 25515 < 25600`. -/
theorem x9_kappraff_tritone_bracket_49_50_and_pythagorean_enclosure :
    (35 * 70 = 49 * 50 ∧ 35 * 70 = 2450) ∧
    (49 * 49 < 2 * 35 * 35 ∧ 2 * 35 * 35 < 50 * 50) ∧
    (49 * 512 = 25088 ∧ 729 * 35 = 25515 ∧ 50 * 512 = 25600 ∧
      49 * 512 < 729 * 35 ∧ 729 * 35 < 50 * 512) := by
  refine ⟨⟨rfl, rfl⟩, ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl, by decide, by decide⟩⟩

end GRF.KappraffHarmonicLaw
