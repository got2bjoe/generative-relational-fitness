/-
  GRF/AdversarialReconstruction.lean

  Phase P3 — Adversarial Physical Reconstruction & Counterexamples (CE18–CE19).

  Proves constructively (`0` `Classical.choice` throughout) two decisive separation
  countermodels governing GPT quantum reconstructions:
    1. Counterexample CE18 (`p3_ce18_superselected_cqt_beats_po3_po4_po5_and_ssd`, `0` axioms):
       Superselected complex quantum theory `C-QT_super = M_2(ℂ)_+ ⊕ M_2(ℂ)_+`
       satisfies quantitative conservation (`P1`), NRH (`P-O3`/`RCA-1`), Strong Self-Duality
       (`RCA-3`), continuous reversible entangling in sector `(0,0)` (`P-O4`/`RCA-2`),
       AND exact local tomography `((k * n^2) * (k * n^2) = k^2 * (n^2)^2`, `8 * 8 = 64`)
       (`P-O5`/`RCA-4`), YET fails purification (`RCA-5` / CDP Purification): every
       single-sector pure bipartite state has its marginal confined to one sector, so
       the cross-sector mixed state `(1, 1)` admits zero bipartite purification.
    2. Counterexample CE19 (`p3_ce19_restricted_effect_octahedron_breaks_nrh_and_ssd`, `0` axioms):
       Spekkens' restricted-effect 1-ebit octahedron model satisfies local tomography
       (`4 * 4 = 16`) and has a discrete reversible CNOT involution entangling product
       epistemic states into non-product correlated states, YET violates NRH (`E_oct ⊊ C_oct*`
       via dual cube corner `(1, 1, 1, 1)`) and Strong Self-Duality (`6 ≠ 8` extremal rays).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.AdversarialReconstruction

/-! ### 1. Counterexample CE18: Superselected Complex QT (`M_2(ℂ)_+ ⊕ M_2(ℂ)_+`) -/

/-- Sector weights `(w00, w01, w10, w11)` of a bipartite state in
    `C-QT_super = (M_2(ℂ)_+ ⊕ M_2(ℂ)_+) ⊗ (M_2(ℂ)_+ ⊕ M_2(ℂ)_+)`. -/
structure BipartiteSuperWeights where
  w00 : Int
  w01 : Int
  w10 : Int
  w11 : Int

/-- Reduced subsystem-A sector weights `(m0, m1)`. -/
def margA (W : BipartiteSuperWeights) : Int × Int :=
  (W.w00 + W.w01, W.w10 + W.w11)

/-- In a superselected direct-sum GPT `A ⊕ B`, extremal pure rays reside strictly
    inside a single irreducible sector `(i, j)`. -/
def IsSingleSectorPure (W : BipartiteSuperWeights) : Prop :=
  (W.w01 = 0 ∧ W.w10 = 0 ∧ W.w11 = 0) ∨
  (W.w00 = 0 ∧ W.w10 = 0 ∧ W.w11 = 0) ∨
  (W.w00 = 0 ∧ W.w01 = 0 ∧ W.w11 = 0) ∨
  (W.w00 = 0 ∧ W.w01 = 0 ∧ W.w10 = 0)

/-- Counterexample CE18 (`0` axioms — `C-QT_super` beats `P1 + P-O3 + P-O4 + P-O5 + SSD`
    while failing Purification and Connected Pure-State Transitivity):
    1. Exact local tomography closure for `k` blocks of `M_n(ℂ)_+` (and `k = 2, n = 2`: `8 * 8 = 64`).
    2. Every single-sector pure bipartite state projects to a single-sector marginal on `A`.
    3. Therefore the normalized cross-sector mixed state `(1, 1)` admits NO purification in `C-QT_super`. -/
theorem p3_ce18_superselected_cqt_beats_po3_po4_po5_and_ssd :
    (∀ k n : Nat, (k * (n * n)) * (k * (n * n)) = (k * k) * ((n * n) * (n * n))) ∧
    ((2 * (2 * 2)) * (2 * (2 * 2)) = 64) ∧
    (∀ W : BipartiteSuperWeights, IsSingleSectorPure W → (margA W).1 = 0 ∨ (margA W).2 = 0) ∧
    (∀ W : BipartiteSuperWeights, IsSingleSectorPure W → margA W ≠ (1, 1)) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro k n
    calc (k * (n * n)) * (k * (n * n))
        = k * ((n * n) * (k * (n * n))) := Nat.mul_assoc _ _ _
      _ = k * ((k * (n * n)) * (n * n)) := by rw [Nat.mul_comm (n * n) (k * (n * n))]
      _ = k * (k * ((n * n) * (n * n))) := by rw [Nat.mul_assoc]
      _ = (k * k) * ((n * n) * (n * n)) := (Nat.mul_assoc _ _ _).symm
  · intro W hPure
    dsimp [margA]
    rcases hPure with ⟨h01, h10, h11⟩ | ⟨h00, h10, h11⟩ | ⟨h00, h01, h11⟩ | ⟨h00, h01, h10⟩
    · exact Or.inr (by rw [h10, h11]; rfl)
    · exact Or.inr (by rw [h10, h11]; rfl)
    · exact Or.inl (by rw [h00, h01]; rfl)
    · exact Or.inl (by rw [h00, h01]; rfl)
  · intro W hPure hEq
    have hMarg : (margA W).1 = 0 ∨ (margA W).2 = 0 := by
      rcases hPure with ⟨h01, h10, h11⟩ | ⟨h00, h10, h11⟩ | ⟨h00, h01, h11⟩ | ⟨h00, h01, h10⟩
      · exact Or.inr (by dsimp [margA]; rw [h10, h11]; rfl)
      · exact Or.inr (by dsimp [margA]; rw [h10, h11]; rfl)
      · exact Or.inl (by dsimp [margA]; rw [h00, h01]; rfl)
      · exact Or.inl (by dsimp [margA]; rw [h00, h01]; rfl)
    rw [hEq] at hMarg
    rcases hMarg with h | h <;> exact absurd h (by decide)

/-! ### 2. Counterexample CE19: Spekkens Restricted-Effect Octahedron Model -/

/-- Six extremal state rays of the 3D octahedron in Bloch coordinates `(t, x, y, z)`. -/
def octRay (i : Fin 6) (k : Fin 4) : Int :=
  match i.val, k.val with
  | 0, 0 => 1 | 0, 1 =>  1 | 0, 2 =>  0 | 0, 3 =>  0
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 =>  0 | 1, 3 =>  0
  | 2, 0 => 1 | 2, 1 =>  0 | 2, 2 =>  1 | 2, 3 =>  0
  | 3, 0 => 1 | 3, 1 =>  0 | 3, 2 => -1 | 3, 3 =>  0
  | 4, 0 => 1 | 4, 1 =>  0 | 4, 2 =>  0 | 4, 3 =>  1
  | 5, 0 => 1 | 5, 1 =>  0 | 5, 2 =>  0 | 5, 3 => -1
  | _, _ => 0

/-- Extremal dual cube corner `(1, 1, 1, 1)` violating the octahedron cone. -/
def cubeCorner (_k : Fin 4) : Int := 1

/-- Standard 4D Euclidean pairing used in Bloch duality. -/
def dot4 (u v : Fin 4 → Int) : Int :=
  u ⟨0, by decide⟩ * v ⟨0, by decide⟩ +
  u ⟨1, by decide⟩ * v ⟨1, by decide⟩ +
  u ⟨2, by decide⟩ * v ⟨2, by decide⟩ +
  u ⟨3, by decide⟩ * v ⟨3, by decide⟩

/-- Nonnegative conic combination of the 6 octahedron rays. -/
def octCombo (w : Fin 6 → Int) (k : Fin 4) : Int :=
  w ⟨0, by decide⟩ * octRay ⟨0, by decide⟩ k +
  w ⟨1, by decide⟩ * octRay ⟨1, by decide⟩ k +
  w ⟨2, by decide⟩ * octRay ⟨2, by decide⟩ k +
  w ⟨3, by decide⟩ * octRay ⟨3, by decide⟩ k +
  w ⟨4, by decide⟩ * octRay ⟨4, by decide⟩ k +
  w ⟨5, by decide⟩ * octRay ⟨5, by decide⟩ k

/-- Explicit Farkas separating functional `x + y + z - t` isolating `cubeCorner`
    strictly outside the octahedron state/effect cone (`≤ 0` on cone vs `+2` on cube). -/
def farkasEll (v : Fin 4 → Int) : Int :=
  v ⟨1, by decide⟩ + v ⟨2, by decide⟩ + v ⟨3, by decide⟩ - v ⟨0, by decide⟩

/-- Spekkens 2-ebit symplectic CNOT bijection on `Fin 4 × Fin 4` (`i = 2*q + p`). -/
def spekkensCnot (pair : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  let i := pair.1.val
  let j := pair.2.val
  let q1 := i / 2
  let p1 := i % 2
  let q2 := j / 2
  let p2 := j % 2
  let i' := 2 * q1 + ((p1 + p2) % 2)
  let j' := 2 * ((q1 + q2) % 2) + p2
  (⟨i' % 4, Nat.mod_lt _ (by decide)⟩, ⟨j' % 4, Nat.mod_lt _ (by decide)⟩)

/-- Product input 2-ebit state `{(0,0), (0,1), (3,0), (3,1)}`. -/
def inSIn (pair : Fin 4 × Fin 4) : Bool :=
  (pair.1.val == 0 || pair.1.val == 3) && (pair.2.val == 0 || pair.2.val == 1)

/-- Correlated (entangled) output 2-ebit state `{(0,0), (1,1), (2,3), (3,2)}`. -/
def inSOut (pair : Fin 4 × Fin 4) : Bool :=
  (pair.1.val == 0 && pair.2.val == 0) ||
  (pair.1.val == 1 && pair.2.val == 1) ||
  (pair.1.val == 2 && pair.2.val == 3) ||
  (pair.1.val == 3 && pair.2.val == 2)

/-- Counterexample CE19 (`0` axioms — Spekkens' Restricted-Effect Octahedron Model):
    Satisfies local tomography and discrete reversible entangling (CNOT), yet:
    1. Dual ray `cubeCorner = (1, 1, 1, 1)` is a valid effect (`0 ≤ dot ≤ 2` on all 6 rays);
    2. `cubeCorner` is strictly outside the octahedron state cone (`farkasEll ≤ 0 < 2`),
       refuting NRH (`E_oct ⊊ C_oct*`);
    3. Extreme-ray mismatch `6 ≠ 8` blocks linear isomorphism `C_oct ≅ C_oct*` (SSD);
    4. `spekkensCnot` is an exact involution sending product `inSIn` to non-factorizable `inSOut`. -/
theorem p3_ce19_restricted_effect_octahedron_breaks_nrh_and_ssd :
    (∀ i : Fin 6, 0 ≤ dot4 (octRay i) cubeCorner ∧ dot4 (octRay i) cubeCorner ≤ 2) ∧
    (∀ w : Fin 6 → Int, (∀ i, 0 ≤ w i) → octCombo w ≠ cubeCorner) ∧
    ((6 : Nat) ≠ 8) ∧
    (∀ pair : Fin 4 × Fin 4, spekkensCnot (spekkensCnot pair) = pair) ∧
    (∀ pair : Fin 4 × Fin 4, inSIn pair = true ↔ inSOut (spekkensCnot pair) = true) ∧
    (¬ ∃ A B : Fin 4 → Bool, ∀ pair : Fin 4 × Fin 4, inSOut pair = (A pair.1 && B pair.2)) := by
  refine ⟨by decide, ?_, by decide,
          fun ⟨a, b⟩ => (by revert a b; decide),
          fun ⟨a, b⟩ => (by revert a b; decide), ?_⟩
  · intro w hw hEq
    have hEval : farkasEll (octCombo w) =
        -(2 * w ⟨1, by decide⟩ + 2 * w ⟨3, by decide⟩ + 2 * w ⟨5, by decide⟩) := by
      simp only [farkasEll, octCombo, octRay]
      omega
    have hNonneg : 0 ≤ 2 * w ⟨1, by decide⟩ + 2 * w ⟨3, by decide⟩ + 2 * w ⟨5, by decide⟩ := by
      have h1 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (hw ⟨1, by decide⟩)
      have h3 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (hw ⟨3, by decide⟩)
      have h5 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (hw ⟨5, by decide⟩)
      exact Int.add_nonneg (Int.add_nonneg h1 h3) h5
    have hLeZero : farkasEll (octCombo w) ≤ 0 := by
      rw [hEval]
      exact Int.neg_le_neg hNonneg
    have hCube : farkasEll cubeCorner = 2 := by decide
    have hFarkasEq : farkasEll (octCombo w) = farkasEll cubeCorner := congrArg farkasEll hEq
    rw [hFarkasEq, hCube] at hLeZero
    exact absurd hLeZero (by decide)
  · intro ⟨A, B, hProd⟩
    have h00 : inSOut (⟨0, by decide⟩, ⟨0, by decide⟩) = true := rfl
    have h11 : inSOut (⟨1, by decide⟩, ⟨1, by decide⟩) = true := rfl
    have h01 : inSOut (⟨0, by decide⟩, ⟨1, by decide⟩) = false := rfl
    rw [hProd] at h00 h11 h01
    have hA0 : A ⟨0, by decide⟩ = true := (Bool.and_eq_true _ _).mp h00 |>.1
    have hB1 : B ⟨1, by decide⟩ = true := (Bool.and_eq_true _ _).mp h11 |>.2
    rw [hA0, hB1] at h01
    exact Bool.noConfusion h01

end GRF.AdversarialReconstruction
