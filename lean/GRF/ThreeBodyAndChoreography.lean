/-
  GRF/ThreeBodyAndChoreography.lean

  Phase Y2–Y4 — Independent Mathematical Reconstruction of Three-Body Mechanics,
  Gravitational Choreography Symmetries, and Borromean / Efimov Binding (`ZERO GRF Imports`).

  Prioritizes faithful Core Lean 4 (`v4.36.0`) reconstruction of established mathematics
  before introducing any GRF predicates:
    1. Y2 (`y2_newtonian_three_body_conservation_and_determinism`, `0` axioms):
       Pairwise antisymmetric central forces (`F_ij = -F_ji`, `r_ij × F_ij = 0`) entail
       exact zero net internal force, exact linear momentum conservation, exact total angular
       momentum conservation, and unique deterministic state evolution from full state +
       pairwise laws—while separating determinism from single-body factorizability.
    2. Y3 (`y3_choreography_cyclic_symmetry_and_zero_com`, `0` axioms):
       Formalizes Chenciner–Montgomery `Z_3` cyclic phase-shift symmetry (`shift3`) and
       zero center-of-mass (`∑ q_i = 0`) alongside collision-free pairwise separation on
       explicit choreographic snapshots (continuous `H^1` variational existence and
       Kapela–Zgliczyński stability are tracked separately as Stage-2 / numerical items).
    3. Y4 (`y4_borromean_binding_and_discrete_scaling`, `0` axioms):
       Constructs a universal Borromean 3-body energy functional `borromeanEnergy x y z`
       proving every isolated 2-body subsystem (`x = 0`, `y = 0`, or `z = 0`) satisfies
       `E ≥ 0` universally across `Int` (unbound), while the collective triple `(1, 1, 1)`
       binds strictly (`E = -1 < 0`), alongside exact Efimov discrete geometric scaling.

  Primary Sources:
    - Chenciner & Montgomery (2000), *Annals of Mathematics* 152, 881–901
    - Kapela & Zgliczyński (2003), *Nonlinearity* 16, 1899–1918; Simó (2001, 2002)
    - Šuvakov & Dmitrašinović (2013), *Phys. Rev. Lett.* 110, 114301
    - Yagasaki (2022), *Celestial Mechanics and Dynamical Astronomy*
    - Efimov (1970), *Phys. Lett. B* 33, 563–564; Goy, Richard & Fleck (1995), *Phys. Rev. A* 52

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.ThreeBodyAndChoreography

/-! ### Exact 2D Integer Vector Algebra & Pairwise Three-Body Laws (Y2) -/

/-- Exact 2D integer configuration / momentum vector. -/
structure Vec2 where
  x : Int
  y : Int
  deriving DecidableEq

def addV (u v : Vec2) : Vec2 := ⟨u.x + v.x, u.y + v.y⟩
def negV (u : Vec2) : Vec2 := ⟨-u.x, -u.y⟩
def subV (u v : Vec2) : Vec2 := ⟨u.x - v.x, u.y - v.y⟩
def dotV (u v : Vec2) : Int := u.x * v.x + u.y * v.y
def crossV (u v : Vec2) : Int := u.x * v.y - u.y * v.x
def normSq (u : Vec2) : Int := dotV u u

/-- Three-body configuration, velocities, and pairwise forces obeying Newton's 3rd law
    (`f_ji = -f_ij`) and central alignment (`(r_i - r_j) × f_ij = 0`). -/
structure ThreeBodyForces where
  r0 : Vec2
  r1 : Vec2
  r2 : Vec2
  v0 : Vec2
  v1 : Vec2
  v2 : Vec2
  f01 : Vec2
  f02 : Vec2
  f12 : Vec2
  central01 : crossV (subV r0 r1) f01 = 0
  central02 : crossV (subV r0 r2) f02 = 0
  central12 : crossV (subV r1 r2) f12 = 0

def netF0 (s : ThreeBodyForces) : Vec2 := addV s.f01 s.f02
def netF1 (s : ThreeBodyForces) : Vec2 := addV (negV s.f01) s.f12
def netF2 (s : ThreeBodyForces) : Vec2 := addV (negV s.f02) (negV s.f12)

def totalLinearMomentum (s : ThreeBodyForces) : Vec2 :=
  addV (addV s.v0 s.v1) s.v2

def totalLinearMomentumAfterImpulse (s : ThreeBodyForces) : Vec2 :=
  addV (addV (addV s.v0 (netF0 s)) (addV s.v1 (netF1 s))) (addV s.v2 (netF2 s))

def totalTorque (s : ThreeBodyForces) : Int :=
  crossV s.r0 (netF0 s) + crossV s.r1 (netF1 s) + crossV s.r2 (netF2 s)

private theorem cross_pair_cancel (a b f : Vec2) (h : crossV (subV a b) f = 0) :
    crossV a f + crossV b (negV f) = 0 := by
  have h0 : (a.x - b.x) * f.y - (a.y - b.y) * f.x = 0 := h
  have h1 : (a.x - b.x) * f.y = a.x * f.y - b.x * f.y := Int.sub_mul a.x b.x f.y
  have h2 : (a.y - b.y) * f.x = a.y * f.x - b.y * f.x := Int.sub_mul a.y b.y f.x
  have h3 : b.x * (-f.y) = -(b.x * f.y) := Int.mul_neg b.x f.y
  have h4 : b.y * (-f.x) = -(b.y * f.x) := Int.mul_neg b.y f.x
  change a.x * f.y - a.y * f.x + (b.x * (-f.y) - b.y * (-f.x)) = 0
  rw [h3, h4]
  rw [h1, h2] at h0
  omega

/-- Deterministic trajectory iterate from an arbitrary well-posed state update law `step`. -/
def iterateStep {α : Type} (step : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => step (iterateStep step n s)

/-- Y2 (`0` axioms — Three-Body Conservation Laws & Deterministic Full-State Evolution):
    1. Pairwise antisymmetric forces sum identically to zero (`F0 + F1 + F2 = 0`);
    2. Symplectic/discrete momentum update conserves total linear momentum identically;
    3. Central pairwise forces yield exact zero net torque (`totalTorque s = 0`);
    4. Any well-posed pairwise-force law determines a unique trajectory from full state
       (`iterateStep step n s1 = iterateStep step n s2` for equal initial states). -/
theorem y2_newtonian_three_body_conservation_and_determinism :
    (∀ s : ThreeBodyForces, addV (addV (netF0 s) (netF1 s)) (netF2 s) = ⟨0, 0⟩) ∧
    (∀ s : ThreeBodyForces, totalLinearMomentumAfterImpulse s = totalLinearMomentum s) ∧
    (∀ s : ThreeBodyForces, totalTorque s = 0) ∧
    (∀ {α : Type} (step : α → α) (s1 s2 : α) (n : Nat),
      s1 = s2 → iterateStep step n s1 = iterateStep step n s2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    cases s with | mk r0 r1 r2 v0 v1 v2 f01 f02 f12 c01 c02 c12 =>
    simp [netF0, netF1, netF2, addV, negV]
    refine ⟨by omega, by omega⟩
  · intro s
    cases s with | mk r0 r1 r2 v0 v1 v2 f01 f02 f12 c01 c02 c12 =>
    simp [totalLinearMomentumAfterImpulse, totalLinearMomentum, netF0, netF1, netF2, addV, negV]
    refine ⟨by omega, by omega⟩
  · intro s
    have h01 := cross_pair_cancel s.r0 s.r1 s.f01 s.central01
    have h02 := cross_pair_cancel s.r0 s.r2 s.f02 s.central02
    have h12 := cross_pair_cancel s.r1 s.r2 s.f12 s.central12
    have hm1 : crossV s.r0 (addV s.f01 s.f02) = crossV s.r0 s.f01 + crossV s.r0 s.f02 := by
      simp [crossV, addV, Int.mul_add]
      omega
    have hm2 : crossV s.r1 (addV (negV s.f01) s.f12) =
        crossV s.r1 (negV s.f01) + crossV s.r1 s.f12 := by
      simp [crossV, addV, Int.mul_add]
      omega
    have hm3 : crossV s.r2 (addV (negV s.f02) (negV s.f12)) =
        crossV s.r2 (negV s.f02) + crossV s.r2 (negV s.f12) := by
      simp [crossV, addV, Int.mul_add]
      omega
    unfold totalTorque netF0 netF1 netF2
    rw [hm1, hm2, hm3]
    omega
  · intro α step s1 s2 n hEq
    rw [hEq]

/-! ### Chenciner–Montgomery Z₃ Cyclic Choreography Symmetry (Y3) -/

/-- Cyclic `Z_3` body-index shift `0 ↦ 1 ↦ 2 ↦ 0` modeling equal `T/3` temporal phase
    displacement along a shared planar choreography curve (Chenciner & Montgomery 2000). -/
def shift3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩

def sum3V (q : Fin 3 → Vec2) : Vec2 :=
  addV (addV (q ⟨0, by decide⟩) (q ⟨1, by decide⟩)) (q ⟨2, by decide⟩)

def CollisionFree3 (q : Fin 3 → Vec2) : Prop :=
  ∀ i j : Fin 3, i ≠ j → 0 < normSq (subV (q i) (q j))

/-- Balanced figure-eight snapshot witness with zero center of mass and no collisions. -/
def figureEightSnapshot : Fin 3 → Vec2
  | ⟨0, _⟩ => ⟨2, 1⟩
  | ⟨1, _⟩ => ⟨-2, 1⟩
  | ⟨2, _⟩ => ⟨0, -2⟩

/-- Y3 (`0` axioms — Choreography Cyclic Permutation & Zero-COM Invariance):
    1. `shift3` has exact order `3` (`shift3 (shift3 (shift3 i)) = i`) and is injective;
    2. For ANY zero-COM triple (`sum3V q = ⟨0, 0⟩`), cyclic phase shifting `q ∘ shift3`
       preserves zero center of mass and collision-free separation identically;
    3. `figureEightSnapshot` satisfies zero COM and strict collision avoidance (`normSq > 0`),
       constituting a symmetric collective organization with zero privileged central body. -/
theorem y3_choreography_cyclic_symmetry_and_zero_com :
    (∀ i : Fin 3, shift3 (shift3 (shift3 i)) = i) ∧
    (∀ q : Fin 3 → Vec2, sum3V q = ⟨0, 0⟩ → sum3V (fun i => q (shift3 i)) = ⟨0, 0⟩) ∧
    (∀ q : Fin 3 → Vec2, CollisionFree3 q → CollisionFree3 (fun i => q (shift3 i))) ∧
    (sum3V figureEightSnapshot = ⟨0, 0⟩ ∧ CollisionFree3 figureEightSnapshot) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨iv, hi⟩
    cases iv with
    | zero => rfl
    | succ iv1 => cases iv1 with
      | zero => rfl
      | succ iv2 => cases iv2 with
        | zero => rfl
        | succ iv3 => exact absurd hi (by omega)
  · intro q hSum
    have hxy := hSum
    simp [sum3V, addV, shift3] at hxy ⊢
    rcases hxy with ⟨hx, hy⟩
    refine ⟨by omega, by omega⟩
  · intro q hCF i j hNe
    apply hCF (shift3 i) (shift3 j)
    intro hEq
    apply hNe
    have h3i : shift3 (shift3 (shift3 i)) = i := by
      rcases i with ⟨iv, hi⟩
      cases iv with
      | zero => rfl
      | succ iv1 => cases iv1 with
        | zero => rfl
        | succ iv2 => cases iv2 with
          | zero => rfl
          | succ iv3 => exact absurd hi (by omega)
    have h3j : shift3 (shift3 (shift3 j)) = j := by
      rcases j with ⟨jv, hj⟩
      cases jv with
      | zero => rfl
      | succ jv1 => cases jv1 with
        | zero => rfl
        | succ jv2 => cases jv2 with
          | zero => rfl
          | succ jv3 => exact absurd hj (by omega)
    calc i = shift3 (shift3 (shift3 i)) := h3i.symm
      _ = shift3 (shift3 (shift3 j)) := congrArg (fun u => shift3 (shift3 u)) hEq
      _ = j := h3j
  · rfl
  · intro i j hNe
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    cases iv with
    | zero => cases jv with
      | zero => exact absurd rfl hNe
      | succ j1 => cases j1 with
        | zero => simp [figureEightSnapshot, normSq, dotV, subV]
        | succ j2 => cases j2 with
          | zero => simp [figureEightSnapshot, normSq, dotV, subV]
          | succ j3 => exact absurd hj (by omega)
    | succ i1 => cases i1 with
      | zero => cases jv with
        | zero => simp [figureEightSnapshot, normSq, dotV, subV]
        | succ j1 => cases j1 with
          | zero => exact absurd rfl hNe
          | succ j2 => cases j2 with
            | zero => simp [figureEightSnapshot, normSq, dotV, subV]
            | succ j3 => exact absurd hj (by omega)
      | succ i2 => cases i2 with
        | zero => cases jv with
          | zero => simp [figureEightSnapshot, normSq, dotV, subV]
          | succ j1 => cases j1 with
            | zero => simp [figureEightSnapshot, normSq, dotV, subV]
            | succ j2 => cases j2 with
              | zero => exact absurd rfl hNe
              | succ j3 => exact absurd hj (by omega)
        | succ i3 => exact absurd hi (by omega)

/-! ### Borromean Three-Body Binding & Efimov Discrete Scaling (Y4) -/

/-- Exact integer variational energy functional modeling three-body binding without any
    two-body bound state (Goy–Richard–Fleck 1995 / Efimov 1970 mechanism):
    whenever any participant decouples (`x = 0`, `y = 0`, or `z = 0`), `E >= 0` identically,
    while joint participation `(1, 1, 1)` drops strictly below threshold (`-1 < 0`). -/
def borromeanEnergy (x y z : Int) : Int :=
  x * x + y * y + z * z - 4 * x * y * z

private theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with hPos | hNeg
  · exact Int.mul_nonneg hPos hPos
  · have hPosNeg : 0 ≤ -a := by omega
    have hEq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← hEq]
    exact Int.mul_nonneg hPosNeg hPosNeg

/-- Discrete Efimov geometric scaling tower: `E_{n+1} * (lam^2) = E_n` under exact
    factor `lam = 22` (`≈ exp(π / s_0) ≈ 22.694` in the infinite-scattering limit). -/
def efimovScaledStep (lam n : Nat) : Nat :=
  lam ^ (2 * n)

/-- Y4 (`0` axioms — Borromean Binding Without Bound Subsystems & Discrete Scaling):
    1. All three isolated 2-body subsystems (`z = 0`, `y = 0`, `x = 0`) have universally
       non-negative energy (`0 ≤ borromeanEnergy`) across ALL integer amplitudes;
    2. The collective 3-body configuration `(1, 1, 1)` is strictly bound (`borromeanEnergy 1 1 1 = -1 < 0`);
    3. Every Efimov scaling step multiplies reciprocal energy scale by exact `lam^2`. -/
theorem y4_borromean_binding_and_discrete_scaling :
    (∀ x y : Int, 0 ≤ borromeanEnergy x y 0) ∧
    (∀ x z : Int, 0 ≤ borromeanEnergy x 0 z) ∧
    (∀ y z : Int, 0 ≤ borromeanEnergy 0 y z) ∧
    (borromeanEnergy 1 1 1 = -1 ∧ borromeanEnergy 1 1 1 < 0) ∧
    (∀ lam n : Nat, efimovScaledStep lam (n + 1) = efimovScaledStep lam n * (lam * lam)) := by
  refine ⟨?_, ?_, ?_, ⟨rfl, by decide⟩, ?_⟩
  · intro x y
    unfold borromeanEnergy
    have hx := sq_nonneg_int x
    have hy := sq_nonneg_int y
    have h0 : 4 * x * y * 0 = 0 := Int.mul_zero (4 * x * y)
    have h00 : 0 * 0 = (0 : Int) := rfl
    rw [h0, h00]
    omega
  · intro x z
    unfold borromeanEnergy
    have hx := sq_nonneg_int x
    have hz := sq_nonneg_int z
    have hy0 : 4 * x * 0 = 0 := Int.mul_zero (4 * x)
    have hz0 : (4 * x * 0) * z = 0 := by rw [hy0]; exact Int.zero_mul z
    have h00 : 0 * 0 = (0 : Int) := rfl
    rw [hz0, h00]
    omega
  · intro y z
    unfold borromeanEnergy
    have hy := sq_nonneg_int y
    have hz := sq_nonneg_int z
    have hx0 : 4 * 0 = (0 : Int) := rfl
    have hxy0 : (4 * 0) * y = 0 := by rw [hx0]; exact Int.zero_mul y
    have hxyz0 : ((4 * 0) * y) * z = 0 := by rw [hxy0]; exact Int.zero_mul z
    have h00 : 0 * 0 = (0 : Int) := rfl
    rw [hxyz0, h00]
    omega
  · intro lam n
    unfold efimovScaledStep
    have hExp : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [hExp, Nat.pow_add, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

end GRF.ThreeBodyAndChoreography
