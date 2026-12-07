/-
  GRF/PhysicalDiscrimination.lean

  Phase O2 — Physical Discrimination & Bell Monogamy Audit (Counterexample CE13).

  Tests symmetric `1 → 2` no-signaling copy-extension (`SymBobExt`) as a candidate
  relational-fitness physical principle across Bell–CHSH correlations:
    1. `o2_sym_bob_ext_exact_identities` (choice-free):
       Exact integer linear identities on any scaled tripartite no-signaling
       extension `P0(a, b0, b1)`, `P1(a, b0, b1)` of total weight `D`:
         `2*D - chsh = 4 * (P0 T F F + P0 F T T + P1 T F T + P1 F T F)`
         `2*D + chsh = 4 * (P0 F F F + P0 T T T + P1 F F T + P1 T T F)`.
    2. Counterexample CE13 (`o2_ce13_symmetric_bob_extension_forces_chsh_le_two`):
       Proves for EVERY `SymBobExt D P0 P1` that `-(2 * D) ≤ chshExt P0 P1 ≤ 2 * D`
       (Terhal–Doherty–Spedalieri 2003 / Toner 2009 CHSH monogamy!).
    3. `o2_quantum_tsirelson_and_pr_exclude_sym_bob_ext`:
       Concludes that unrestricted `1 → 2` symmetric copy-extension excludes BOTH
       post-quantum PR (`4 * D`) AND legitimate quantum correlations (such as
       quantum-attainable `chsh = 2828` at `D = 1000`, strictly below `2√2 · 1000`),
       refuting it as a quantum-faithful selector (`P-O2` over-excludes `C-QT`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.PhysicalDiscrimination

/-- Bipolar sign `{+1, -1}` corresponding to Boolean outcomes `{false, true}`. -/
def sgnBool (b : Bool) : Int :=
  if b then -1 else 1

/-- Integer-scaled (`D ≥ 0`) tripartite no-signaling `1 → 2` symmetric Bob extension:
    `P0 a b0 b1` represents Alice choice `x = false`; `P1 a b0 b1` represents `x = true`.
    Condition `ns` expresses no-signaling from Alice to Bob's joint `(b0, b1)` marginal. -/
structure SymBobExt (D : Int) (P0 P1 : Bool → Bool → Bool → Int) : Prop where
  nonneg0 : ∀ a b0 b1 : Bool, 0 ≤ P0 a b0 b1
  nonneg1 : ∀ a b0 b1 : Bool, 0 ≤ P1 a b0 b1
  norm0 :
    P0 false false false + P0 false false true + P0 false true false + P0 false true true +
    P0 true  false false + P0 true  false true + P0 true  true false + P0 true  true  true = D
  norm1 :
    P1 false false false + P1 false false true + P1 false true false + P1 false true true +
    P1 true  false false + P1 true  false true + P1 true  true false + P1 true  true  true = D
  ns : ∀ b0 b1 : Bool,
    P0 false b0 b1 + P0 true b0 b1 = P1 false b0 b1 + P1 true b0 b1

/-- Scaled CHSH correlation expression `E00 + E01 + E10 - E11` over `SymBobExt`. -/
def chshExt (P0 P1 : Bool → Bool → Bool → Int) : Int :=
  let sum8 := fun (f : Bool → Bool → Bool → Int) =>
    f false false false + f false false true + f false true false + f false true true +
    f true  false false + f true  false true + f true  true false + f true  true  true
  let E00 := sum8 (fun a b0 b1 => sgnBool a * sgnBool b0 * P0 a b0 b1)
  let E01 := sum8 (fun a b0 b1 => sgnBool a * sgnBool b1 * P0 a b0 b1)
  let E10 := sum8 (fun a b0 b1 => sgnBool a * sgnBool b0 * P1 a b0 b1)
  let E11 := sum8 (fun a b0 b1 => sgnBool a * sgnBool b1 * P1 a b0 b1)
  E00 + E01 + E10 - E11

/-- O2.1 (Exact Symmetric Bob-Extension Linear Identities, `[propext, Quot.sound]`, zero Choice):
    Every tripartite no-signaling symmetric extension satisfies exact linear sum-of-nonnegatives
    identities forcing the Terhal–Doherty–Spedalieri / Toner CHSH monogamy bound. -/
theorem o2_sym_bob_ext_exact_identities {D : Int} {P0 P1 : Bool → Bool → Bool → Int}
    (ext : SymBobExt D P0 P1) :
    2 * D - chshExt P0 P1 =
      4 * (P0 true false false + P0 false true true + P1 true false true + P1 false true false) ∧
    2 * D + chshExt P0 P1 =
      4 * (P0 false false false + P0 true true true + P1 false false true + P1 true true false) := by
  have h0 := ext.norm0
  have h1 := ext.norm1
  have hns00 := ext.ns false false
  have hns11 := ext.ns true true
  have hns01 := ext.ns false true
  have hns10 := ext.ns true false
  dsimp [chshExt, sgnBool]
  constructor <;> omega

/-- Counterexample CE13 (`[propext, Quot.sound]`, zero `Classical.choice`):
    Refutes unrestricted `1 → 2` symmetric copy-extension (`P-O2`) as a candidate
    quantum-preserving fitness principle, proving it forces ALL correlations to obey
    the classical CHSH bound `|S| ≤ 2 * D`. -/
theorem o2_ce13_symmetric_bob_extension_forces_chsh_le_two
    {D : Int} {P0 P1 : Bool → Bool → Bool → Int} (ext : SymBobExt D P0 P1) :
    -(2 * D) ≤ chshExt P0 P1 ∧ chshExt P0 P1 ≤ 2 * D := by
  obtain ⟨hup, hlo⟩ := o2_sym_bob_ext_exact_identities ext
  have ha := ext.nonneg0 true false false
  have hb := ext.nonneg0 false true true
  have hc := ext.nonneg1 true false true
  have hd := ext.nonneg1 false true false
  have he := ext.nonneg0 false false false
  have hf := ext.nonneg0 true true true
  have hg := ext.nonneg1 false false true
  have hh := ext.nonneg1 true true false
  have hsum1 : 0 ≤ P0 true false false + P0 false true true + P1 true false true + P1 false true false :=
    Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ha hb) hc) hd
  have hsum2 : 0 ≤ P0 false false false + P0 true true true + P1 false false true + P1 true true false :=
    Int.add_nonneg (Int.add_nonneg (Int.add_nonneg he hf) hg) hh
  have hdiff_up : 0 ≤ 2 * D - chshExt P0 P1 := by
    rw [hup]
    exact Int.mul_nonneg (by decide : (0 : Int) ≤ 4) hsum1
  have hdiff_lo : 0 ≤ 2 * D + chshExt P0 P1 := by
    rw [hlo]
    exact Int.mul_nonneg (by decide : (0 : Int) ≤ 4) hsum2
  refine ⟨?_, Int.sub_nonneg.mp hdiff_up⟩
  have h1 := Int.add_le_add_right hdiff_lo (-(2 * D))
  have hlhs : 0 + -(2 * D) = -(2 * D) := Int.zero_add _
  have hrhs : 2 * D + chshExt P0 P1 + -(2 * D) = chshExt P0 P1 := by
    rw [Int.add_comm (2 * D) (chshExt P0 P1), Int.add_assoc, Int.add_right_neg, Int.add_zero]
  rw [hlhs, hrhs] at h1
  exact h1

/-- O2.2 (Quantum Tsirelson & PR Exclusion Under Symmetric Extension, `[propext, Quot.sound]`, zero Choice):
    (a) At scale `D = 1000`, NO `SymBobExt` can reach quantum-attainable `chshExt = 2828`
        (strictly below quantum Tsirelson `2828^2 < 8000000 = (2√2 · 1000)^2`);
    (b) For ANY `D > 0`, NO `SymBobExt` can attain the PR-box value `4 * D`. -/
theorem o2_quantum_tsirelson_and_pr_exclude_sym_bob_ext :
    (2828 * 2828 < 8 * 1000 * 1000) ∧
    (∀ P0 P1, SymBobExt 1000 P0 P1 → chshExt P0 P1 ≠ 2828) ∧
    (∀ (D : Int) P0 P1, 0 < D → SymBobExt D P0 P1 → chshExt P0 P1 ≠ 4 * D) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro P0 P1 ext hEq
    have hle := (o2_ce13_symmetric_bob_extension_forces_chsh_le_two ext).2
    rw [hEq] at hle
    exact absurd hle (by decide)
  · intro D P0 P1 hpos ext hEq
    have hle := (o2_ce13_symmetric_bob_extension_forces_chsh_le_two ext).2
    rw [hEq] at hle
    have h4 : 2 * D + 2 * D = 4 * D := by
      have : (2 : Int) + 2 = 4 := rfl
      rw [← Int.add_mul, this]
    rw [← h4] at hle
    have hle0 := Int.add_le_add_left hle (-(2 * D))
    have hL : -(2 * D) + (2 * D + 2 * D) = 2 * D := by
      rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]
    have hR : -(2 * D) + 2 * D = 0 := Int.add_left_neg _
    rw [hL, hR] at hle0
    have h2pos : 0 < 2 * D := Int.mul_pos (by decide : (0 : Int) < 2) hpos
    exact Int.lt_irrefl 0 (Int.lt_of_lt_of_le h2pos hle0)

end GRF.PhysicalDiscrimination
