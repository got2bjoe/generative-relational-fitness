/-
  GRF/BellAndGhostworldAudit.lean

  Machine-checked kernel certificates from Phases A–H (**0 axioms** throughout!):
    1. `chsh_local_bound_le_two`: All 16 deterministic `(2,2,2,2)` strategies satisfy `-2 ≤ CHSH ≤ 2`.
    2. `boxworld_ssd_linear_obstruction`: Boxworld extremal rays satisfy `r₀ + r₂ = r₁ + r₃`.
    3. `theorem_g1_1_z_int_certificate` (Phase G Theorem G1.1):
       Direct kernel verification of the exact `9×9` integer SDP dual certificate `Z_int`
       excluding `P*` from NPA Level 1 `Q_1^(4,4,2)`:
         - Exact symmetry & `12/12` free AA / BB off-diagonal zeros
         - Exact pure-integer Cholesky identity `cw * Z_int = ∑_k wCoeff_k * v_k * v_k^T`
           with `cw > 0`, `9/9` strictly positive weights `wCoeff_k > 0`,
           upper-triangular `vRow k i = 0` (`i < k`), and `vRow k k > 0`
         - General strict positive-definiteness theorem `0 < x^T Z_int x` for ALL nonzero `x : Fin 9 → Int`
         - Exact negative trace `4 * tr(Z_int * G_1(P*)) = -72 < 0` (i.e. `tr = -18 < 0`)
    4. `theorem_h5_1_directed_underdetermination` (Phase H Task H5):
       `G1` (3-cycle) and `G2` (acyclic tournament) on `Fin 3` share identical undirected
       hypergraph `K_3`, yet no bijection `π : Fin 3 → Fin 3` maps `G1` to `G2`.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.BellAndGhostworldAudit

/-! ### 1. Phase A: Exact Deterministic CHSH Bound `|CHSH| ≤ 2` -/

def signInt (b : Bool) : Int :=
  if b then 1 else -1

def chshDet (a0 a1 b0 b1 : Bool) : Int :=
  signInt a0 * signInt b0 +
  signInt a0 * signInt b1 +
  signInt a1 * signInt b0 -
  signInt a1 * signInt b1

theorem chsh_local_bound_le_two :
    ∀ a0 a1 b0 b1 : Bool, -2 ≤ chshDet a0 a1 b0 b1 ∧ chshDet a0 a1 b0 b1 ≤ 2 := by
  decide

/-! ### 2. Phase D: Boxworld Static Self-Duality Linear Obstruction -/

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def vec3Add (u v : Vec3) : Vec3 :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

theorem boxworld_ssd_linear_obstruction :
    let r0 : Vec3 := ⟨1,  1,  1⟩
    let r1 : Vec3 := ⟨1,  1, -1⟩
    let r2 : Vec3 := ⟨1, -1, -1⟩
    let r3 : Vec3 := ⟨1, -1,  1⟩
    vec3Add r0 r2 = vec3Add r1 r3 := by
  rfl

/-! ### 3. Phase G Theorem G1.1: Exact Integer 9×9 PD Dual Certificate (`P* ∉ Q_1^(4,4,2)`) -/

def zInt (i j : Fin 9) : Int :=
  match i.val, j.val with
  | 0, 0 => 1128 | 0, 1 => 4    | 0, 2 => -464 | 0, 3 => -464 | 0, 4 => -464
  | 0, 5 => 393  | 0, 6 => -253 | 0, 7 => -253 | 0, 8 => -253
  | 1, 0 => 4    | 1, 1 => 194  | 1, 2 => 0    | 1, 3 => 0    | 1, 4 => 0
  | 1, 5 => -103 | 1, 6 => -163 | 1, 7 => -163 | 1, 8 => -163
  | 2, 0 => -464 | 2, 1 => 0    | 2, 2 => 576  | 2, 3 => 0    | 2, 4 => 0
  | 2, 5 => -163 | 2, 6 => -90  | 2, 7 => -90  | 2, 8 => 488
  | 3, 0 => -464 | 3, 1 => 0    | 3, 2 => 0    | 3, 3 => 576  | 3, 4 => 0
  | 3, 5 => -163 | 3, 6 => -90  | 3, 7 => 488  | 3, 8 => -90
  | 4, 0 => -464 | 4, 1 => 0    | 4, 2 => 0    | 4, 3 => 0    | 4, 4 => 576
  | 4, 5 => -163 | 4, 6 => 488  | 4, 7 => -90  | 4, 8 => -90
  | 5, 0 => 393  | 5, 1 => -103 | 5, 2 => -163 | 5, 3 => -163 | 5, 4 => -163
  | 5, 5 => 197  | 5, 6 => 0    | 5, 7 => 0    | 5, 8 => 0
  | 6, 0 => -253 | 6, 1 => -163 | 6, 2 => -90  | 6, 3 => -90  | 6, 4 => 488
  | 6, 5 => 0    | 6, 6 => 585  | 6, 7 => 0    | 6, 8 => 0
  | 7, 0 => -253 | 7, 1 => -163 | 7, 2 => -90  | 7, 3 => 488  | 7, 4 => -90
  | 7, 5 => 0    | 7, 6 => 0    | 7, 7 => 585  | 7, 8 => 0
  | 8, 0 => -253 | 8, 1 => -163 | 8, 2 => 488  | 8, 3 => -90  | 8, 4 => -90
  | 8, 5 => 0    | 8, 6 => 0    | 8, 7 => 0    | 8, 8 => 585
  | _, _ => 0

def cw : Int := 2808533547468580630303855482502148161920

def wCoeff (k : Fin 9) : Int :=
  match k.val with
  | 0 => 2489834705202642402751644931296230640
  | 1 => 182058694443012752467947128641140
  | 2 => 155964031547683640648519938140
  | 3 => 1427446036843933599894233820
  | 4 => 163496708872776531064851662260
  | 5 => 12878054763137690316456110804505
  | 6 => 3147438234075581956096223
  | 7 => 2305450822036046437553892
  | 8 => 15898868448557568414904171340629712118540
  | _ => 0

def vRow (k i : Fin 9) : Int :=
  match k.val, i.val with
  | 0, 0 => 1128 | 0, 1 => 4 | 0, 2 => -464 | 0, 3 => -464 | 0, 4 => -464
  | 0, 5 => 393  | 0, 6 => -253 | 0, 7 => -253 | 0, 8 => -253
  | 1, 1 => 54704 | 1, 2 => 464 | 1, 3 => 464 | 1, 4 => 464
  | 1, 5 => -29439 | 1, 6 => -45713 | 1, 7 => -45713 | 1, 8 => -45713
  | 2, 2 => 2633456 | 2, 3 => -1305232 | 2, 4 => -1305232
  | 2, 5 => -3111 | 2, 6 => -1317655 | 2, 7 => -1317655 | 2, 8 => 2634709
  | 3, 3 => 23908032 | 3, 4 => -23494176
  | 3, 5 => -55998 | 3, 6 => -23717790 | 3, 7 => 23849009 | 3, 8 => -142037
  | 4, 4 => 413856 | 4, 5 => -55998 | 4, 6 => 273256 | 4, 7 => -142037 | 4, 8 => -142037
  | 5, 5 => 28456 | 5, 6 => 6887 | 5, 7 => 6887 | 5, 8 => 6887
  | 6, 6 => 72587995 | 6, 7 => 11208403 | 6, 8 => 11208403
  | 7, 7 => 83796398 | 7, 8 => 11208403
  | 8, 8 => 1
  | _, _ => 0

def sum9 (f : Fin 9 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

theorem z_int_symmetric_and_free_zeros :
    (∀ i j : Fin 9, zInt i j = zInt j i) ∧
    (∀ i j : Fin 9,
      ((1 ≤ i.val ∧ i.val ≤ 4 ∧ 1 ≤ j.val ∧ j.val ≤ 4 ∧ i ≠ j) ∨
       (5 ≤ i.val ∧ i.val ≤ 8 ∧ 5 ≤ j.val ∧ j.val ≤ 8 ∧ i ≠ j)) →
      zInt i j = 0) := by
  decide

theorem z_int_cholesky_exact_identity :
    0 < cw ∧
    (∀ k : Fin 9, 0 < wCoeff k) ∧
    (∀ k : Fin 9, 0 < vRow k k) ∧
    (∀ k i : Fin 9, i.val < k.val → vRow k i = 0) ∧
    (∀ i j : Fin 9, cw * zInt i j = sum9 (fun k => wCoeff k * vRow k i * vRow k j)) := by
  decide

def quadZ (x : Fin 9 → Int) : Int :=
  sum9 (fun i => sum9 (fun j => x i * zInt i j * x j))

def dotV (k : Fin 9) (x : Fin 9 → Int) : Int :=
  sum9 (fun i => vRow k i * x i)

private theorem sum9_add (f g : Fin 9 → Int) :
    sum9 (fun i => f i + g i) = sum9 f + sum9 g := by
  dsimp [sum9]
  omega

private theorem sum9_mul_left (c : Int) (f : Fin 9 → Int) :
    c * sum9 f = sum9 (fun i => c * f i) := by
  dsimp [sum9]
  simp only [Int.mul_add]

private theorem sum9_mul_right (f : Fin 9 → Int) (c : Int) :
    sum9 f * c = sum9 (fun i => f i * c) := by
  dsimp [sum9]
  simp only [Int.add_mul]

private theorem sum9_congr (f g : Fin 9 → Int) (h : ∀ i, f i = g i) :
    sum9 f = sum9 g := by
  dsimp [sum9]
  rw [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8]

private theorem sum9_swap (h : Fin 9 → Fin 9 → Int) :
    sum9 (fun i => sum9 (fun j => h i j)) = sum9 (fun j => sum9 (fun i => h i j)) := by
  simp only [sum9]
  omega

/-- Exact polynomial identity (**0 axioms**):
    `cw * quadZ x = ∑_k wCoeff k * (dotV k x)^2` for ALL `x : Fin 9 → Int`. -/
theorem quad_z_eq_sum_squares (x : Fin 9 → Int) :
    cw * quadZ x = sum9 (fun k => wCoeff k * (dotV k x * dotV k x)) := by
  have hL : cw * quadZ x =
      sum9 (fun i => sum9 (fun j => sum9 (fun k => wCoeff k * (vRow k i * x i) * (vRow k j * x j)))) := by
    dsimp [quadZ]
    rw [sum9_mul_left]
    apply sum9_congr; intro i
    rw [sum9_mul_left]
    apply sum9_congr; intro j
    have hch := z_int_cholesky_exact_identity.2.2.2.2 i j
    have h1 : cw * (x i * zInt i j * x j) = (x i * x j) * (cw * zInt i j) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [h1, hch, sum9_mul_left]
    apply sum9_congr; intro k
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [hL]
  have h1 : sum9 (fun i => sum9 (fun j => sum9 (fun k => wCoeff k * (vRow k i * x i) * (vRow k j * x j)))) =
      sum9 (fun i => sum9 (fun k => sum9 (fun j => wCoeff k * (vRow k i * x i) * (vRow k j * x j)))) := by
    apply sum9_congr; intro i; exact sum9_swap _
  rw [h1, sum9_swap]
  apply sum9_congr; intro k
  dsimp [dotV]
  rw [sum9_mul_right, sum9_mul_left]
  apply sum9_congr; intro i
  rw [sum9_mul_left]
  rw [sum9_mul_left]
  apply sum9_congr; intro j
  simp only [Int.mul_assoc]

private theorem sum9_nonneg (f : Fin 9 → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ sum9 f := by
  dsimp [sum9]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
  have := h 5; have := h 6; have := h 7; have := h 8
  omega

private theorem sum9_pos_of_witness (f : Fin 9 → Int) (hnn : ∀ i, 0 ≤ f i)
    (k : Fin 9) (hk : 0 < f k) : 0 < sum9 f := by
  dsimp [sum9]
  have := hnn 0; have := hnn 1; have := hnn 2; have := hnn 3; have := hnn 4
  have := hnn 5; have := hnn 6; have := hnn 7; have := hnn 8
  match k with
  | 0 => omega | 1 => omega | 2 => omega
  | 3 => omega | 4 => omega | 5 => omega
  | 6 => omega | 7 => omega | 8 => omega

private theorem last_nonzero_aux (x : Fin 9 → Int) :
    ∀ n : Nat, n ≤ 9 → (∃ i : Fin 9, i.val < n ∧ x i ≠ 0) →
      ∃ k : Fin 9, x k ≠ 0 ∧ ∀ i : Fin 9, k.val < i.val → i.val < n → x i = 0 := by
  intro n
  induction n with
  | zero =>
    intro _ ⟨i, hi, _⟩
    exact False.elim (Nat.not_lt_zero _ hi)
  | succ m ih =>
    intro hm ⟨i, hi, hxi⟩
    let mk : Fin 9 := ⟨m, by omega⟩
    if hxm : x mk = 0 then
      have hne_m : i ≠ mk := by
        intro heq
        have heqx : x i = x mk := congrArg x heq
        rw [heqx, hxm] at hxi
        exact hxi rfl
      have hilt_m : i.val < m := by
        have h1 : i.val ≠ m := fun hv => hne_m (Fin.ext hv)
        omega
      obtain ⟨k, hxk, htail⟩ := ih (by omega) ⟨i, hilt_m, hxi⟩
      refine ⟨k, hxk, ?_⟩
      intro j hj1 hj2
      if hjm : j.val = m then
        have heqj : x j = x mk := congrArg x (Fin.ext hjm)
        rw [heqj, hxm]
      else
        exact htail j hj1 (by omega)
    else
      refine ⟨mk, hxm, ?_⟩
      intro j hj1 hj2
      have : m < j.val := hj1
      omega

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by simp [Int.neg_mul, Int.mul_neg]
    rw [heq]
    exact Int.mul_nonneg hneg hneg

/-- Constructive Strict Positive-Definiteness over ALL `x : Fin 9 → Int` (**0 axioms**):
    `0 ≤ x^T Z_int x` everywhere, and `0 < x^T Z_int x` whenever `x ≠ 0`. -/
theorem theorem_g1_1_z_int_strict_pd :
    (∀ x : Fin 9 → Int, 0 ≤ quadZ x) ∧
    (∀ x : Fin 9 → Int, (∃ i : Fin 9, x i ≠ 0) → 0 < quadZ x) := by
  have hcw : 0 < cw := z_int_cholesky_exact_identity.1
  have hwpos : ∀ k : Fin 9, 0 < wCoeff k := z_int_cholesky_exact_identity.2.1
  have hvdiag : ∀ k : Fin 9, 0 < vRow k k := z_int_cholesky_exact_identity.2.2.1
  have hvzero : ∀ k i : Fin 9, i.val < k.val → vRow k i = 0 := z_int_cholesky_exact_identity.2.2.2.1
  have term_nonneg : ∀ x : Fin 9 → Int, ∀ k : Fin 9, 0 ≤ wCoeff k * (dotV k x * dotV k x) := by
    intro x k
    exact Int.mul_nonneg (Int.le_of_lt (hwpos k)) (int_sq_nonneg (dotV k x))
  constructor
  · intro x
    have hsum : 0 ≤ cw * quadZ x := by
      rw [quad_z_eq_sum_squares x]
      exact sum9_nonneg _ (term_nonneg x)
    exact Int.nonneg_of_mul_nonneg_right hsum hcw
  · intro x hx
    obtain ⟨k, hxk, htail⟩ := last_nonzero_aux x 9 (Nat.le_refl 9) (by
      obtain ⟨i, hi⟩ := hx; exact ⟨i, i.isLt, hi⟩)
    have hdot : dotV k x = vRow k k * x k := by
      dsimp [dotV]
      have hterm : ∀ i : Fin 9, vRow k i * x i = if i = k then vRow k k * x k else 0 := by
        intro i
        if hik : i = k then
          subst hik; simp
        else
          have hne : i.val ≠ k.val := fun hv => hik (Fin.ext hv)
          rw [ite_eq_right_iff.mpr (fun heq => absurd heq hik)]
          if hlt : i.val < k.val then
            rw [hvzero k i hlt]; exact Int.zero_mul _
          else
            have hgt : k.val < i.val := by omega
            rw [htail i hgt i.isLt]; exact Int.mul_zero _
      rw [sum9_congr _ _ hterm]
      dsimp [sum9]
      match k with
      | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp | ⟨2, _⟩ => simp
      | ⟨3, _⟩ => simp | ⟨4, _⟩ => simp | ⟨5, _⟩ => simp
      | ⟨6, _⟩ => simp | ⟨7, _⟩ => simp | ⟨8, _⟩ => simp
    have hdot_ne : dotV k x ≠ 0 := by
      rw [hdot]
      exact Int.mul_ne_zero (Int.ne_of_gt (hvdiag k)) hxk
    have hsq_pos : 0 < dotV k x * dotV k x := by
      have hne : dotV k x * dotV k x ≠ 0 := Int.mul_ne_zero hdot_ne hdot_ne
      have hnn : 0 ≤ dotV k x * dotV k x := int_sq_nonneg (dotV k x)
      omega
    have hk_pos : 0 < wCoeff k * (dotV k x * dotV k x) := Int.mul_pos (hwpos k) hsq_pos
    have hsum_pos : 0 < cw * quadZ x := by
      rw [quad_z_eq_sum_squares x]
      exact sum9_pos_of_witness _ (term_nonneg x) k hk_pos
    exact Int.pos_of_mul_pos_right hsum_pos hcw

/-- Marginal `P*` scaled by `4` (`PA0`, `PB0`, `P00` from `phase_f_gw1_certificates.json`). -/
def fourPA0 (x : Fin 4) : Int :=
  let _ := x
  3

def fourPB0 (y : Fin 4) : Int :=
  let _ := y
  1

def fourP00 (x y : Fin 4) : Int :=
  match x.val, y.val with
  | 1, 3 => 0
  | 2, 2 => 0
  | 3, 1 => 0
  | _, _ => 1

/-- Exact negative trace `4 * tr(Z_int * G_1(P*)) = -72 < 0` (i.e. `tr = -18 < 0`) (**0 axioms**). -/
def fourTraceZG1 : Int :=
  4 * zInt 0 0 +
  Fin.foldl 4 (fun acc x =>
    let ix : Fin 9 := ⟨1 + x.val, by omega⟩
    acc + fourPA0 x * (2 * zInt 0 ix + zInt ix ix)) 0 +
  Fin.foldl 4 (fun acc y =>
    let iy : Fin 9 := ⟨5 + y.val, by omega⟩
    acc + fourPB0 y * (2 * zInt 0 iy + zInt iy iy)) 0 +
  Fin.foldl 4 (fun acc x =>
    acc + Fin.foldl 4 (fun a2 y =>
      let ix : Fin 9 := ⟨1 + x.val, by omega⟩
      let iy : Fin 9 := ⟨5 + y.val, by omega⟩
      a2 + 2 * fourP00 x y * zInt ix iy) 0) 0

theorem theorem_g1_1_negative_trace :
    fourTraceZG1 = -72 ∧ fourTraceZG1 < 0 := by
  decide

/-! ### 4. Phase H Task H5: Directed Underdetermination Over Undirected Hypergraph `K_3` (**0 axioms**) -/

def g1Cycle3 (u v : Fin 3) : Bool :=
  decide (((u.val + 1) % 3) = v.val)

def g2Acyclic3 (u v : Fin 3) : Bool :=
  decide (u.val < v.val)

/-- Both `G1` and `G2` induce the exact same undirected complete graph `K_3` (`u ≠ v`),
    yet NO bijection `π : Fin 3 → Fin 3` maps `G1` onto `G2`. -/
theorem theorem_h5_1_directed_underdetermination :
    (∀ u v : Fin 3, (g1Cycle3 u v || g1Cycle3 v u) = decide (u ≠ v)) ∧
    (∀ u v : Fin 3, (g2Acyclic3 u v || g2Acyclic3 v u) = decide (u ≠ v)) ∧
    (∀ a b c : Fin 3,
      let f : Fin 3 → Fin 3 := fun i => match i.val with | 0 => a | 1 => b | _ => c
      (∀ u v : Fin 3, f u = f v → u = v) →
      ¬ ∀ u v : Fin 3, g1Cycle3 u v = g2Acyclic3 (f u) (f v)) := by
  decide

end GRF.BellAndGhostworldAudit
