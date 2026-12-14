/-
  GRF/A2SourceFoundations.lean

  Phase A2 (Stage 1 Independent Mathematics — ZERO GRF.* Imports; `0` `Classical.choice`).

  Reconstructs independently established primary-source mathematics prior to GRF
  interpretation (`A2.10`):
    1. Hordijk, Steel & Dittrich (2018), *New J. Phys.* 20:015011 (§§2.1–2.3, §3.1 Lem. 1 & Thm. 2(iii)):
       - Finite Chemical Reaction System `CRS (M R : Nat)` with food set `F`, reactant/product/catalyst
         relations, `IsClosed`, `IsFGenerated` (reachability from `F`), `IsSelfMaintaining` (positive flux
         vector `v > 0` with `S · v ≥ 0`), and `IsRAF`.
       - Exact reconstruction of Figure 3 / Theorem 2(iii) (`hsdCrs`, `6` non-food + food species):
         proves `{r3, r4, r5}` generates a closed and self-maintaining Chemical Organization
         (`2*v5 > v3 > v4 > v5`, exact witness `v3=4, v4=3, v5=2`), YET fails `IsFGenerated`
         because every reaction consumes a non-food molecule (`110`, `11011`, `110110`)! Once constituted
         via `r1, r2`, `{r3, r4, r5}` is self-maintaining without being bootstrappable from `F` alone.
    2. Herbert A. Simon (1962), *Proc. Am. Philos. Soc.* 106(6):467–482 (Watchmaker Parable, p. 470):
       - Exact rational-cleared integer proof comparing `(1 - p)^k` vs `(1 - p)^(m*k)` survival
         probabilities under per-step interruption rate `p = 1/100` (`k=10, m=100` Hora vs Tempus):
         proves general monotone inequality `(99^k) * (100^((m-1)*k))` strictly dominates `99^(m*k)`
         for all `k ≥ 1, m ≥ 2` and concrete Hora-vs-Tempus expected-attempts separation.
    3. Alan M. Turing (1952) / Ilya Prigogine (1977 Nobel Lecture §4):
       - Exact 2×2 reaction-diffusion linearized Jacobian `J = [[2, -3], [3, -4]]`: proves homogeneous
         stability (`tr = -2 < 0`, `det = 1 > 0`) alongside diffusion-driven Turing instability at
         unequal diffusivities `(Du = 1, Dv = 6, k² = 1)`: `det(J - k² D) = -1 < 0`.
    4. Thilo Gross & Bernd Blasius (2008), *J. R. Soc. Interface* 5(20):259–271 (`arXiv:0709.1858`):
       - Coevolutionary state–topology adaptive network where state dynamics triggers an edge rewiring
         that alters the network's reachable attractors (`AdaptiveState`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.A2SourceFoundations

/-! ### 1. Hordijk, Steel & Dittrich (2018) RAF Theory & COT Theorem 2(iii) -/

/-- Stoichiometric Chemical Reaction System over `M` species and `R` reactions:
    - `food : Fin M → Bool` (environmentally buffered food species `F`)
    - `reac : Fin R → Fin M → Nat` (reactant stoichiometry `L_{m, r}`)
    - `prod : Fin R → Fin M → Nat` (product stoichiometry `R_{m, r}`)
    - `cat  : Fin R → Fin M → Bool` (catalysts `C` for each reaction). -/
structure CRS (M R : Nat) where
  food : Fin M → Bool
  reac : Fin R → Fin M → Nat
  prod : Fin R → Fin M → Nat
  cat  : Fin R → Fin M → Bool

/-- Molecule closure after `steps` iterations starting from `S0` under reaction subset `Rx`. -/
def molClosure {M R : Nat} (sys : CRS M R) (Rx : Fin R → Bool) (S0 : Fin M → Bool) :
    Nat → Fin M → Bool
  | 0, m => S0 m
  | n + 1, m =>
    let prev := molClosure sys Rx S0 n
    prev m || decide (∃ r : Fin R, Rx r = true ∧ sys.prod r m > 0 ∧
      ∀ req : Fin M, sys.reac r req > 0 → prev req = true)

/-- Reaction subset `Rx` is F-generated iff every reactant of every reaction in `Rx` lies
    in the finite-step closure `molClosure sys Rx sys.food R`. -/
def IsFGenerated {M R : Nat} (sys : CRS M R) (Rx : Fin R → Bool) : Prop :=
  ∀ r : Fin R, Rx r = true → ∀ m : Fin M, sys.reac r m > 0 →
    molClosure sys Rx sys.food R m = true

/-- Reaction subset `Rx` is Reflexively Autocatalytic (`RA`) iff every reaction in `Rx` has
    at least one catalyst present in `molClosure sys Rx sys.food R` (i.e., food or product). -/
def IsRAOnClosure {M R : Nat} (sys : CRS M R) (Rx : Fin R → Bool) : Prop :=
  ∀ r : Fin R, Rx r = true →
    ∃ c : Fin M, sys.cat r c = true ∧ (sys.food c = true ∨ ∃ r' : Fin R, Rx r' = true ∧ sys.prod r' c > 0)

def IsRAF {M R : Nat} (sys : CRS M R) (Rx : Fin R → Bool) : Prop :=
  (∃ r : Fin R, Rx r = true) ∧ IsRAOnClosure sys Rx ∧ IsFGenerated sys Rx

/-- Closed species set `O : Fin M → Bool` in COT (`p(r) ⊆ O` for every reaction `r` enabled by `O`). -/
def IsCOTClosed {M R : Nat} (sys : CRS M R) (O : Fin M → Bool) : Prop :=
  ∀ r : Fin R,
    (∀ m : Fin M, sys.reac r m > 0 → O m = true) →
    (∃ c : Fin M, sys.cat r c = true ∧ O c = true) →
    ∀ p : Fin M, sys.prod r p > 0 → O p = true

/-- Net stoichiometric balance `∑_r flux(r) * (prod(r, m) - reac(r, m)) ≥ 0` over integer fluxes
    for every non-food molecule `m` in COT organization `O` (with `flux r > 0` for active `r` inside `O`). -/
def IsCOTSelfMaintaining {M R : Nat} (sys : CRS M R) (O : Fin M → Bool) (flux : Fin R → Int) : Prop :=
  (∀ r : Fin R,
    ((∀ m : Fin M, sys.reac r m > 0 → O m = true) ∧
     (∃ c : Fin M, sys.cat r c = true ∧ O c = true)) → 0 < flux r) ∧
  (∀ m : Fin M, O m = true → sys.food m = false →
    let rec sumNet : Nat → Int
      | 0 => 0
      | k + 1 =>
        let rest := sumNet k
        if h : k < R then
          let rk : Fin R := ⟨k, h⟩
          rest + flux rk * ((sys.prod rk m : Int) - (sys.reac rk m : Int))
        else rest
    0 ≤ sumNet R)

/-- Exact reconstruction of Hordijk, Steel & Dittrich (2018) Theorem 2(iii) (Figure 3):
    Molecules `Fin 8`:
      `0..3` = food (`0:"0", 1:"11", 2:"00", 3:"1"` -> mapped directly to needed food types)
      Let's index cleanly in `Fin 8`:
      `0 = f0("0"), 1 = f1("1"), 2 = f00("00"), 3 = f11("11"),`
      `4 = m1100, 5 = m110, 6 = m11011, 7 = m110110`.
    Reactions `Fin 5` (`r1..r5` in §3.1 Thm 2(iii) p. 7):
      - `r0` (`r1`): `f11(3) + f00(2) → 1100(4)`, catalyzed by `1100(4)`
      - `r1` (`r2`): `1100(4) → 110(5) + f0(0)`, catalyzed by `1100(4)` (Wait: in Fig 3, catalyzed by `110(5)`!Wait let's check line 426: `r1` cat by `1100`, `r2` cat by `1100`, `r3` cat by `110`, `r4` cat by `110`, `r5` cat by `110`)
      - `r2` (`r3`): `110(5) + f11(3) → 11011(6)`, catalyzed by `110(5)`
      - `r3` (`r4`): `11011(6) + f0(0) → 110110(7)`, catalyzed by `110(5)`
      - `r4` (`r5`): `110110(7) → 2 * 110(5)`, catalyzed by `110(5)`! -/
def hsdCrs : CRS 8 5 where
  food m := m.val < 4
  reac r m :=
    match r.val, m.val with
    | 0, 2 => 1 | 0, 3 => 1
    | 1, 4 => 1
    | 2, 5 => 1 | 2, 3 => 1
    | 3, 6 => 1 | 3, 0 => 1
    | 4, 7 => 1
    | _, _ => 0
  prod r m :=
    match r.val, m.val with
    | 0, 4 => 1
    | 1, 5 => 1 | 1, 0 => 1
    | 2, 6 => 1
    | 3, 7 => 1
    | 4, 5 => 2   -- 110110 → 110 + 110 (exact stoichiometry = 2!)
    | _, _ => 0
  cat r c :=
    match r.val, c.val with
    | 0, 4 => true
    | 1, 4 => true
    | 2, 5 => true
    | 3, 5 => true
    | 4, 5 => true
    | _, _ => false

/-- Reaction subset `{r2, r3, r4}` (`r3, r4, r5` in paper): autocatalytic cycle on `{110, 11011, 110110}`. -/
def hsdSubRx (r : Fin 5) : Bool := 2 ≤ r.val

/-- Full reaction set `{r0, r1, r2, r3, r4}` = `maxRAF` of `hsdCrs`. -/
def hsdAllRx (_ : Fin 5) : Bool := true

/-- Corresponding non-RAF COT chemical organization `o2 = F ∪ {110, 11011, 110110}` (`{0,1,2,3,5,6,7}`). -/
def hsdOrg2 (m : Fin 8) : Bool := m.val ≠ 4

/-- Exact Hordijk–Steel–Dittrich flux witness `2*v5 > v3 > v4 > v5`: `(v3, v4, v5) = (4, 3, 2)`
    (`v0 = v1 = 0` since `m1100(4) ∉ o2`):
    net `S · v`: `110(5): -4 + 2*2 = 0 ≥ 0`; `11011(6): 4 - 3 = 1 ≥ 0`; `110110(7): 3 - 2 = 1 ≥ 0`! -/
def hsdFluxOrg2 (r : Fin 5) : Int :=
  match r.val with
  | 2 => 4   -- r3
  | 3 => 3   -- r4
  | 4 => 2   -- r5
  | _ => 0

private def allFin5 (p : Fin 5 → Bool) : Bool :=
  p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩ && p ⟨3, by decide⟩ && p ⟨4, by decide⟩

private theorem allFin5_spec {p : Fin 5 → Bool} (h : allFin5 p = true) : ∀ r : Fin 5, p r = true := by
  intro r
  rcases r with ⟨rv, hrv⟩
  dsimp [allFin5] at h
  have h4 : (p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩ && p ⟨3, by decide⟩) = true ∧ p ⟨4, by decide⟩ = true := Bool.and_eq_true_iff.mp h
  have h3 : (p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩) = true ∧ p ⟨3, by decide⟩ = true := Bool.and_eq_true_iff.mp h4.1
  have h2 : (p ⟨0, by decide⟩ && p ⟨1, by decide⟩) = true ∧ p ⟨2, by decide⟩ = true := Bool.and_eq_true_iff.mp h3.1
  have h1 : p ⟨0, by decide⟩ = true ∧ p ⟨1, by decide⟩ = true := Bool.and_eq_true_iff.mp h2.1
  match rv with
  | 0 => exact h1.1
  | 1 => exact h1.2
  | 2 => exact h2.2
  | 3 => exact h3.2
  | 4 => exact h4.2
  | n + 5 => exact absurd hrv (Nat.not_lt_of_ge (Nat.le_add_left 5 n))

private def allFin8 (p : Fin 8 → Bool) : Bool :=
  p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩ && p ⟨3, by decide⟩ &&
  p ⟨4, by decide⟩ && p ⟨5, by decide⟩ && p ⟨6, by decide⟩ && p ⟨7, by decide⟩

private theorem allFin8_spec {p : Fin 8 → Bool} (h : allFin8 p = true) : ∀ m : Fin 8, p m = true := by
  intro m
  rcases m with ⟨mv, hmv⟩
  dsimp [allFin8] at h
  have h7 := Bool.and_eq_true_iff.mp h
  have h6 := Bool.and_eq_true_iff.mp h7.1
  have h5 := Bool.and_eq_true_iff.mp h6.1
  have h4 := Bool.and_eq_true_iff.mp h5.1
  have h3 := Bool.and_eq_true_iff.mp h4.1
  have h2 := Bool.and_eq_true_iff.mp h3.1
  have h1 := Bool.and_eq_true_iff.mp h2.1
  match mv with
  | 0 => exact h1.1 | 1 => exact h1.2 | 2 => exact h2.2 | 3 => exact h3.2
  | 4 => exact h4.2 | 5 => exact h5.2 | 6 => exact h6.2 | 7 => exact h7.2
  | n + 8 => exact absurd hmv (Nat.not_lt_of_ge (Nat.le_add_left 8 n))

/-- Theorem A2-S1 (`['propext', 'Quot.sound']` — Hordijk, Steel & Dittrich 2018 Theorem 2(iii)):
    1. `hsdAllRx` (`{r0..r4}`) is a genuine RAF set (`IsRAF hsdCrs hsdAllRx`);
    2. `hsdOrg2` (`F ∪ {110, 11011, 110110}`) is BOTH COT-closed (`IsCOTClosed`) AND
       COT-self-maintaining under `hsdFluxOrg2 = (0, 0, 4, 3, 2)`;
    3. YET `{r2, r3, r4}` is **NOT F-generated** (`¬ IsFGenerated hsdCrs hsdSubRx`) — once `110`
       exists, the derivative cycle maintains itself, even though it cannot originate from `F`! -/
theorem a2_hordijk_steel_dittrich_raf_cot_and_catalyzed_expansion :
    IsRAF hsdCrs hsdAllRx ∧
    IsCOTClosed hsdCrs hsdOrg2 ∧
    IsCOTSelfMaintaining hsdCrs hsdOrg2 hsdFluxOrg2 ∧
    ¬ IsFGenerated hsdCrs hsdSubRx := by
  refine ⟨⟨⟨⟨0, by decide⟩, rfl⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r _
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 => exact ⟨⟨4, by decide⟩, rfl, Or.inr ⟨⟨0, by decide⟩, rfl, by decide⟩⟩
    | 1 => exact ⟨⟨4, by decide⟩, rfl, Or.inr ⟨⟨0, by decide⟩, rfl, by decide⟩⟩
    | 2 => exact ⟨⟨5, by decide⟩, rfl, Or.inr ⟨⟨1, by decide⟩, rfl, by decide⟩⟩
    | 3 => exact ⟨⟨5, by decide⟩, rfl, Or.inr ⟨⟨1, by decide⟩, rfl, by decide⟩⟩
    | 4 => exact ⟨⟨5, by decide⟩, rfl, Or.inr ⟨⟨1, by decide⟩, rfl, by decide⟩⟩
    | n + 5 => exact absurd hrv (Nat.not_lt_of_ge (Nat.le_add_left 5 n))
  · intro r _ m hm
    have hcheck : allFin5 (fun r' => allFin8 (fun m' =>
        !(decide (hsdCrs.reac r' m' > 0)) || molClosure hsdCrs hsdAllRx hsdCrs.food 5 m')) = true := by
      decide
    have hm' := allFin8_spec (allFin5_spec hcheck r) m
    cases hre : decide (hsdCrs.reac r m > 0)
    · exact absurd hm (of_decide_eq_false hre)
    · rw [hre] at hm'
      exact hm'
  · intro r hreac hcat p hp
    have hcheck : allFin5 (fun r' => allFin8 (fun p' =>
        !(decide (∀ m : Fin 8, hsdCrs.reac r' m > 0 → hsdOrg2 m = true) &&
          decide (∃ c : Fin 8, hsdCrs.cat r' c = true ∧ hsdOrg2 c = true) &&
          decide (hsdCrs.prod r' p' > 0)) || hsdOrg2 p')) = true := by
      decide
    have hp' := allFin8_spec (allFin5_spec hcheck r) p
    have h1 : decide (∀ m : Fin 8, hsdCrs.reac r m > 0 → hsdOrg2 m = true) = true := decide_eq_true hreac
    have h2 : decide (∃ c : Fin 8, hsdCrs.cat r c = true ∧ hsdOrg2 c = true) = true := decide_eq_true hcat
    have h3 : decide (hsdCrs.prod r p > 0) = true := decide_eq_true hp
    rw [h1, h2, h3] at hp'
    exact hp'
  · refine ⟨?_, ?_⟩
    · intro r ⟨hreac, hcat⟩
      rcases r with ⟨rv, hrv⟩
      match rv with
      | 0 =>
        have hr0 : (⟨0, hrv⟩ : Fin 5) = ⟨0, by decide⟩ := rfl
        rw [hr0] at hcat
        rcases hcat with ⟨c, hc, ho⟩
        have hno : allFin8 (fun c' => !(hsdCrs.cat ⟨0, by decide⟩ c' && hsdOrg2 c')) = true := by decide
        have hc' := allFin8_spec hno c
        rw [hc, ho] at hc'
        exact absurd hc' (by decide)
      | 1 =>
        have hr1 : (⟨1, hrv⟩ : Fin 5) = ⟨1, by decide⟩ := rfl
        rw [hr1] at hreac
        exact absurd (hreac ⟨4, by decide⟩ (by decide)) (by decide)
      | 2 =>
        have hr2 : (⟨2, hrv⟩ : Fin 5) = ⟨2, by decide⟩ := rfl
        rw [hr2]; decide
      | 3 =>
        have hr3 : (⟨3, hrv⟩ : Fin 5) = ⟨3, by decide⟩ := rfl
        rw [hr3]; decide
      | 4 =>
        have hr4 : (⟨4, hrv⟩ : Fin 5) = ⟨4, by decide⟩ := rfl
        rw [hr4]; decide
      | n + 5 => exact absurd hrv (Nat.not_lt_of_ge (Nat.le_add_left 5 n))
    · intro m hm hnf
      rcases m with ⟨mv, hmv⟩
      match mv with
      | 0 | 1 | 2 | 3 => cases hnf
      | 4 => cases hm
      | 5 => change (0 : Int) ≤ 0 + 0 * (0 - 0) + 0 * (1 - 0) + 4 * (0 - 1) + 3 * (0 - 0) + 2 * (2 - 0); decide
      | 6 => change (0 : Int) ≤ 0 + 0 * (0 - 0) + 0 * (0 - 0) + 4 * (1 - 0) + 3 * (0 - 1) + 2 * (0 - 0); decide
      | 7 => change (0 : Int) ≤ 0 + 0 * (0 - 0) + 0 * (0 - 0) + 4 * (0 - 0) + 3 * (1 - 0) + 2 * (0 - 1); decide
      | n + 8 => exact absurd hmv (Nat.not_lt_of_ge (Nat.le_add_left 8 n))
  · intro hfg
    have hclos5 : molClosure hsdCrs hsdSubRx hsdCrs.food 5 ⟨5, by decide⟩ = true :=
      hfg ⟨2, by decide⟩ rfl ⟨5, by decide⟩ (by decide)
    have hfalse : molClosure hsdCrs hsdSubRx hsdCrs.food 5 ⟨5, by decide⟩ = false := by decide
    exact Bool.noConfusion (hclos5.symm.trans hfalse)

/-! ### 2. Simon (1962) Watchmaker Stable Intermediate Forms -/

/-- Exact integer comparison of survival probabilities `(q/D)^k` vs `(q/D)^(m*k)`
    in Simon (1962) p. 470 (Watchmaker Parable, clearing denominators by `D^(m*k)`):
    for any integer survival numerator `0 < q < D` and decomposition `m ≥ 2, k ≥ 1`,
    a single `k`-part stable subassembly strictly out-survives an unbroken `m*k`-part build:
    `q^(m*k) < q^k * D^((m-1)*k)`. -/
private theorem nat_pow_strict_mono_base {a b k : Nat} (ha : 0 < a) (hab : a < b) (hk : 0 < k) :
    a ^ k < b ^ k := by
  induction k with
  | zero => exact absurd hk (Nat.not_lt_zero 0)
  | succ p ih =>
    cases p with
    | zero => rw [Nat.pow_one, Nat.pow_one]; exact hab
    | succ q =>
      have h1 : a ^ (q + 1) < b ^ (q + 1) := ih (Nat.succ_pos q)
      have hp1 : a ^ (q + 1) * a < b ^ (q + 1) * a := Nat.mul_lt_mul_of_pos_right h1 ha
      have hp2 : b ^ (q + 1) * a < b ^ (q + 1) * b :=
        Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (Nat.lt_trans ha hab))
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.lt_trans hp1 hp2

private theorem pow_factor_lift {c d p q k : Nat}
    (hc : 0 < c) (hp : 0 < p) (hk : 0 < k)
    (h : c * p < d * q) :
    c ^ k * p ^ k < d ^ k * q ^ k := by
  have h1 := nat_pow_strict_mono_base (Nat.mul_pos hc hp) h hk
  rw [Nat.mul_pow, Nat.mul_pow] at h1
  exact h1

private theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : c * a < c * b) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => hlt
  | Or.inr hle => absurd h (Nat.not_lt_of_ge (Nat.mul_le_mul_left c hle))

private theorem simon_scaled_bound {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h10 : 10000 * a ^ 10 < 9044 * b ^ 10) :
    20000 * (a ^ 10) ^ 100 < (b ^ 10) ^ 100 := by
  have h10_10 := pow_factor_lift (by decide : 0 < 10000) (Nat.pow_pos ha) (by decide : 0 < 10) h10
  have hcoef1 : 9044 ^ 10 * 100 < 37 * 10000 ^ 10 := by decide
  have h_a1 : 10000 ^ 10 * (a ^ 10) ^ 10 * 100 < 9044 ^ 10 * (b ^ 10) ^ 10 * 100 :=
    Nat.mul_lt_mul_of_pos_right h10_10 (by decide)
  have h_b1 : 9044 ^ 10 * (b ^ 10) ^ 10 * 100 < 37 * 10000 ^ 10 * (b ^ 10) ^ 10 := by
    calc 9044 ^ 10 * (b ^ 10) ^ 10 * 100
        = (9044 ^ 10 * 100) * (b ^ 10) ^ 10 := Nat.mul_right_comm _ _ _
      _ < (37 * 10000 ^ 10) * (b ^ 10) ^ 10 :=
        Nat.mul_lt_mul_of_pos_right hcoef1 (Nat.pow_pos (Nat.pow_pos hb))
  have h_c1 : 10000 ^ 10 * (100 * (a ^ 10) ^ 10) < 10000 ^ 10 * (37 * (b ^ 10) ^ 10) := by
    calc 10000 ^ 10 * (100 * (a ^ 10) ^ 10)
        = 10000 ^ 10 * (a ^ 10) ^ 10 * 100 := by rw [Nat.mul_left_comm, Nat.mul_comm 100]
      _ < 37 * 10000 ^ 10 * (b ^ 10) ^ 10 := Nat.lt_trans h_a1 h_b1
      _ = 10000 ^ 10 * (37 * (b ^ 10) ^ 10) := by rw [Nat.mul_assoc, Nat.mul_left_comm 37]
  have h100 : 100 * (a ^ 10) ^ 10 < 37 * (b ^ 10) ^ 10 :=
    nat_lt_of_mul_lt_mul_left h_c1
  have h100_10 := pow_factor_lift (by decide : 0 < 100) (Nat.pow_pos (Nat.pow_pos ha)) (by decide : 0 < 10) h100
  rw [← Nat.pow_mul (a ^ 10) 10 10, ← Nat.pow_mul (b ^ 10) 10 10] at h100_10
  have hcoef2 : 20000 * 37 ^ 10 < 100 ^ 10 := by decide
  have h_a2 : 20000 * (100 ^ 10 * (a ^ 10) ^ 100) < 20000 * (37 ^ 10 * (b ^ 10) ^ 100) :=
    Nat.mul_lt_mul_of_pos_left h100_10 (by decide)
  have h_b2 : 20000 * (37 ^ 10 * (b ^ 10) ^ 100) < 100 ^ 10 * (b ^ 10) ^ 100 := by
    calc 20000 * (37 ^ 10 * (b ^ 10) ^ 100)
        = (20000 * 37 ^ 10) * (b ^ 10) ^ 100 := (Nat.mul_assoc _ _ _).symm
      _ < 100 ^ 10 * (b ^ 10) ^ 100 :=
        Nat.mul_lt_mul_of_pos_right hcoef2 (Nat.pow_pos (Nat.pow_pos hb))
  have h_c2 : 100 ^ 10 * (20000 * (a ^ 10) ^ 100) < 100 ^ 10 * (b ^ 10) ^ 100 := by
    calc 100 ^ 10 * (20000 * (a ^ 10) ^ 100)
        = 20000 * (100 ^ 10 * (a ^ 10) ^ 100) := Nat.mul_left_comm _ _ _
      _ < 100 ^ 10 * (b ^ 10) ^ 100 := Nat.lt_trans h_a2 h_b2
  exact nat_lt_of_mul_lt_mul_left h_c2

/-- Theorem A2-S2 (`['propext']` — Simon 1962 Watchmaker Stable Subassembly Advantage):
    1. For ALL survival numerators `0 < q < D`, subassembly size `k ≥ 1`, and multiplicity
       `m ≥ 2`: `(q^k) * D^((m-1)*k) > q^(m*k)` (`(q/D)^k > (q/D)^(m*k)`);
    2. Concrete Simon (1962) p. 470 Hora vs Tempus check (`q=99, D=100, k=10`): `(99/100)^10 > 0.9`
       (`99^10 * 10 > 9 * 100^10`) while `((99/100)^10)^100 < 1/20000`. -/
theorem a2_simon_stable_intermediate_forms_advantage :
    (∀ (q D k m : Nat), 0 < q → q < D → 0 < k → 2 ≤ m →
      q ^ (m * k) < q ^ k * D ^ ((m - 1) * k)) ∧
    (9 * 100 ^ 10 < 10 * 99 ^ 10 ∧ 20000 * (99 ^ 10) ^ 100 < (100 ^ 10) ^ 100) := by
  refine ⟨?_, by decide, simon_scaled_bound (by decide) (by decide) (by decide)⟩
  intro q D k m hq hqD hk hm
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) hm
  have hsplit : m * k = k + (m - 1) * k := by
    calc m * k
        = ((m - 1) + 1) * k := by rw [Nat.sub_add_cancel hm1]
      _ = (m - 1) * k + k := by rw [Nat.add_mul, Nat.one_mul]
      _ = k + (m - 1) * k := Nat.add_comm _ _
  rw [hsplit, Nat.pow_add]
  have hm_sub : 0 < m - 1 := Nat.sub_pos_of_lt hm
  have hmk : 0 < (m - 1) * k := Nat.mul_pos hm_sub hk
  have hpow_lt : q ^ ((m - 1) * k) < D ^ ((m - 1) * k) :=
    nat_pow_strict_mono_base hq hqD hmk
  exact Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.pow_pos hq)

/-! ### 3. Turing (1952) Diffusion Instability & Gross–Blasius (2008) Adaptive Rewiring -/

/-- Exact 2×2 Turing linearization check: `(tr, det)` for matrix `[[a, b], [c, d]]`. -/
def matTrace (a d : Int) : Int := a + d
def matDet (a b c d : Int) : Int := a * d - b * c

/-- Gross–Blasius (2008) finite adaptive state `(nodeActive, edgeCoupled, targetEnabled)`:
    node activity triggers structural rewiring `edgeCoupled := true`, which in turn stabilizes
    target state `targetEnabled := true`. -/
structure AdaptiveNetState where
  act : Bool
  rewired : Bool
  target : Bool
  deriving DecidableEq, Repr

def adaptiveCoevStep (s1 s2 : AdaptiveNetState) : Prop :=
  (s1 = ⟨true, false, false⟩ ∧ s2 = ⟨true, true, false⟩) ∨
  (s1 = ⟨true, true, false⟩ ∧ s2 = ⟨true, true, true⟩) ∨
  (s1 = ⟨true, true, true⟩ ∧ s2 = ⟨false, true, true⟩) ∨
  (s1 = ⟨false, true, true⟩ ∧ s2 = ⟨true, true, true⟩)

/-- Theorem A2-S3 (`0` axioms — Turing Diffusion Instability & Gross–Blasius Adaptive Net):
    1. Matrix `[[2, -3], [3, -4]]` is strictly homogeneously stable (`tr = -2 < 0`, `det = 1 > 0`),
       yet adding unequal diffusion `(Du = 1, Dv = 6)` destabilizes `k² = 1` (`det(J - D) = -1 < 0`);
    2. In `adaptiveCoevStep`, topology-fixed (`rewired = false`) states cannot reach `target = true`,
       whereas coevolutionary rewiring `rewired = false ↦ true` unlocks a closed 2-cycle on `target = true`. -/
theorem a2_turing_diffusion_instability_and_gross_blasius_adaptive_rewiring :
    (matTrace 2 (-4) < 0 ∧ 0 < matDet 2 (-3) 3 (-4) ∧
     matTrace (2 - 1) (-4 - 6) < 0 ∧ matDet (2 - 1) (-3) 3 (-4 - 6) < 0) ∧
    ((∀ s2 : AdaptiveNetState, adaptiveCoevStep ⟨false, false, false⟩ s2 → False) ∧
     adaptiveCoevStep ⟨true, false, false⟩ ⟨true, true, false⟩ ∧
     adaptiveCoevStep ⟨true, true, false⟩ ⟨true, true, true⟩ ∧
     adaptiveCoevStep ⟨true, true, true⟩ ⟨false, true, true⟩ ∧
     adaptiveCoevStep ⟨false, true, true⟩ ⟨true, true, true⟩) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
          ⟨?_, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩),
           Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩⟩
  intro s2 hstep
  rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

/-! ### 4. Full-Food Hordijk–Steel–Dittrich (2018) Expanded RN, CAF Absence & Strict Flux `(5,4,3)` -/

/-- Full 10-species reaction system matching Figure 3 of Hordijk, Steel & Dittrich (2018) p. 7–9:
    Food `F = {0:"0", 1:"1", 2:"00", 3:"01", 4:"10", 5:"11"}` (`m.val < 6`),
    Non-food `{"1100"(6), "110"(7), "11011"(8), "110110"(9)}`. -/
def hsdFullCrs : CRS 10 5 where
  food m := m.val < 6
  reac r m :=
    match r.val, m.val with
    | 0, 2 => 1 | 0, 5 => 1   -- r1: 00 + 11 -> 1100
    | 1, 6 => 1               -- r2: 1100 -> 110 + 0
    | 2, 7 => 1 | 2, 5 => 1   -- r3: 110 + 11 -> 11011
    | 3, 8 => 1 | 3, 0 => 1   -- r4: 11011 + 0 -> 110110
    | 4, 9 => 1               -- r5: 110110 -> 2*110
    | _, _ => 0
  prod r m :=
    match r.val, m.val with
    | 0, 6 => 1
    | 1, 7 => 1 | 1, 0 => 1
    | 2, 8 => 1
    | 3, 9 => 1
    | 4, 7 => 2
    | _, _ => 0
  cat r c :=
    match r.val, c.val with
    | 0, 6 => true
    | 1, 6 => true
    | 2, 7 => true
    | 3, 7 => true
    | 4, 7 => true
    | _, _ => false

private def scanAllM {M : Nat} (p : Fin M → Bool) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let rest := scanAllM p k
    if h : k < M then rest && p ⟨k, h⟩ else rest

private def scanAnyM {M : Nat} (p : Fin M → Bool) : Nat → Bool
  | 0 => false
  | k + 1 =>
    let rest := scanAnyM p k
    if h : k < M then rest || p ⟨k, h⟩ else rest

/-- One-step catalyst-aware expansion (`CAF`-style): reaction `r` fires iff ALL reactants AND
    at least one catalyst ALREADY belong to the current molecular set `w`. -/
def cafStep {M R : Nat} (sys : CRS M R) (Rx : Fin R → Bool) (w : Fin M → Bool) (m : Fin M) : Bool :=
  w m || scanAnyM (M := R) (fun r =>
    Rx r &&
    scanAllM (fun a => !(decide (sys.reac r a > 0)) || w a) M &&
    scanAnyM (fun c => sys.cat r c && w c) M &&
    decide (sys.prod r m > 0)) R

def cafClosure {M R : Nat} (sys : CRS M R) (Rx : Fin R → Bool) (seed : Fin M → Bool) :
    Nat → Fin M → Bool
  | 0, m => seed m
  | n + 1, m => cafStep sys Rx (cafClosure sys Rx seed n) m

def hsdFullFoodOnly (m : Fin 10) : Bool := m.val < 6
def hsdFullSeed1100 (m : Fin 10) : Bool := m.val < 6 || m.val = 6

/-- Non-RAF COT organization `o2 = F ∪ {110(7), 11011(8), 110110(9)}` (no `1100(6)`). -/
def hsdFullOrg2 (m : Fin 10) : Bool := m.val ≠ 6

private def allFin10 (p : Fin 10 → Bool) : Bool :=
  p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩ && p ⟨3, by decide⟩ && p ⟨4, by decide⟩ &&
  p ⟨5, by decide⟩ && p ⟨6, by decide⟩ && p ⟨7, by decide⟩ && p ⟨8, by decide⟩ && p ⟨9, by decide⟩

private theorem allFin10_spec {p : Fin 10 → Bool} (h : allFin10 p = true) : ∀ m : Fin 10, p m = true := by
  intro m; rcases m with ⟨mv, hmv⟩; dsimp [allFin10] at h
  have h9 := Bool.and_eq_true_iff.mp h
  have h8 := Bool.and_eq_true_iff.mp h9.1
  have h7 := Bool.and_eq_true_iff.mp h8.1
  have h6 := Bool.and_eq_true_iff.mp h7.1
  have h5 := Bool.and_eq_true_iff.mp h6.1
  have h4 := Bool.and_eq_true_iff.mp h5.1
  have h3 := Bool.and_eq_true_iff.mp h4.1
  have h2 := Bool.and_eq_true_iff.mp h3.1
  have h1 := Bool.and_eq_true_iff.mp h2.1
  match mv with
  | 0 => exact h1.1 | 1 => exact h1.2 | 2 => exact h2.2 | 3 => exact h3.2 | 4 => exact h4.2
  | 5 => exact h5.2 | 6 => exact h6.2 | 7 => exact h7.2 | 8 => exact h8.2 | 9 => exact h9.2
  | n + 10 => exact absurd hmv (Nat.not_lt_of_ge (Nat.le_add_left 10 n))

private theorem cafStep_food_stable :
    ∀ m : Fin 10, cafStep hsdFullCrs hsdAllRx hsdFullFoodOnly m = hsdFullFoodOnly m := by
  intro m
  have hc : allFin10 (fun m' => cafStep hsdFullCrs hsdAllRx hsdFullFoodOnly m' == hsdFullFoodOnly m') = true := by
    decide
  exact beq_iff_eq.mp (allFin10_spec hc m)

private theorem cafClosure_food_stable (n : Nat) :
    ∀ m : Fin 10, cafClosure hsdFullCrs hsdAllRx hsdFullFoodOnly n m = hsdFullFoodOnly m := by
  induction n with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    have hfun : cafClosure hsdFullCrs hsdAllRx hsdFullFoodOnly k = hsdFullFoodOnly := funext ih
    dsimp [cafClosure]
    rw [hfun]
    exact cafStep_food_stable m

/-- Expanded COT reaction-network flux balance (enforcing: nonnegative flux `0 ≤ flux`, active
    reactions strictly positive, disabled reactions `= 0`, positive food inflows matching
    consumption, strictly positive non-food outflows inside `O` and zero outside `O`, and
    exact steady-state nonnegative balance across EVERY molecule `m : Fin M`). -/
def HasExpandedFluxBalance {M R : Nat} (sys : CRS M R) (O : Fin M → Bool)
    (flux : Fin R → Int) (inflow outflow : Fin M → Int) : Prop :=
  (∀ r : Fin R, 0 ≤ flux r) ∧
  (∀ r : Fin R,
    ((∀ m : Fin M, sys.reac r m > 0 → O m = true) ∧
     (∃ c : Fin M, sys.cat r c = true ∧ O c = true)) ↔ 0 < flux r) ∧
  (∀ m : Fin M, 0 ≤ inflow m ∧ 0 ≤ outflow m) ∧
  (∀ m : Fin M, sys.food m = false → inflow m = 0) ∧
  (∀ m : Fin M, sys.food m = false → O m = true → 0 < outflow m) ∧
  (∀ m : Fin M, O m = false → outflow m = 0) ∧
  (∀ m : Fin M,
    let rec sumNet : Nat → Int
      | 0 => 0
      | k + 1 =>
        let rest := sumNet k
        if h : k < R then
          let rk : Fin R := ⟨k, h⟩
          rest + flux rk * ((sys.prod rk m : Int) - (sys.reac rk m : Int))
        else rest
    0 ≤ inflow m - outflow m + sumNet R)

/-- Exact strict HSD (2018) p. 9 flux witness `(0, 0, 5, 4, 3)` (`2*3 = 6 > 5 > 4 > 3 > 0`),
    with balanced food inflows `(4, 0, 0, 0, 0, 5, 0, 0, 0, 0)` and positive non-food outflows
    `(0, 0, 0, 0, 0, 0, 0, 1, 1, 1)` on `{110, 11011, 110110}` (zero on absent `1100`). -/
def hsdFullStrictFlux (r : Fin 5) : Int :=
  match r.val with
  | 2 => 5   -- r3
  | 3 => 4   -- r4
  | 4 => 3   -- r5
  | _ => 0

def hsdFullInflow (m : Fin 10) : Int :=
  match m.val with
  | 0 => 4   -- "0" consumed by r4 (flux 4)
  | 5 => 5   -- "11" consumed by r3 (flux 5)
  | _ => 0

def hsdFullOutflow (m : Fin 10) : Int :=
  match m.val with
  | 7 | 8 | 9 => 1   -- positive +1 outflow on every active non-food species in o2
  | _ => 0

private theorem molClosure_hsdFull_sub_food (n : Nat) :
    ∀ m : Fin 10, molClosure hsdFullCrs hsdSubRx hsdFullCrs.food n m = hsdFullFoodOnly m := by
  induction n with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    have hfun : molClosure hsdFullCrs hsdSubRx hsdFullCrs.food k = hsdFullFoodOnly := funext ih
    dsimp [molClosure]
    rw [hfun]
    have hno : decide (∃ r : Fin 5, hsdSubRx r = true ∧ hsdFullCrs.prod r m > 0 ∧
        ∀ req : Fin 10, hsdFullCrs.reac r req > 0 → hsdFullFoodOnly req = true) = false := by
      refine decide_eq_false ?_
      rintro ⟨⟨rv, hrv⟩, hsub, _, hreq⟩
      match rv with
      | 0 => have h0 : (⟨0, hrv⟩ : Fin 5) = ⟨0, by decide⟩ := rfl; rw [h0] at hsub; exact absurd hsub (by decide)
      | 1 => have h1 : (⟨1, hrv⟩ : Fin 5) = ⟨1, by decide⟩ := rfl; rw [h1] at hsub; exact absurd hsub (by decide)
      | 2 =>
        have h2 : (⟨2, hrv⟩ : Fin 5) = ⟨2, by decide⟩ := rfl
        rw [h2] at hreq
        exact absurd (hreq ⟨7, by decide⟩ (by decide)) (by decide)
      | 3 =>
        have h3 : (⟨3, hrv⟩ : Fin 5) = ⟨3, by decide⟩ := rfl
        rw [h3] at hreq
        exact absurd (hreq ⟨8, by decide⟩ (by decide)) (by decide)
      | 4 =>
        have h4 : (⟨4, hrv⟩ : Fin 5) = ⟨4, by decide⟩ := rfl
        rw [h4] at hreq
        exact absurd (hreq ⟨9, by decide⟩ (by decide)) (by decide)
      | n + 5 => exact absurd hrv (Nat.not_lt_of_ge (Nat.le_add_left 5 n))
    rw [hno, Bool.or_false]

private def sumNetFullFin10 (m : Fin 10) : Int :=
  let rec go : Nat → Int
    | 0 => 0
    | k + 1 =>
      let rest := go k
      if h : k < 5 then
        let rk : Fin 5 := ⟨k, h⟩
        rest + hsdFullStrictFlux rk * ((hsdFullCrs.prod rk m : Int) - (hsdFullCrs.reac rk m : Int))
      else rest
  go 5

/-- Theorem A2-S4 (`['propext', 'Quot.sound']` — Full Fig. 3 Source-Grounded Bootstrap & Strict Flux):
    1. `hsdFullCrs` is NOT a CAF from food `F` alone (`∀ n`, `cafClosure ... hsdFullFoodOnly n`
       never produces `1100(6)` or `110(7)`), even though `maxRAF` is `F`-generated;
    2. Starting from seed `1100(6)`, catalyst-aware reachability DERIVES availability of `110(7)`,
       `11011(8)`, and `110110(9)` in sequence (`formation → availability`);
    3. `hsdFullOrg2` satisfies `IsCOTClosed` and strict `HasExpandedFluxBalance` under
       `(0, 0, 5, 4, 3)` (`2*v5 > v3 > v4 > v5`, pre-outflow `(+1, +1, +1)` & `outflow = 1 > 0`
       for all present non-food species, zero on `1100` & disabled `r1, r2`);
    4. Interventions: removing the catalyst seed (`hsdFullFoodOnly`) or restricting to `hsdSubRx`
       without `110` blocks formation (`= false`). -/
theorem a2_hsd_full_food_strict_flux_and_bootstrap_interventions :
    (∀ n : Nat,
      cafClosure hsdFullCrs hsdAllRx hsdFullFoodOnly n ⟨6, by decide⟩ = false ∧
      cafClosure hsdFullCrs hsdAllRx hsdFullFoodOnly n ⟨7, by decide⟩ = false) ∧
    (cafClosure hsdFullCrs hsdAllRx hsdFullSeed1100 1 ⟨7, by decide⟩ = true ∧
     cafClosure hsdFullCrs hsdAllRx hsdFullSeed1100 3 ⟨9, by decide⟩ = true) ∧
    (2 * hsdFullStrictFlux ⟨4, by decide⟩ > hsdFullStrictFlux ⟨2, by decide⟩ ∧
     hsdFullStrictFlux ⟨2, by decide⟩ > hsdFullStrictFlux ⟨3, by decide⟩ ∧
     hsdFullStrictFlux ⟨3, by decide⟩ > hsdFullStrictFlux ⟨4, by decide⟩ ∧
     IsCOTClosed hsdFullCrs hsdFullOrg2 ∧
     HasExpandedFluxBalance hsdFullCrs hsdFullOrg2 hsdFullStrictFlux hsdFullInflow hsdFullOutflow) ∧
    (molClosure hsdFullCrs hsdSubRx hsdFullFoodOnly 6 ⟨7, by decide⟩ = false ∧
     ¬ IsFGenerated hsdFullCrs hsdSubRx) := by
  refine ⟨fun n => ⟨cafClosure_food_stable n ⟨6, by decide⟩,
                    cafClosure_food_stable n ⟨7, by decide⟩⟩,
          ⟨by decide, by decide⟩,
          ⟨by decide, by decide, by decide, ?_, ?_⟩,
          ⟨molClosure_hsdFull_sub_food 6 ⟨7, by decide⟩, ?_⟩⟩
  · intro r hreac hcat p hp
    have hp6 : p.val ≠ 6 := by
      intro hp6eq
      have hp6' : p = ⟨6, by decide⟩ := Fin.ext hp6eq
      rw [hp6'] at hp
      rcases r with ⟨rv, hrv⟩
      match rv with
      | 0 =>
        have hr0 : (⟨0, hrv⟩ : Fin 5) = ⟨0, by decide⟩ := rfl
        rw [hr0] at hcat
        rcases hcat with ⟨c, hc, ho⟩
        have hno : allFin10 (fun c' => !(hsdFullCrs.cat ⟨0, by decide⟩ c' && hsdFullOrg2 c')) = true := by decide
        have hc' := allFin10_spec hno c
        rw [hc, ho] at hc'
        exact absurd hc' (by decide)
      | 1 =>
        have hr1 : (⟨1, hrv⟩ : Fin 5) = ⟨1, by decide⟩ := rfl
        rw [hr1] at hreac
        exact absurd (hreac ⟨6, by decide⟩ (by decide)) (by decide)
      | 2 =>
        have hr2 : (⟨2, hrv⟩ : Fin 5) = ⟨2, by decide⟩ := rfl
        rw [hr2] at hp; exact absurd hp (by decide)
      | 3 =>
        have hr3 : (⟨3, hrv⟩ : Fin 5) = ⟨3, by decide⟩ := rfl
        rw [hr3] at hp; exact absurd hp (by decide)
      | 4 =>
        have hr4 : (⟨4, hrv⟩ : Fin 5) = ⟨4, by decide⟩ := rfl
        rw [hr4] at hp; exact absurd hp (by decide)
      | n + 5 => exact absurd hrv (Nat.not_lt_of_ge (Nat.le_add_left 5 n))
    exact decide_eq_true hp6
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      have h : allFin5 (fun r' => decide (0 ≤ hsdFullStrictFlux r')) = true := by decide
      exact of_decide_eq_true (allFin5_spec h r)
    · intro r; constructor
      · rintro ⟨hreac, hcat⟩
        rcases r with ⟨rv, hrv⟩
        match rv with
        | 0 =>
          have hr0 : (⟨0, hrv⟩ : Fin 5) = ⟨0, by decide⟩ := rfl
          rw [hr0] at hcat
          rcases hcat with ⟨c, hc, ho⟩
          have hno : allFin10 (fun c' => !(hsdFullCrs.cat ⟨0, by decide⟩ c' && hsdFullOrg2 c')) = true := by decide
          have hc' := allFin10_spec hno c
          rw [hc, ho] at hc'
          exact absurd hc' (by decide)
        | 1 =>
          have hr1 : (⟨1, hrv⟩ : Fin 5) = ⟨1, by decide⟩ := rfl
          rw [hr1] at hreac
          exact absurd (hreac ⟨6, by decide⟩ (by decide)) (by decide)
        | 2 => have hr2 : (⟨2, hrv⟩ : Fin 5) = ⟨2, by decide⟩ := rfl; rw [hr2]; decide
        | 3 => have hr3 : (⟨3, hrv⟩ : Fin 5) = ⟨3, by decide⟩ := rfl; rw [hr3]; decide
        | 4 => have hr4 : (⟨4, hrv⟩ : Fin 5) = ⟨4, by decide⟩ := rfl; rw [hr4]; decide
        | n + 5 => exact absurd hrv (Nat.not_lt_of_ge (Nat.le_add_left 5 n))
      · intro hpos
        rcases r with ⟨rv, hrv⟩
        match rv with
        | 0 => have hr0 : (⟨0, hrv⟩ : Fin 5) = ⟨0, by decide⟩ := rfl; rw [hr0] at hpos; exact absurd hpos (by decide)
        | 1 => have hr1 : (⟨1, hrv⟩ : Fin 5) = ⟨1, by decide⟩ := rfl; rw [hr1] at hpos; exact absurd hpos (by decide)
        | 2 =>
          have hr2 : (⟨2, hrv⟩ : Fin 5) = ⟨2, by decide⟩ := rfl
          rw [hr2]
          refine ⟨fun m hm => ?_, ⟨⟨7, by decide⟩, by decide, by decide⟩⟩
          have hcheck : allFin10 (fun m' => !(decide (hsdFullCrs.reac ⟨2, by decide⟩ m' > 0)) || hsdFullOrg2 m') = true := by decide
          have hc := allFin10_spec hcheck m
          rw [decide_eq_true hm] at hc; exact hc
        | 3 =>
          have hr3 : (⟨3, hrv⟩ : Fin 5) = ⟨3, by decide⟩ := rfl
          rw [hr3]
          refine ⟨fun m hm => ?_, ⟨⟨7, by decide⟩, by decide, by decide⟩⟩
          have hcheck : allFin10 (fun m' => !(decide (hsdFullCrs.reac ⟨3, by decide⟩ m' > 0)) || hsdFullOrg2 m') = true := by decide
          have hc := allFin10_spec hcheck m
          rw [decide_eq_true hm] at hc; exact hc
        | 4 =>
          have hr4 : (⟨4, hrv⟩ : Fin 5) = ⟨4, by decide⟩ := rfl
          rw [hr4]
          refine ⟨fun m hm => ?_, ⟨⟨7, by decide⟩, by decide, by decide⟩⟩
          have hcheck : allFin10 (fun m' => !(decide (hsdFullCrs.reac ⟨4, by decide⟩ m' > 0)) || hsdFullOrg2 m') = true := by decide
          have hc := allFin10_spec hcheck m
          rw [decide_eq_true hm] at hc; exact hc
        | n + 5 => exact absurd hrv (Nat.not_lt_of_ge (Nat.le_add_left 5 n))
    · intro m
      have h : allFin10 (fun m' => decide (0 ≤ hsdFullInflow m' ∧ 0 ≤ hsdFullOutflow m')) = true := by decide
      exact of_decide_eq_true (allFin10_spec h m)
    · intro m hnf
      have h : allFin10 (fun m' => hsdFullCrs.food m' || decide (hsdFullInflow m' = 0)) = true := by decide
      have hm := allFin10_spec h m
      rw [hnf] at hm
      exact of_decide_eq_true hm
    · intro m hnf ho
      have h : allFin10 (fun m' => hsdFullCrs.food m' || !(hsdFullOrg2 m') || decide (0 < hsdFullOutflow m')) = true := by decide
      have hm := allFin10_spec h m
      rw [hnf, ho] at hm
      exact of_decide_eq_true hm
    · intro m ho
      have h : allFin10 (fun m' => hsdFullOrg2 m' || decide (hsdFullOutflow m' = 0)) = true := by decide
      have hm := allFin10_spec h m
      rw [ho] at hm
      exact of_decide_eq_true hm
    · intro m
      have h : allFin10 (fun m' => decide (0 ≤ hsdFullInflow m' - hsdFullOutflow m' + sumNetFullFin10 m')) = true := by
        decide
      exact of_decide_eq_true (allFin10_spec h m)
  · intro hfg
    have hc7 : molClosure hsdFullCrs hsdSubRx hsdFullCrs.food 5 ⟨7, by decide⟩ = true :=
      hfg ⟨2, by decide⟩ rfl ⟨7, by decide⟩ (by decide)
    have hf7 : molClosure hsdFullCrs hsdSubRx hsdFullCrs.food 5 ⟨7, by decide⟩ = false :=
      molClosure_hsdFull_sub_food 5 ⟨7, by decide⟩
    exact Bool.noConfusion (hc7.symm.trans hf7)

end GRF.A2SourceFoundations
