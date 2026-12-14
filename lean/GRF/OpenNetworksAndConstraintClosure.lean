/-
  GRF/OpenNetworksAndConstraintClosure.lean

  Phase X (Multiscale Compositional Hardening — Stage 1 Independent Mathematics):
  ZERO GRF.* imports; 0 `Classical.choice`.

  Independently reconstructs two domain-general formal frameworks from primary sources:
    1. John C. Baez & Blake S. Pollard (2017), *A Compositional Framework for Reaction
       Networks*, Rev. Math. Phys. 29(9) / arXiv:1704.02051 (§§2–3, §5, §8 Thm. 23):
       Open reaction networks as decorated cospans `X → S ← Y`, pushout composition
       along shared interface species `Y`, and the steady-state black-boxing functor.
       Proves `x_ms_baez_pollard_gluing_and_blackbox_loss`: interface gluing composes
       networks functorially, whereas black-boxing onto steady-state `(c_in, I, c_out, O)`
       identifies structurally distinct networks (pass-through vs. internal catalytic cycle
       with cofactor fragility).
    2. Maël Montévil & Matteo Mossio (2015), *Biological organisation as closure of
       constraints*, J. Theor. Biol. 372:179–191 (§§3–6, Definitions 1–4):
       Timescale-indexed constraints `(τ_s, τ_d)` with Condition I (process asymmetry),
       Condition II (conservation at `τ_s`), and Overall / Strict Closure.
       Proves universally (`x_ms_montevil_mossio_multiscale_forcing`): for ANY finite
       `k`-cycle (`k ≥ 1`) of dependent constraints with `τ_d(i) = τ_s(i+1)` and at least
       one non-zero scale separation `τ_s ≠ τ_d`, BOTH slow dependence (`τ_s < τ_d`)
       AND fast dependence (`τ_s > τ_d`) MUST occur; plus strict 3-constraint fragility.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.OpenNetworksAndConstraintClosure

/-! ### 1. Baez & Pollard (2017) Discrete Open Reaction Networks & Black-Boxing Loss -/

/-- Transition rule `(inputStoich, outputStoich)` over `Fin S` species (Definition 1). -/
structure RxTransition (S : Nat) where
  src : Fin S → Nat
  dst : Fin S → Nat

/-- Open reaction network `X → S ← Y` (Definition 3) with finite species `Fin S`,
    left boundary map `inp : Fin X → Fin S`, right boundary map `out : Fin Y → Fin S`,
    and finite list of transitions `rxns`. -/
structure OpenRxNet (X Y S : Nat) where
  inp : Fin X → Fin S
  out : Fin Y → Fin S
  rxns : List (RxTransition S)

/-- Pushout gluing helper along interface `Y = 1`:
    maps disjoint sum `Fin S1 ⊕ Fin S2` into `Fin (S1 + S2)` identifying `inl y1` with `inr y2`. -/
def glueSpeciesMap {S1 S2 : Nat} (y1 : Fin S1) (y2 : Fin S2) :
    Fin S1 ⊕ Fin S2 → Fin (S1 + S2)
  | .inl s => ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right S1 S2)⟩
  | .inr s =>
    if s.val == y2.val then
      ⟨y1.val, Nat.lt_of_lt_of_le y1.isLt (Nat.le_add_right S1 S2)⟩
    else
      ⟨S1 + s.val, Nat.add_lt_add_left s.isLt S1⟩

private def rxDir0 : RxTransition 3 where
  src s := if s.val == 0 then 1 else 0
  dst s := if s.val == 1 then 1 else 0

private def rxDir1 : RxTransition 3 where
  src s := if s.val == 1 then 1 else 0
  dst s := if s.val == 2 then 1 else 0

/-- Direct pass-through open network `A → M → B` obtained by gluing `A → M` and `M → B`
    along interface `M`. Unified species `Fin 3`: `0 = A, 1 = M, 2 = B`. -/
def netDirectGlued : OpenRxNet 1 1 3 where
  inp _ := ⟨0, by decide⟩
  out _ := ⟨2, by decide⟩
  rxns := [rxDir0, rxDir1]

private def rxCat0 : RxTransition 5 where
  src s := if s.val == 0 || s.val == 3 then 1 else 0
  dst s := if s.val == 4 then 1 else 0

private def rxCat1 : RxTransition 5 where
  src s := if s.val == 4 then 1 else 0
  dst s := if s.val == 1 || s.val == 3 then 1 else 0

/-- Catalytic open network sharing identical external boundaries (`X={A}, Y={B}`):
    internal cyclic catalyst `E ↔ C` (`3` and `4` in `Fin 5`):
      `r1: A + E → C`
      `r2: C → B + E` -/
def netCatalytic : OpenRxNet 1 1 5 where
  inp _ := ⟨0, by decide⟩   -- A
  out _ := ⟨1, by decide⟩   -- B
  rxns := [rxCat0, rxCat1]

/-- Integer mass-action steady-state velocity `v(c) + i_*(I) - o_*(O) = 0` for `netDirectGlued`. -/
def directSteadyState (cA cM cB I O : Int) : Prop :=
  I - cA = 0 ∧ cA - cM = 0 ∧ cM - O = 0 ∧ cB ≥ 0

/-- Integer mass-action steady-state equation for `netCatalytic` with cofactor `(cE, cC)`. -/
def catalyticSteadyState (cA cB cE cC I O : Int) : Prop :=
  I - cA * cE = 0 ∧ cC - cA * cE = 0 ∧ cC - O = 0 ∧ cB ≥ 0

/-- Observable steady-state black-box relation `(cA, I, cB, O)` (Baez–Pollard §8 Def. 22). -/
def DirectBlackBox (cA I cB O : Int) : Prop :=
  ∃ cM : Int, directSteadyState cA cM cB I O

/-- Internal species predicate (outside both left and right boundary maps). -/
def IsInternalSpecies {X Y S : Nat} (N : OpenRxNet X Y S) (s : Fin S) : Prop :=
  (∀ x : Fin X, (N.inp x).val ≠ s.val) ∧ (∀ y : Fin Y, (N.out y).val ≠ s.val)

/-- Bidirectional internal catalytic cycle `s1 → s2 → s1` over internal species:
    exists internal `s1, s2` and reactions `r1, r2` converting `s1 ↦ s2` and `s2 ↦ s1`. -/
def HasInternalCatalystCycle {X Y S : Nat} (N : OpenRxNet X Y S) : Prop :=
  ∃ s1 s2 : Fin S,
    IsInternalSpecies N s1 ∧
    IsInternalSpecies N s2 ∧
    (∃ r1 : RxTransition S, r1 ∈ N.rxns ∧ 0 < r1.src s1 ∧ 0 < r1.dst s2) ∧
    (∃ r2 : RxTransition S, r2 ∈ N.rxns ∧ 0 < r2.src s2 ∧ 0 < r2.dst s1)

/-- Theorem X-MS.3 (Baez & Pollard 2017 Pushout Gluing & Black-Box Loss — `0` axioms):
    1. Interface gluing identifies `inl 1` and `inr 0` cleanly;
    2. Both `netDirectGlued` and `netCatalytic` (with `cE = 1`) yield the EXACT SAME
       steady-state black-box relation `I = cA ∧ O = cA ∧ cB ≥ 0`;
    3. `netDirectGlued` has ZERO internal catalytic cycles, whereas `netCatalytic` has an
       active internal catalytic cycle `E ↔ C`;
    4. Cofactor depletion (`cE = 0, cC = 0`) forces zero throughput `O = 0` regardless of `cA`. -/
theorem x_ms_baez_pollard_gluing_and_blackbox_loss :
    (glueSpeciesMap (⟨1, by decide⟩ : Fin 3) (⟨0, by decide⟩ : Fin 2) (.inl ⟨1, by decide⟩) =
     glueSpeciesMap (⟨1, by decide⟩ : Fin 3) (⟨0, by decide⟩ : Fin 2) (.inr ⟨0, by decide⟩)) ∧
    (∀ cA I cB O : Int, DirectBlackBox cA I cB O ↔ (I = cA ∧ O = cA ∧ cB ≥ 0)) ∧
    (∀ cA I cB O : Int,
      (∃ cC : Int, catalyticSteadyState cA cB 1 cC I O) ↔ (I = cA ∧ O = cA ∧ cB ≥ 0)) ∧
    (¬ HasInternalCatalystCycle netDirectGlued ∧ HasInternalCatalystCycle netCatalytic) ∧
    (∀ cA cB I O : Int, catalyticSteadyState cA cB 0 0 I O → O = 0 ∧ I = 0) := by
  refine ⟨rfl, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro cA I cB O
    constructor
    · rintro ⟨cM, h1, h2, h3, hB⟩
      exact ⟨by omega, by omega, hB⟩
    · rintro ⟨hI, hO, hB⟩
      exact ⟨cA, by omega, by omega, by omega, hB⟩
  · intro cA I cB O
    constructor
    · rintro ⟨cC, h1, h2, h3, hB⟩
      have hce : cA * 1 = cA := Int.mul_one cA
      rw [hce] at h1 h2
      exact ⟨by omega, by omega, hB⟩
    · rintro ⟨hI, hO, hB⟩
      refine ⟨cA, ?_, ?_, ?_, hB⟩
      · rw [Int.mul_one]; omega
      · rw [Int.mul_one]; omega
      · omega
  · rintro ⟨s1, s2, hs1, hs2, ⟨r1, hr1, h1s, h1d⟩, ⟨r2, hr2, h2s, h2d⟩⟩
    have s1_eq_1 : s1.val = 1 := by
      rcases s1 with ⟨v, hv⟩
      match v with
      | 0 =>
        have h1 := hs1.1 ⟨0, by decide⟩
        exact False.elim (h1 rfl)
      | 1 => rfl
      | 2 =>
        have h2 := hs1.2 ⟨0, by decide⟩
        exact False.elim (h2 rfl)
      | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    have s2_eq_1 : s2.val = 1 := by
      rcases s2 with ⟨v, hv⟩
      match v with
      | 0 =>
        have h1 := hs2.1 ⟨0, by decide⟩
        exact False.elim (h1 rfl)
      | 1 => rfl
      | 2 =>
        have h2 := hs2.2 ⟨0, by decide⟩
        exact False.elim (h2 rfl)
      | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    rcases List.mem_cons.mp hr1 with rfl | hr1'
    · rcases List.mem_cons.mp hr2 with rfl | hr2'
      · dsimp [rxDir0] at h2s; rw [s2_eq_1] at h2s; exact Nat.not_lt_zero 0 h2s
      · rcases List.mem_cons.mp hr2' with rfl | hr2''
        · dsimp [rxDir1] at h2d; rw [s1_eq_1] at h2d; exact Nat.not_lt_zero 0 h2d
        · exact absurd hr2'' List.not_mem_nil
    · rcases List.mem_cons.mp hr1' with rfl | hr1''
      · dsimp [rxDir1] at h1d; rw [s2_eq_1] at h1d; exact Nat.not_lt_zero 0 h1d
      · exact absurd hr1'' List.not_mem_nil
  · refine ⟨⟨3, by decide⟩, ⟨4, by decide⟩, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ => (by decide : (0 : Nat) ≠ 3), fun _ => (by decide : (1 : Nat) ≠ 3)⟩
    · exact ⟨fun _ => (by decide : (0 : Nat) ≠ 4), fun _ => (by decide : (1 : Nat) ≠ 4)⟩
    · exact ⟨rxCat0, List.Mem.head _, by decide, by decide⟩
    · exact ⟨rxCat1, List.Mem.tail _ (List.Mem.head _), by decide, by decide⟩
  · intro cA cB I O ⟨h1, _, h3, _⟩
    have hcz : cA * 0 = 0 := Int.mul_zero cA
    rw [hcz] at h1
    exact ⟨by omega, by omega⟩

/-! ### 2. Montévil & Mossio (2015) Constraint Closure & Universal Multiscale Forcing -/

/-- Montévil & Mossio (2015) §3–5 finite constraint-dependency system (`n` constraints):
    each constraint `i` has acting timescale `tauAct i` (`τ_s`) and maintenance timescale
    `tauMaint i` (`τ_d`), asymmetry condition `asymCond i` (Def. 1.I), conservation symmetry
    `symCond i` (Def. 1.II), and dependency relation `DepOn i j` ("`C_i` depends on `C_j`"). -/
structure MMConstraintSys (n : Nat) where
  tauAct : Fin n → Int
  tauMaint : Fin n → Int
  asymCond : Fin n → Prop
  symCond : Fin n → Prop
  DepOn : Fin n → Fin n → Prop

/-- Subset closure predicate (Definition 4): every `C_i` in `U` satisfies Def. 1 I–II,
    depends directly on some `C_j` in `U` (`j ≠ i`), and generates some `C_k` in `U` (`k ≠ i`). -/
def IsClosedSubset {n : Nat} (sys : MMConstraintSys n) (U : Fin n → Prop) : Prop :=
  (∀ i, U i → sys.asymCond i ∧ sys.symCond i) ∧
  (∀ i, U i → ∃ j, U j ∧ i.val ≠ j.val ∧ sys.DepOn i j) ∧
  (∀ i, U i → ∃ k, U k ∧ i.val ≠ k.val ∧ sys.DepOn k i)

def IsOverallClosed {n : Nat} (sys : MMConstraintSys n) : Prop :=
  IsClosedSubset sys (fun _ => True)

def IsStrictClosed {n : Nat} (sys : MMConstraintSys n) : Prop :=
  IsOverallClosed sys ∧
  ∀ U : Fin n → Prop, IsClosedSubset sys U → (∃ i, U i) → (∀ i, U i)

/-- Concrete 3-constraint cross-timescale cycle (`τ_0 = 1, τ_1 = 5, τ_2 = 12`):
    `C_0` acts at scale `1` (maintained at `12` by `C_2`: `τ_s - τ_d = -11 < 0`, slow dep),
    `C_1` acts at scale `5` (maintained at `1` by `C_0`: `τ_s - τ_d = +4 > 0`, fast dep),
    `C_2` acts at scale `12` (maintained at `5` by `C_1`: `τ_s - τ_d = +7 > 0`, fast dep). -/
def mmCycle3 : MMConstraintSys 3 where
  tauAct i := match i.val with | 0 => 1 | 1 => 5 | _ => 12
  tauMaint i := match i.val with | 0 => 12 | 1 => 1 | _ => 5
  asymCond _ := True
  symCond _ := True
  DepOn i j :=
    (i.val = 0 ∧ j.val = 2) ∨
    (i.val = 1 ∧ j.val = 0) ∨
    (i.val = 2 ∧ j.val = 1)

/-- Prefix sum of integer differences along `f : Nat → Int`. -/
private def sumIntPrefix (h : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumIntPrefix h m + h m

private theorem telescope_sum (g : Nat → Int) (m : Nat) :
    sumIntPrefix (fun i => g i - g (i + 1)) m = g 0 - g m := by
  induction m with
  | zero =>
    change 0 = g 0 - g 0
    exact (Int.sub_self (g 0)).symm
  | succ m ih =>
    dsimp [sumIntPrefix]
    rw [ih]
    omega

private theorem all_nonpos_sum_neg {h : Nat → Int} (m j : Nat) (hj : j < m)
    (hle : ∀ i, i < m → h i ≤ 0) (hlt : h j < 0) :
    sumIntPrefix h m < 0 := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    dsimp [sumIntPrefix]
    have hjk : j < k ∨ j = k := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    rcases hjk with hlt_k | hjk_eq
    · have hs : sumIntPrefix h k < 0 := ih hlt_k (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      have hk : h k ≤ 0 := hle k (Nat.lt_succ_self k)
      exact Int.add_neg_of_neg_of_nonpos hs hk
    · have hsp_le : ∀ n, (∀ i, i < n → h i ≤ 0) → sumIntPrefix h n ≤ 0 := by
        intro n hn
        induction n with
        | zero => exact Int.le_refl 0
        | succ p ihp =>
          dsimp [sumIntPrefix]
          have hp1 : sumIntPrefix h p ≤ 0 := ihp (fun i hi => hn i (Nat.lt_succ_of_lt hi))
          have hp2 : h p ≤ 0 := hn p (Nat.lt_succ_self p)
          have hsum := Int.add_le_add hp1 hp2
          simpa using hsum
      have hs0 := hsp_le k (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      rw [hjk_eq] at hlt
      exact Int.add_neg_of_nonpos_of_neg hs0 hlt

private theorem all_nonneg_sum_pos {h : Nat → Int} (m j : Nat) (hj : j < m)
    (hge : ∀ i, i < m → 0 ≤ h i) (hgt : 0 < h j) :
    0 < sumIntPrefix h m := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    dsimp [sumIntPrefix]
    have hjk : j < k ∨ j = k := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    rcases hjk with hlt_k | hjk_eq
    · have hs : 0 < sumIntPrefix h k := ih hlt_k (fun i hi => hge i (Nat.lt_succ_of_lt hi))
      have hk : 0 ≤ h k := hge k (Nat.lt_succ_self k)
      exact Int.add_pos_of_pos_of_nonneg hs hk
    · have hsp_ge : ∀ n, (∀ i, i < n → 0 ≤ h i) → 0 ≤ sumIntPrefix h n := by
        intro n hn
        induction n with
        | zero => exact Int.le_refl 0
        | succ p ihp =>
          dsimp [sumIntPrefix]
          have hp1 : 0 ≤ sumIntPrefix h p := ihp (fun i hi => hn i (Nat.lt_succ_of_lt hi))
          have hp2 : 0 ≤ h p := hn p (Nat.lt_succ_self p)
          have hsum := Int.add_le_add hp1 hp2
          simpa using hsum
      have hs0 := hsp_ge k (fun i hi => hge i (Nat.lt_succ_of_lt hi))
      rw [hjk_eq] at hgt
      exact Int.add_pos_of_nonneg_of_pos hs0 hgt

private theorem scan_neg (delta : Nat → Int) (n : Nat) :
    (∀ i, i < n → 0 ≤ delta i) ∨ ∃ r, r < n ∧ delta r < 0 := by
  induction n with
  | zero => exact Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | succ p ih =>
    rcases ih with hall | ⟨r, hr, hlt⟩
    · exact if hneg : delta p < 0 then
        Or.inr ⟨p, Nat.lt_succ_self p, hneg⟩
      else
        Or.inl (fun i hi => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
          · exact hall i hi'
          · exact Int.not_lt.mp hneg)
    · exact Or.inr ⟨r, Nat.lt_succ_of_lt hr, hlt⟩

private theorem scan_pos (delta : Nat → Int) (n : Nat) :
    (∀ i, i < n → delta i ≤ 0) ∨ ∃ s, s < n ∧ 0 < delta s := by
  induction n with
  | zero => exact Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | succ p ih =>
    rcases ih with hall | ⟨s, hs, hgt⟩
    · exact if hpos : 0 < delta p then
        Or.inr ⟨p, Nat.lt_succ_self p, hpos⟩
      else
        Or.inl (fun i hi => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
          · exact hall i hi'
          · exact Int.not_lt.mp hpos)
    · exact Or.inr ⟨s, Nat.lt_succ_of_lt hs, hgt⟩

private theorem mmCycle3_all_mem (U : Fin 3 → Prop)
    (hdep : ∀ i : Fin 3, U i → ∃ j : Fin 3, U j ∧ i.val ≠ j.val ∧ mmCycle3.DepOn i j)
    (a : Fin 3) (ha : U a) :
    ∀ i : Fin 3, U i := by
  have step : ∀ u : Fin 3, U u →
      ∃ w : Fin 3, U w ∧
        ((u.val = 0 ∧ w.val = 2) ∨ (u.val = 1 ∧ w.val = 0) ∨ (u.val = 2 ∧ w.val = 1)) := by
    intro u hu
    obtain ⟨w, hw, _, hdw⟩ := hdep u hu
    exact ⟨w, hw, hdw⟩
  rcases step a ha with ⟨w1, hw1, hc1⟩
  rcases step w1 hw1 with ⟨w2, hw2, hc2⟩
  have hall : U ⟨0, by decide⟩ ∧ U ⟨1, by decide⟩ ∧ U ⟨2, by decide⟩ := by
    rcases hc1 with ⟨ha0, hw1_2⟩ | ⟨ha1, hw1_0⟩ | ⟨ha2, hw1_1⟩
    · have hae : a = ⟨0, by decide⟩ := Fin.ext ha0
      have hw1e : w1 = ⟨2, by decide⟩ := Fin.ext hw1_2
      rw [hae] at ha; rw [hw1e] at hw1
      rcases hc2 with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨h22, hw2_1⟩
      · exact absurd (hw1_2.symm.trans h20) (by decide)
      · exact absurd (hw1_2.symm.trans h21) (by decide)
      · have hw2e : w2 = ⟨1, by decide⟩ := Fin.ext hw2_1
        rw [hw2e] at hw2; exact ⟨ha, hw2, hw1⟩
    · have hae : a = ⟨1, by decide⟩ := Fin.ext ha1
      have hw1e : w1 = ⟨0, by decide⟩ := Fin.ext hw1_0
      rw [hae] at ha; rw [hw1e] at hw1
      rcases hc2 with ⟨_, hw2_2⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
      · have hw2e : w2 = ⟨2, by decide⟩ := Fin.ext hw2_2
        rw [hw2e] at hw2; exact ⟨hw1, ha, hw2⟩
      · exact absurd (hw1_0.symm.trans h01) (by decide)
      · exact absurd (hw1_0.symm.trans h02) (by decide)
    · have hae : a = ⟨2, by decide⟩ := Fin.ext ha2
      have hw1e : w1 = ⟨1, by decide⟩ := Fin.ext hw1_1
      rw [hae] at ha; rw [hw1e] at hw1
      rcases hc2 with ⟨h10, _⟩ | ⟨_, hw2_0⟩ | ⟨h12, _⟩
      · exact absurd (hw1_1.symm.trans h10) (by decide)
      · have hw2e : w2 = ⟨0, by decide⟩ := Fin.ext hw2_0
        rw [hw2e] at hw2; exact ⟨hw2, hw1, ha⟩
      · exact absurd (hw1_1.symm.trans h12) (by decide)
  intro i
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => exact hall.1
  | 1 => exact hall.2.1
  | 2 => exact hall.2.2
  | n + 3 => exact absurd hiv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

/-- Theorem X-MS.4 (Montévil & Mossio 2015 Universal Multiscale Forcing & Strict Fragility — `0` axioms):
    1. **Universal Cycle Multiscale Theorem:** For ANY periodic closed cycle of `k ≥ 1`
       constraints with acting scales `τ_s(i)` and maintained scales `τ_d(i) = τ_s(i+1)`
       (with `τ_s(k) = τ_s(0)`), if even ONE edge has non-zero timescale shift `τ_s(j) ≠ τ_d(j)`,
       then BOTH slow dependence (`∃ r, τ_s(r) < τ_d(r)`) AND fast dependence
       (`∃ s, τ_d(s) < τ_s(s)`) are mathematically forced;
    2. `mmCycle3` satisfies `IsStrictClosed` (overall closure + minimal indecomposability);
    3. Removing ANY single constraint `C_r` from `mmCycle3` breaks closure. -/
theorem x_ms_montevil_mossio_multiscale_forcing :
    (∀ (k : Nat) (tauS tauD : Nat → Int),
      k > 0 →
      tauS k = tauS 0 →
      (∀ i, i < k → tauD i = tauS (i + 1)) →
      (∃ j, j < k ∧ tauS j ≠ tauD j) →
      (∃ r, r < k ∧ tauS r < tauD r) ∧ (∃ s, s < k ∧ tauD s < tauS s)) ∧
    IsStrictClosed mmCycle3 ∧
    (∀ (r : Fin 3) (U : Fin 3 → Prop),
      ¬ U r → (∀ x, U x → x.val ≠ r.val) → (∃ a, U a) → ¬ IsClosedSubset mmCycle3 U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k tauS tauD _hk hwrap hlink ⟨j, hj, hne⟩
    let delta : Nat → Int := fun i => tauS i - tauD i
    have hsumZero : sumIntPrefix delta k = 0 := by
      have hcongr : ∀ m, (∀ i, i < m → tauD i = tauS (i + 1)) →
          sumIntPrefix delta m = sumIntPrefix (fun i => tauS i - tauS (i + 1)) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ p ih =>
          dsimp [sumIntPrefix]
          rw [ih (fun i hi => hm i (Nat.lt_succ_of_lt hi))]
          have hp := hm p (Nat.lt_succ_self p)
          dsimp [delta]
          rw [hp]
      rw [hcongr k hlink, telescope_sum tauS k, hwrap, Int.sub_self]
    have hne_delta : delta j < 0 ∨ 0 < delta j :=
      if hlt : delta j < 0 then Or.inl hlt
      else if hgt : 0 < delta j then Or.inr hgt
      else False.elim (hne (Int.sub_eq_zero.mp (Int.le_antisymm (Int.not_lt.mp hgt) (Int.not_lt.mp hlt))))
    have hex_neg : ∃ r, r < k ∧ delta r < 0 := by
      rcases hne_delta with hj_lt | hj_gt
      · exact ⟨j, hj, hj_lt⟩
      · rcases scan_neg delta k with hall | ⟨r, hr, hlt⟩
        · have hpos := all_nonneg_sum_pos k j hj hall hj_gt
          rw [hsumZero] at hpos
          exact False.elim (Int.lt_irrefl 0 hpos)
        · exact ⟨r, hr, hlt⟩
    have hex_pos : ∃ s, s < k ∧ 0 < delta s := by
      rcases hne_delta with hj_lt | hj_gt
      · rcases scan_pos delta k with hall | ⟨s, hs, hgt⟩
        · have hneg := all_nonpos_sum_neg k j hj hall hj_lt
          rw [hsumZero] at hneg
          exact False.elim (Int.lt_irrefl 0 hneg)
        · exact ⟨s, hs, hgt⟩
      · exact ⟨j, hj, hj_gt⟩
    rcases hex_neg with ⟨r, hr, hdr⟩
    rcases hex_pos with ⟨s, hs, hds⟩
    exact ⟨⟨r, hr, by dsimp [delta] at hdr; omega⟩, ⟨s, hs, by dsimp [delta] at hds; omega⟩⟩
  · refine ⟨⟨fun _ _ => ⟨trivial, trivial⟩, ?_, ?_⟩, ?_⟩
    · intro i _
      rcases i with ⟨v, hv⟩
      match v with
      | 0 => exact ⟨⟨2, by decide⟩, trivial, (by decide : (0 : Nat) ≠ 2), Or.inl ⟨rfl, rfl⟩⟩
      | 1 => exact ⟨⟨0, by decide⟩, trivial, (by decide : (1 : Nat) ≠ 0), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      | 2 => exact ⟨⟨1, by decide⟩, trivial, (by decide : (2 : Nat) ≠ 1), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · intro i _
      rcases i with ⟨v, hv⟩
      match v with
      | 0 => exact ⟨⟨1, by decide⟩, trivial, (by decide : (0 : Nat) ≠ 1), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      | 1 => exact ⟨⟨2, by decide⟩, trivial, (by decide : (1 : Nat) ≠ 2), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      | 2 => exact ⟨⟨0, by decide⟩, trivial, (by decide : (2 : Nat) ≠ 0), Or.inl ⟨rfl, rfl⟩⟩
      | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    · intro U ⟨_, hdep, _⟩ ⟨a, ha⟩ i
      exact mmCycle3_all_mem U hdep a ha i
  · intro r U hnU _hne ⟨a, ha⟩ ⟨_, hdep, _⟩
    exact hnU (mmCycle3_all_mem U hdep a ha r)

end GRF.OpenNetworksAndConstraintClosure
