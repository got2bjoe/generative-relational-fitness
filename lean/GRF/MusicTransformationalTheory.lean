/-
  GRF/MusicTransformationalTheory.lean

  Phase X1–X2 — Independent Mathematical Music Theory Formalization (ZERO GRF Imports).

  Reconstructs foundational results from transformational music theory and mathematical
  rhythm theory strictly on their own mathematical terms before introducing any GRF predicate:
    1. Lewin (1987), *Generalized Musical Intervals and Transformations* (GMIT),
       Definition 2.3.1 (p. 26) & Theorem 2.3.2 (p. 26): Generalized Interval Systems
       (`SimpleGroup`, `GIS`, `x2_lewin_theorem_2_3_2_identity_and_inverse` + `Z12` cyclic GIS).
    2. Crans, Fiore, & Satyendra (2008 / arXiv:0711.1873v2, `X-F10`), *Musical Actions
       of Dihedral Groups*: Dihedral action (`T_k`, `I_0`) on `24` consonant triads commuting
       with Neo-Riemannian involutions `P`, `L`, `R` (`x2_crans_fiore_dihedral_plr_commutativity`).
    3. Toussaint (2005), Euclidean & maximally even rhythms: cyclic step rotation, binary
       onset complementarity, and preservation of onset cardinality (`E(3,8)` tresillo and
       `E(5,8)` cinquillo complementarity; `x2_euclidean_rhythm_complementarity_and_rotation`).

  All proofs run purely constructively in Core Lean 4 (`0` axioms `[]`, `0` `Classical.choice`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.MusicTransformationalTheory

/-! ### Part 1: Lewin (1987) *GMIT* Def. 2.3.1 & Theorem 2.3.2 (Zero Axioms) -/

/-- Group of intervals (`IVLS`) following Lewin (1987), *GMIT* Ch. 1–2. -/
structure SimpleGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Generalized Interval System `(S, IVLS, int)` per Lewin (1987), Def. 2.3.1 (p. 26):
    Condition (A): `int r s * int s t = int r t`.
    Condition (B): unique `t` for every `(s, i)` satisfying `int s t = i`. -/
structure GIS (S G : Type) where
  grp : SimpleGroup G
  int : S → S → G
  condA : ∀ r s t, grp.mul (int r s) (int s t) = int r t
  condB : ∀ s i, ∃ t, int s t = i ∧ ∀ t', int s t' = i → t' = t

/-- `12`-pitch-class cyclic carrier `P12 ≅ ℤ/12ℤ` (`0`-axiom inductive presentation). -/
inductive P12
  | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11
  deriving DecidableEq

def P12.succ : P12 → P12
  | .p0 => .p1 | .p1 => .p2 | .p2 => .p3 | .p3 => .p4
  | .p4 => .p5 | .p5 => .p6 | .p6 => .p7 | .p7 => .p8
  | .p8 => .p9 | .p9 => .p10 | .p10 => .p11 | .p11 => .p0

def P12.pred : P12 → P12
  | .p0 => .p11 | .p1 => .p0 | .p2 => .p1 | .p3 => .p2
  | .p4 => .p3 | .p5 => .p4 | .p6 => .p5 | .p7 => .p6
  | .p8 => .p7 | .p9 => .p8 | .p10 => .p9 | .p11 => .p10

def P12.add : P12 → P12 → P12
  | a, .p0 => a
  | a, .p1 => a.succ
  | a, .p2 => a.succ.succ
  | a, .p3 => a.succ.succ.succ
  | a, .p4 => a.succ.succ.succ.succ
  | a, .p5 => a.succ.succ.succ.succ.succ
  | a, .p6 => a.succ.succ.succ.succ.succ.succ
  | a, .p7 => a.pred.pred.pred.pred.pred
  | a, .p8 => a.pred.pred.pred.pred
  | a, .p9 => a.pred.pred.pred
  | a, .p10 => a.pred.pred
  | a, .p11 => a.pred

def P12.neg : P12 → P12
  | .p0 => .p0 | .p1 => .p11 | .p2 => .p10 | .p3 => .p9
  | .p4 => .p8 | .p5 => .p7 | .p6 => .p6 | .p7 => .p5
  | .p8 => .p4 | .p9 => .p3 | .p10 => .p2 | .p11 => .p1

def P12.sub (a b : P12) : P12 := P12.add a (P12.neg b)

private theorem p12_add_assoc (a b c : P12) :
    P12.add (P12.add a b) c = P12.add a (P12.add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem p12_zero_add (a : P12) : P12.add .p0 a = a := by
  cases a <;> rfl

private theorem p12_neg_add (a : P12) : P12.add (P12.neg a) a = .p0 := by
  cases a <;> rfl

private theorem p12_add_neg (a : P12) : P12.add a (P12.neg a) = .p0 := by
  cases a <;> rfl

def z12Group : SimpleGroup P12 where
  mul := P12.add
  one := .p0
  inv := P12.neg
  mul_assoc := p12_add_assoc
  one_mul := p12_zero_add
  mul_one := fun _ => rfl
  inv_mul := p12_neg_add
  mul_inv := p12_add_neg

/-- Canonical `12`-tone pitch-class `GIS` (`int r s := s - r mod 12`) per Lewin (1987), Ch. 2. -/
def pitch12GIS : GIS P12 P12 where
  grp := z12Group
  int r s := P12.sub s r
  condA r s t := by cases r <;> cases s <;> cases t <;> rfl
  condB s i := by
    refine ⟨P12.add s i, ?_, ?_⟩
    · cases s <;> cases i <;> rfl
    · intro t' ht'
      cases s <;> cases i <;> cases t' <;> first | rfl | exact P12.noConfusion ht'

/-- Theorem X2.1 (`0` axioms — Lewin 1987, Theorem 2.3.2, p. 26):
    1. In EVERY Generalized Interval System, `int s s = one` and `int t s = inv (int s t)`;
    2. Verified alongside concrete constructive `pitch12GIS` non-trivial interval check (`p0 ≠ p7`). -/
theorem x2_lewin_theorem_2_3_2_identity_and_inverse :
    (∀ {S G : Type} (gis : GIS S G) (s : S), gis.int s s = gis.grp.one) ∧
    (∀ {S G : Type} (gis : GIS S G) (s t : S), gis.int t s = gis.grp.inv (gis.int s t)) ∧
    (pitch12GIS.int .p0 .p7 = .p7 ∧ P12.p0 ≠ P12.p7) := by
  refine ⟨?_, ?_, rfl, P12.noConfusion⟩
  · intro S G gis s
    have hA := gis.condA s s s
    have hInv := gis.grp.inv_mul (gis.int s s)
    calc gis.int s s
        = gis.grp.mul gis.grp.one (gis.int s s) := (gis.grp.one_mul _).symm
      _ = gis.grp.mul (gis.grp.mul (gis.grp.inv (gis.int s s)) (gis.int s s)) (gis.int s s) := by rw [hInv]
      _ = gis.grp.mul (gis.grp.inv (gis.int s s)) (gis.grp.mul (gis.int s s) (gis.int s s)) :=
          gis.grp.mul_assoc _ _ _
      _ = gis.grp.mul (gis.grp.inv (gis.int s s)) (gis.int s s) := by rw [hA]
      _ = gis.grp.one := hInv
  · intro S G gis s t
    have hid : gis.int s s = gis.grp.one := by
      have hA := gis.condA s s s
      have hInv := gis.grp.inv_mul (gis.int s s)
      calc gis.int s s
          = gis.grp.mul gis.grp.one (gis.int s s) := (gis.grp.one_mul _).symm
        _ = gis.grp.mul (gis.grp.mul (gis.grp.inv (gis.int s s)) (gis.int s s)) (gis.int s s) := by rw [hInv]
        _ = gis.grp.mul (gis.grp.inv (gis.int s s)) (gis.grp.mul (gis.int s s) (gis.int s s)) :=
            gis.grp.mul_assoc _ _ _
        _ = gis.grp.mul (gis.grp.inv (gis.int s s)) (gis.int s s) := by rw [hA]
        _ = gis.grp.one := hInv
    have hTS := gis.condA s t s
    rw [hid] at hTS
    calc gis.int t s
        = gis.grp.mul gis.grp.one (gis.int t s) := (gis.grp.one_mul _).symm
      _ = gis.grp.mul (gis.grp.mul (gis.grp.inv (gis.int s t)) (gis.int s t)) (gis.int t s) := by
          rw [gis.grp.inv_mul]
      _ = gis.grp.mul (gis.grp.inv (gis.int s t)) (gis.grp.mul (gis.int s t) (gis.int t s)) :=
          gis.grp.mul_assoc _ _ _
      _ = gis.grp.mul (gis.grp.inv (gis.int s t)) gis.grp.one := by rw [hTS]
      _ = gis.grp.inv (gis.int s t) := gis.grp.mul_one _

/-! ### Part 2: Crans–Fiore–Satyendra (2008) Dihedral `D_24` vs. Neo-Riemannian `PLR` -/

/-- `24` major/minor consonant triads (`root : P12`, `isMinor : Bool`).
    `(r, false)` = major triad `[r, r+4, r+7]`; `(r, true)` = minor triad `[r, r+3, r+7]`. -/
abbrev Triad := P12 × Bool

/-- Transposition `T_k` acts on triads preserving mode. -/
def triadT (k : P12) (x : Triad) : Triad := (P12.add x.1 k, x.2)

/-- Dihedral inversion `I_0` around `p0` maps major `(r, false) ↦ (-r - 7, true)` and
    minor `(r, true) ↦ (-r - 7, false)` (matching setwise inversion `p ↦ -p` of `{r, r+4, r+7}`). -/
def triadI0 : Triad → Triad
  | (r, false) => (P12.sub (P12.neg r) .p7, true)
  | (r, true)  => (P12.sub (P12.neg r) .p7, false)

/-- Neo-Riemannian Parallel (`P`): `(r, false) ↔ (r, true)` (C major ↔ C minor). -/
def nrioP : Triad → Triad
  | (r, false) => (r, true)
  | (r, true)  => (r, false)

/-- Neo-Riemannian Leading-Tone (`L`): `(r, false) ↦ (r+4, true)`, `(r, true) ↦ (r-4, false)` (C major ↔ E minor). -/
def nrioL : Triad → Triad
  | (r, false) => (P12.add r .p4, true)
  | (r, true)  => (P12.sub r .p4, false)

/-- Neo-Riemannian Relative (`R`): `(r, false) ↦ (r-3, true)`, `(r, true) ↦ (r+3, false)` (C major ↔ A minor). -/
def nrioR : Triad → Triad
  | (r, false) => (P12.sub r .p3, true)
  | (r, true)  => (P12.add r .p3, false)

/-- Theorem X2.2 (`0` axioms — Crans–Fiore–Satyendra arXiv:0711.1873v2 centralizer duality):
    For ALL `24` consonant triads `x : Triad`:
    1. `P`, `L`, `R` are exact involutions (`P(P x) = x`, `L(L x) = x`, `R(R x) = x`);
    2. `P`, `L`, `R` commute with ALL `D_24` generators (`T_1` and `I_0`), realizing the
       centralizer duality between left `D_24` action and contextual `PLR` transformations;
    3. `P`, `L`, `R` are pairwise distinct on C major `(.p0, false)`. -/
theorem x2_crans_fiore_dihedral_plr_commutativity :
    (∀ x : Triad, nrioP (nrioP x) = x ∧ nrioL (nrioL x) = x ∧ nrioR (nrioR x) = x) ∧
    (∀ x : Triad,
      nrioP (triadT .p1 x) = triadT .p1 (nrioP x) ∧
      nrioL (triadT .p1 x) = triadT .p1 (nrioL x) ∧
      nrioR (triadT .p1 x) = triadT .p1 (nrioR x) ∧
      nrioP (triadI0 x) = triadI0 (nrioP x) ∧
      nrioL (triadI0 x) = triadI0 (nrioL x) ∧
      nrioR (triadI0 x) = triadI0 (nrioR x)) ∧
    (nrioP (.p0, false) ≠ nrioL (.p0, false) ∧
     nrioL (.p0, false) ≠ nrioR (.p0, false) ∧
     nrioP (.p0, false) ≠ nrioR (.p0, false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨r, b⟩; cases r <;> cases b <;> exact ⟨rfl, rfl, rfl⟩
  · intro ⟨r, b⟩; cases r <;> cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro h; exact P12.noConfusion (congrArg Prod.fst h)
    · intro h; exact P12.noConfusion (congrArg Prod.fst h)
    · intro h; exact P12.noConfusion (congrArg Prod.fst h)

/-! ### Part 3: Toussaint (2005) Euclidean Rhythmic Complementarity & Cyclic Invariance -/

/-- `8`-pulse cyclic rhythm bar (`Bool` tuple `[b0..b7]` for zero-axiom cyclic operations). -/
abbrev Bar8 := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

def onsetCount8 : Bar8 → Nat
  | (b0, b1, b2, b3, b4, b5, b6, b7) =>
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
    (if b6 then 1 else 0) + (if b7 then 1 else 0)

def rot8 : Bar8 → Bar8
  | (b0, b1, b2, b3, b4, b5, b6, b7) => (b1, b2, b3, b4, b5, b6, b7, b0)

def comp8 : Bar8 → Bar8
  | (b0, b1, b2, b3, b4, b5, b6, b7) => (!b0, !b1, !b2, !b3, !b4, !b5, !b6, !b7)

/-- Classical Cuban *tresillo* `E(3, 8) = [1, 0, 0, 1, 0, 0, 1, 0]`. -/
def tresillo38 : Bar8 := (true, false, false, true, false, false, true, false)

/-- Classical *cinquillo* `E(5, 8) = [1, 0, 1, 1, 0, 1, 1, 0]`. -/
def cinquillo58 : Bar8 := (true, false, true, true, false, true, true, false)

/-- Theorem X2.3 (`0` axioms — Toussaint Euclidean Complementarity & Rotation Invariance):
    For ALL `8`-pulse rhythmic patterns `x : Bar8`:
    1. Complementarity is an involution (`comp8 (comp8 x) = x`), and `onsetCount8 x + onsetCount8 (comp8 x) = 8`;
    2. Cyclic rotation `rot8` preserves onset density (`onsetCount8 (rot8 x) = onsetCount8 x`) and has order `8`;
    3. `tresillo38` (`3` onsets) and `cinquillo58` (`5` onsets) have exact complementary onset counts (`3 + 5 = 8`) while remaining distinct from naive complement (`comp8 tresillo38 ≠ cinquillo58`). -/
theorem x2_euclidean_rhythm_complementarity_and_rotation :
    (∀ x : Bar8, comp8 (comp8 x) = x ∧ onsetCount8 x + onsetCount8 (comp8 x) = 8) ∧
    (∀ x : Bar8, onsetCount8 (rot8 x) = onsetCount8 x ∧
      rot8 (rot8 (rot8 (rot8 (rot8 (rot8 (rot8 (rot8 x))))))) = x) ∧
    (onsetCount8 tresillo38 = 3 ∧ onsetCount8 cinquillo58 = 5 ∧ comp8 tresillo38 ≠ cinquillo58) := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · rintro ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;>
      exact ⟨rfl, rfl⟩
  · rintro ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;>
      exact ⟨rfl, rfl⟩
  · intro hEq
    exact Bool.noConfusion (congrArg Prod.fst hEq)

end GRF.MusicTransformationalTheory
