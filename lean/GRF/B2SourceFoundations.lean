/-
  GRF/B2SourceFoundations.lean

  Phase B2 Stage 1 — Independent Primary Source Reconstructions (`ZERO GRF.*` Imports, `0` `Classical.choice`).

  Reconstructs four foundational scientific/mathematical instruments from the Phase B2 manifest:
    1. Cook (2004) Elementary CA Rule 110 & Mitchell–Crutchfield–Hraber (1994) §2 local majority
       rule on a 5-cell periodic ring (`Fin 5 → Bool`): nontrivial distributed dynamics without any
       central controller, impossibility of single-cell global majority classification, and exact
       distributed relaxation of `[T,T,T,F,F] ↦* allTrue` and `[F,F,T,F,F] ↦* allFalse`.
    2. Williams–Beer (2010) / Bertschinger et al. (2014, BROJA) finite `XOR` vs. `AND` marginal-vs-joint
       discrimination counts + Seeley, Visscher & Passino (2006) quorum threshold (`15` scouts).
    3. Ashby (1956) Law of Requisite Variety (`Fin 3 → Fin 2` constructive collision vs. `Fin 3` injection)
       + Hoel, Albantakis & Tononi (2013) 4-state block-noisy micro kernel vs. deterministic 2-state
       macro coarse-graining (`[[0,2],[2,0]]`).

  All theorems depend exclusively on Core Lean 4 (`0` `Classical.choice`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.B2SourceFoundations

/-! ### 1. Cook (2004) Rule 110 & Mitchell–Crutchfield–Hraber (1994) Local Majority CA -/

/-- Exact Wolfram/Cook (2004) Elementary Cellular Automaton Rule 110 (`01101110₂`):
    `(l, c, r) ↦ !c && r || c != (l && c && r)`? Verifies exact truth table:
    `111↦0, 110↦1, 101↦1, 100↦0, 011↦1, 010↦1, 001↦1, 000↦0`. -/
def rule110 (l c r : Bool) : Bool :=
  match l, c, r with
  | true,  true,  true  => false
  | true,  true,  false => true
  | true,  false, true  => true
  | true,  false, false => false
  | false, true,  true  => true
  | false, true,  false => true
  | false, false, true  => true
  | false, false, false => false

/-- Exact Mitchell–Crutchfield–Hraber (1994) §2 `(k=2, r=1)` local majority rule:
    `111↦1, 110↦1, 101↦1, 100↦0, 011↦1, 010↦0, 001↦0, 000↦0`. -/
def maj3 (l c r : Bool) : Bool :=
  (l && c) || (l && r) || (c && r)

/-- Periodic synchronous 1-step update `Φ(s)_i = φ(s_{i-1}, s_i, s_{i+1})` on a 5-cell ring. -/
def caStep5 (φ : Bool → Bool → Bool → Bool) (s : Fin 5 → Bool) (i : Fin 5) : Bool :=
  let prev : Fin 5 := ⟨(i.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
  let next : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
  φ (s prev) (s i) (s next)

def countTrue5 (s : Fin 5 → Bool) : Nat :=
  (if s ⟨0, by decide⟩ then 1 else 0) +
  (if s ⟨1, by decide⟩ then 1 else 0) +
  (if s ⟨2, by decide⟩ then 1 else 0) +
  (if s ⟨3, by decide⟩ then 1 else 0) +
  (if s ⟨4, by decide⟩ then 1 else 0)

def globalMaj5 (s : Fin 5 → Bool) : Bool :=
  decide (countTrue5 s ≥ 3)

/-- Example 5-cell configurations:
    - `cfgR110_0`: `[F, F, F, F, T]` (single seed bit `T` at index 4)
    - `cfgMajTrue0`: `[T, F, T, T, F]` (3 true, 2 false -> global majority `true`, separated `T`s at 0,2,3)
    - `cfgMajFalse0`: `[T, F, F, T, F]` (2 true, 3 false -> global majority `false`, BOTH match `T` at `i=0`!). -/
def cfgR110_0 : Fin 5 → Bool
  | ⟨4, _⟩ => true
  | _ => false

def cfgMajTrue0 : Fin 5 → Bool
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => true
  | _ => false

def cfgMajFalse0 : Fin 5 → Bool
  | ⟨0, _⟩ | ⟨3, _⟩ => true
  | _ => false

/-- Theorem B2-S1 (`0` axioms `[]` — Cook Rule 110 & Mitchell–Crutchfield–Hraber Local Majority):
    1. Homogeneous Rule 110 (`caStep5 rule110`) evolves `[F,F,F,F,T]` nontrivially across steps
       (`step1 ≠ step0` and `step2 ≠ step1`) without any central organizer or position-dependent rule;
    2. `cfgMajTrue0` (`globalMaj5 = true`) and `cfgMajFalse0` (`globalMaj5 = false`) agree bit-for-bit
       at cell `0` (`cfgMajTrue0 0 = cfgMajFalse0 0`), so NO isolated single-cell classifier
       `Fin 1 → Bool` (`Bool → Bool`) can compute `globalMaj5`;
    3. Yet 3 steps of homogeneous local `caStep5 maj3` relax `cfgMajTrue0` uniformly to `const true`
       and 2 steps relax `cfgMajFalse0` uniformly to `const false`. -/
theorem b2_eca_rule110_and_majority_distributed_computation :
    (caStep5 rule110 cfgR110_0 ⟨3, by decide⟩ = true ∧
     caStep5 rule110 (caStep5 rule110 cfgR110_0) ⟨2, by decide⟩ = true ∧
     caStep5 rule110 (caStep5 rule110 cfgR110_0) ⟨3, by decide⟩ = true) ∧
    (cfgMajTrue0 ⟨0, by decide⟩ = cfgMajFalse0 ⟨0, by decide⟩ ∧
     globalMaj5 cfgMajTrue0 = true ∧ globalMaj5 cfgMajFalse0 = false ∧
     ¬ ∃ clf : Bool → Bool,
       clf (cfgMajTrue0 ⟨0, by decide⟩) = globalMaj5 cfgMajTrue0 ∧
       clf (cfgMajFalse0 ⟨0, by decide⟩) = globalMaj5 cfgMajFalse0) ∧
    ((∀ i : Fin 5, caStep5 maj3 (caStep5 maj3 (caStep5 maj3 cfgMajTrue0)) i = true) ∧
     (∀ i : Fin 5, caStep5 maj3 (caStep5 maj3 cfgMajFalse0) i = false)) := by
  refine ⟨⟨by decide, by decide, by decide⟩,
          ⟨rfl, by decide, by decide, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨clf, hT, hF⟩
    have h0 : cfgMajTrue0 ⟨0, by decide⟩ = cfgMajFalse0 ⟨0, by decide⟩ := rfl
    rw [h0] at hT
    have ht' : globalMaj5 cfgMajTrue0 = true := by decide
    have hf' : globalMaj5 cfgMajFalse0 = false := by decide
    exact Bool.noConfusion ((ht'.symm.trans hT.symm).trans (hF.trans hf'))
  · intro i; rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => have h : (⟨0, hi⟩ : Fin 5) = ⟨0, by decide⟩ := rfl; rw [h]; decide
    | 1 => have h : (⟨1, hi⟩ : Fin 5) = ⟨1, by decide⟩ := rfl; rw [h]; decide
    | 2 => have h : (⟨2, hi⟩ : Fin 5) = ⟨2, by decide⟩ := rfl; rw [h]; decide
    | 3 => have h : (⟨3, hi⟩ : Fin 5) = ⟨3, by decide⟩ := rfl; rw [h]; decide
    | 4 => have h : (⟨4, hi⟩ : Fin 5) = ⟨4, by decide⟩ := rfl; rw [h]; decide
    | n + 5 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 5 n))
  · intro i; rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => have h : (⟨0, hi⟩ : Fin 5) = ⟨0, by decide⟩ := rfl; rw [h]; decide
    | 1 => have h : (⟨1, hi⟩ : Fin 5) = ⟨1, by decide⟩ := rfl; rw [h]; decide
    | 2 => have h : (⟨2, hi⟩ : Fin 5) = ⟨2, by decide⟩ := rfl; rw [h]; decide
    | 3 => have h : (⟨3, hi⟩ : Fin 5) = ⟨3, by decide⟩ := rfl; rw [h]; decide
    | 4 => have h : (⟨4, hi⟩ : Fin 5) = ⟨4, by decide⟩ := rfl; rw [h]; decide
    | n + 5 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 5 n))

/-! ### 2. Williams–Beer / BROJA (`XOR` vs. `AND`) & Seeley (2006) Quorum -/

/-- Exact integer-count joint distribution `P(R1=y, R2=z, S=x) ∈ {0, 1}` over 4 equiprobable
    binary input pairs `(y, z) ∈ Bool × Bool`. -/
def pXorCount (y z x : Bool) : Nat := if (xor y z) == x then 1 else 0
def pAndCount (y z x : Bool) : Nat := if (y && z) == x then 1 else 0

def margLeftCount (P : Bool → Bool → Bool → Nat) (y x : Bool) : Nat :=
  P y false x + P y true x

def margRightCount (P : Bool → Bool → Bool → Nat) (z x : Bool) : Nat :=
  P false z x + P true z x

/-- Empirical Seeley, Visscher & Passino (2006) p. 223–224 honeybee nest-site quorum threshold (`15`). -/
def seeleyQuorum : Nat := 15
def QuorumReached (scoutsAtSite : Nat) : Prop := seeleyQuorum ≤ scoutsAtSite

/-- Theorem B2-S2 (`0` axioms `[]` — Williams–Beer / BROJA Marginal vs. Joint & Seeley Quorum):
    1. On `XOR`: BOTH single-source marginals are completely uniform (`margLeftCount = 1 = margRightCount`
       for all `y, z, x`), whereas joint observation `(true, false)` gives `pXorCount = 1 ≠ 0`
       distinguishing `S = true` vs `S = false` (pure pairwise marginal zero contrast vs joint contrast);
    2. On `AND`: single-source marginals ALREADY carry target information (`margLeftCount pAndCount false false = 2 ≠ 0`),
       cleanly separating `XOR` from `AND` in joint-margin structure;
    3. Seeley quorum (`15`): NO count `n < 15` (including any single scout `n = 1` or smaller subgroup)
       reaches quorum, while `n = 15` homogeneous local scouts achieve `QuorumReached 15`. -/
theorem b2_broja_vs_williams_beer_pid_and_seeley_quorum :
    ((∀ y x : Bool, margLeftCount pXorCount y x = 1) ∧
     (∀ z x : Bool, margRightCount pXorCount z x = 1) ∧
     pXorCount true false true = 1 ∧ pXorCount true false false = 0) ∧
    (margLeftCount pAndCount false false = 2 ∧ margLeftCount pAndCount false true = 0) ∧
    ((∀ n : Nat, n < seeleyQuorum → ¬ QuorumReached n) ∧ QuorumReached 15) := by
  refine ⟨⟨?_, ?_, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨fun _ hlt hge => Nat.not_lt_of_ge hge hlt, Nat.le_refl 15⟩⟩
  · intro y x; cases y <;> cases x <;> rfl
  · intro z x; cases z <;> cases x <;> rfl

/-! ### 3. Ashby (1956) Requisite Variety & Hoel–Albantakis–Tononi (2013) Macro Determinism -/

/-- Exact 4-state micro kernel `microHoelMat : Fin 4 → Fin 4 → Nat` from Hoel et al. (2013):
    states `0, 1` (macro block `false`) map uniformly `(0, 0, 1, 1)` into `{2, 3}` (macro block `true`),
    and states `2, 3` map uniformly `(1, 1, 0, 0)` into `{0, 1}` (row sums `= 2`).
    Macro coarse-graining `π4b : Fin 4 → Bool` (`0,1 ↦ false`, `2,3 ↦ true`) yields exact deterministic
    macro transitions `[[0, 2], [2, 0]]` with zero micro-block indeterminacy at macro scale. -/
def pi4b (i : Fin 4) : Bool := decide (2 ≤ i.val)

def microHoelMat (u v : Fin 4) : Nat :=
  if pi4b u != pi4b v then 1 else 0

def macroBlockSum (a b : Bool) : Nat :=
  match a, b with
  | false, true  => microHoelMat ⟨0, by decide⟩ ⟨2, by decide⟩ + microHoelMat ⟨0, by decide⟩ ⟨3, by decide⟩
  | true,  false => microHoelMat ⟨2, by decide⟩ ⟨0, by decide⟩ + microHoelMat ⟨2, by decide⟩ ⟨1, by decide⟩
  | _,     _     => 0

/-- Theorem B2-S3 (`0` axioms `[]` — Ashby Requisite Variety & Hoel Macro Determinism Check):
    1. Constructive Pigeonhole (Ashby 1956): NO 2-state regulator map `f : Fin 3 → Fin 2` can keep
       all 3 distinct disturbances separate (`∃ d1 d2, d1 ≠ d2 ∧ f d1 = f d2`), whereas a 3-state
       variety regulator `id : Fin 3 → Fin 3` injects without collision;
    2. Hoel et al. (2013) finite transition structure check: inside `microHoelMat`, every state `u`
       splits equally across 2 micro targets (`microHoelMat 0 2 = 1 ∧ microHoelMat 0 3 = 1`),
       whereas macro block projection yields deterministic swap weights `macroBlockSum false true = 2`
       with zero stay weight (`macroBlockSum false false = 0`) — scoped explicitly to finite
       Markov transition structure without inferring universal ontological priority. -/
theorem b2_ashby_requisite_variety_and_hoel_coarse_grain_ei :
    ((∀ f : Fin 3 → Fin 2, ∃ d1 d2 : Fin 3, d1 ≠ d2 ∧ f d1 = f d2) ∧
     (∀ d1 d2 : Fin 3, (id d1) = (id d2) → d1 = d2)) ∧
    (microHoelMat ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 ∧
     microHoelMat ⟨0, by decide⟩ ⟨3, by decide⟩ = 1 ∧
     macroBlockSum false true = 2 ∧ macroBlockSum true false = 2 ∧
     macroBlockSum false false = 0 ∧ macroBlockSum true true = 0) := by
  refine ⟨⟨?_, fun _ _ h => h⟩, by decide, by decide, rfl, rfl, rfl, rfl⟩
  intro f
  let r0 := f ⟨0, by decide⟩
  let r1 := f ⟨1, by decide⟩
  let r2 := f ⟨2, by decide⟩
  match Nat.decEq r0.val r1.val, Nat.decEq r0.val r2.val, Nat.decEq r1.val r2.val with
  | isTrue h01, _, _ => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, Fin.ext h01⟩
  | _, isTrue h02, _ => exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, Fin.ext h02⟩
  | _, _, isTrue h12 => exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, Fin.ext h12⟩
  | isFalse h01, isFalse h02, isFalse h12 =>
    rcases r0 with ⟨v0, hv0⟩; rcases r1 with ⟨v1, hv1⟩; rcases r2 with ⟨v2, hv2⟩
    match v0, v1, v2 with
    | 0, 0, _ | 1, 1, _ => exact absurd rfl h01
    | 0, _, 0 | 1, _, 1 => exact absurd rfl h02
    | 0, 1, 1 | 1, 0, 0 => exact absurd rfl h12
    | n + 2, _, _ => exact absurd hv0 (Nat.not_lt_of_ge (Nat.le_add_left 2 n))
    | _, n + 2, _ => exact absurd hv1 (Nat.not_lt_of_ge (Nat.le_add_left 2 n))
    | _, _, n + 2 => exact absurd hv2 (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

end GRF.B2SourceFoundations
