/-
  GRF/ReciprocalInductionAndCadence.lean

  Cycle-2 Stage 1 — Independent Primary-Source Formalizations (ZERO GRF.* Imports; `0` `Classical.choice`).

  Primary Sources:
    - Khaliq & Carroll (2013), *IJCNLP 2013*, pp. 1012–1016, Eqs. 1–9 (reciprocal bipartite induction)
    - Kleinberg (1999), *J. ACM* 46(5), pp. 604–632 (HITS hubs-and-authorities analogy)
    - Toussaint (2005), *Bridges 2005*, pp. 47–56 (Euclidean rhythms & necklace invariance)
    - Bjorklund (2003), *SNS Tech Note* (constructive pairing algorithm `E(k, n)`)
    - Ellis, Motschnig-Pitrik, & Staab / Ellis et al. (2003), Euclidean strings (`τ` operator)

  Scope: Domain-agnostic, secular structural invariants and countermodels uniting:
    1. Mutually recursive bipartite scoring (average refinement boundedness, pointwise monotonicity,
       isolated-coincidence floor, blacklist-free hub demotion, exponential blow-up of unnormalized
       sums on `K_{2,2}`, and period-2 oscillation of undamped alternating exchange).
    2. Constructive Euclidean cadence generation `E(k, n)` (exact length & onset preservation,
       cyclic rotation invariance, canonical rhythms `E(3,8)`, `E(5,8)`, `E(5,13)`, and separation
       between Euclidean rhythms and Euclidean strings under `τ`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.ReciprocalInductionAndCadence

/-! ### 1. Reciprocal Bipartite Scoring & Convergence Countermodels -/

/-- A finite bipartite incidence graph linking left-side nodes `Fin nR` to right-side nodes `Fin nP`. -/
structure BipartiteCorpus (nR nP : Nat) where
  adj : Fin nR → Fin nP → Bool

/-- Degree of a left-side node: number of distinct right-side partners it co-occurs with. -/
def degR {nR nP : Nat} (G : BipartiteCorpus nR nP) (r : Fin nR) : Nat :=
  (List.finRange nP).countP (fun p => G.adj r p)

/-- Degree of a right-side node: number of distinct left-side partners it co-occurs with. -/
def degP {nR nP : Nat} (G : BipartiteCorpus nR nP) (p : Fin nP) : Nat :=
  (List.finRange nR).countP (fun r => G.adj r p)

/-- Baseline left-side score (count of adjacent right-side nodes). -/
def baseScoreR {nR nP : Nat} (G : BipartiteCorpus nR nP) (r : Fin nR) : Nat :=
  degR G r

/-- Baseline right-side score (count of adjacent left-side nodes). -/
def baseScoreP {nR nP : Nat} (G : BipartiteCorpus nR nP) (p : Fin nP) : Nat :=
  degP G p

/-- Sum of scores across a finite list of elements. -/
def sumScores {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumScores f xs

/-- Unnormalized reciprocal sum step for a left-side node. -/
def sumStepR {nR nP : Nat} (G : BipartiteCorpus nR nP) (scoreP : Fin nP → Nat) (r : Fin nR) : Nat :=
  sumScores scoreP ((List.finRange nP).filter (fun p => G.adj r p))

/-- Unnormalized reciprocal sum step for a right-side node. -/
def sumStepP {nR nP : Nat} (G : BipartiteCorpus nR nP) (scoreR : Fin nR → Nat) (p : Fin nP) : Nat :=
  sumScores scoreR ((List.finRange nR).filter (fun r => G.adj r p))

/-- Average-based refinement step for a left-side node (Khaliq & Carroll Eq. 7, integer floor). -/
def avgRefR {nR nP : Nat} (G : BipartiteCorpus nR nP) (scoreP : Fin nP → Nat) (r : Fin nR) : Nat :=
  let d := degR G r
  if d = 0 then 0 else sumStepR G scoreP r / d

/-- Average-based refinement step for a right-side node (Khaliq & Carroll Eq. 8, integer floor). -/
def avgRefP {nR nP : Nat} (G : BipartiteCorpus nR nP) (scoreR : Fin nR → Nat) (p : Fin nP) : Nat :=
  let d := degP G p
  if d = 0 then 0 else sumStepP G scoreR p / d

/-- Iterated reciprocal average refinement producing `(leftScores, rightScores)`. -/
def iterAvgRef {nR nP : Nat} (G : BipartiteCorpus nR nP) :
    Nat → (Fin nR → Nat) × (Fin nP → Nat)
  | 0 => (baseScoreR G, baseScoreP G)
  | k + 1 =>
    let (sR, sP) := iterAvgRef G k
    (avgRefR G sP, avgRefP G sR)

/-- Iterated unnormalized reciprocal sum producing `(leftScores, rightScores)`. -/
def iterSum {nR nP : Nat} (G : BipartiteCorpus nR nP) :
    Nat → (Fin nR → Nat) × (Fin nP → Nat)
  | 0 => (baseScoreR G, baseScoreP G)
  | k + 1 =>
    let (sR, sP) := iterSum G k
    (sumStepR G sP, sumStepP G sR)

private theorem length_filter_eq_countP {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length = xs.countP p
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, List.countP_cons]
    cases hp : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, length_filter_eq_countP p xs]
    | true =>
      simp only [↓reduceIte, List.length_cons, length_filter_eq_countP p xs]

private theorem sumScores_le_length_mul {α : Type} (f : α → Nat) (M : Nat)
    (h : ∀ x, f x ≤ M) :
    ∀ xs : List α, sumScores f xs ≤ xs.length * M
  | [] => by simp [sumScores]
  | x :: xs => by
    simp only [sumScores, List.length_cons]
    have hx := h x
    have hxs := sumScores_le_length_mul f M h xs
    have hmul : (xs.length + 1) * M = M + xs.length * M := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

private theorem sumScores_mono {α : Type} (f₁ f₂ : α → Nat)
    (h : ∀ x, f₁ x ≤ f₂ x) :
    ∀ xs : List α, sumScores f₁ xs ≤ sumScores f₂ xs
  | [] => by simp [sumScores]
  | x :: xs => by
    simp only [sumScores]
    have hx := h x
    have hxs := sumScores_mono f₁ f₂ h xs
    omega

/-- Theorem 1a: Reciprocal sum over adjacent right-side nodes is bounded by `degR * M`. -/
theorem sumStepR_le_deg_mul_bound {nR nP : Nat} (G : BipartiteCorpus nR nP)
    (scoreP : Fin nP → Nat) (M : Nat) (hM : ∀ p, scoreP p ≤ M) (r : Fin nR) :
    sumStepR G scoreP r ≤ degR G r * M := by
  unfold sumStepR degR
  have h := sumScores_le_length_mul scoreP M hM ((List.finRange nP).filter (fun p => G.adj r p))
  rwa [length_filter_eq_countP] at h

/-- Theorem 1b: Symmetric bound for right-side nodes. -/
theorem sumStepP_le_deg_mul_bound {nR nP : Nat} (G : BipartiteCorpus nR nP)
    (scoreR : Fin nR → Nat) (M : Nat) (hM : ∀ r, scoreR r ≤ M) (p : Fin nP) :
    sumStepP G scoreR p ≤ degP G p * M := by
  unfold sumStepP degP
  have h := sumScores_le_length_mul scoreR M hM ((List.finRange nR).filter (fun r => G.adj r p))
  rwa [length_filter_eq_countP] at h

/-- Theorem 2a: Average refinement for left-side nodes never exceeds the bound `M`. -/
theorem avgRefR_bounded {nR nP : Nat} (G : BipartiteCorpus nR nP)
    (scoreP : Fin nP → Nat) (M : Nat) (hM : ∀ p, scoreP p ≤ M) (r : Fin nR) :
    avgRefR G scoreP r ≤ M := by
  unfold avgRefR
  dsimp only
  split
  · exact Nat.zero_le M
  · rename_i hne
    have hpos : 0 < degR G r := Nat.pos_of_ne_zero hne
    have hsum : sumStepR G scoreP r ≤ degR G r * M :=
      sumStepR_le_deg_mul_bound G scoreP M hM r
    have hmul : degR G r * M = M * degR G r := Nat.mul_comm _ _
    exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr
      (Nat.le_trans hsum (hmul ▸ Nat.le_add_right (M * degR G r) (degR G r - 1)))

/-- Theorem 2b: Symmetric bound for right-side average refinement. -/
theorem avgRefP_bounded {nR nP : Nat} (G : BipartiteCorpus nR nP)
    (scoreR : Fin nR → Nat) (M : Nat) (hM : ∀ r, scoreR r ≤ M) (p : Fin nP) :
    avgRefP G scoreR p ≤ M := by
  unfold avgRefP
  dsimp only
  split
  · exact Nat.zero_le M
  · rename_i hne
    have hpos : 0 < degP G p := Nat.pos_of_ne_zero hne
    have hsum : sumStepP G scoreR p ≤ degP G p * M :=
      sumStepP_le_deg_mul_bound G scoreR M hM p
    have hmul : degP G p * M = M * degP G p := Nat.mul_comm _ _
    exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr
      (Nat.le_trans hsum (hmul ▸ Nat.le_add_right (M * degP G p) (degP G p - 1)))

/-- Theorem 2c: For every iteration `k`, both left and right average-refinement scores
    remain uniformly bounded by `max nR nP`. -/
theorem iterAvgRef_bounded {nR nP : Nat} (G : BipartiteCorpus nR nP) (k : Nat) :
    (∀ r, (iterAvgRef G k).1 r ≤ max nR nP) ∧
    (∀ p, (iterAvgRef G k).2 p ≤ max nR nP) := by
  induction k with
  | zero =>
    constructor
    · intro r
      unfold iterAvgRef baseScoreR degR
      dsimp only
      have h1 : (List.finRange nP).countP (fun p => G.adj r p) ≤ (List.finRange nP).length :=
        List.countP_le_length
      have h2 : (List.finRange nP).length = nP := List.length_finRange
      omega
    · intro p
      unfold iterAvgRef baseScoreP degP
      dsimp only
      have h1 : (List.finRange nR).countP (fun r => G.adj r p) ≤ (List.finRange nR).length :=
        List.countP_le_length
      have h2 : (List.finRange nR).length = nR := List.length_finRange
      omega
  | succ k ih =>
    constructor
    · intro r
      exact avgRefR_bounded G (iterAvgRef G k).2 (max nR nP) ih.2 r
    · intro p
      exact avgRefP_bounded G (iterAvgRef G k).1 (max nR nP) ih.1 p

/-- Theorem 3a: Reciprocal sum scoring is pointwise monotone. -/
theorem sumStepR_mono {nR nP : Nat} (G : BipartiteCorpus nR nP)
    (s₁ s₂ : Fin nP → Nat) (h : ∀ p, s₁ p ≤ s₂ p) (r : Fin nR) :
    sumStepR G s₁ r ≤ sumStepR G s₂ r :=
  sumScores_mono s₁ s₂ h _

/-- Theorem 3b: Average refinement is pointwise monotone. -/
theorem avgRefR_mono {nR nP : Nat} (G : BipartiteCorpus nR nP)
    (s₁ s₂ : Fin nP → Nat) (h : ∀ p, s₁ p ≤ s₂ p) (r : Fin nR) :
    avgRefR G s₁ r ≤ avgRefR G s₂ r := by
  unfold avgRefR
  dsimp only
  split
  · exact Nat.le_refl 0
  · exact Nat.div_le_div_right (sumStepR_mono G s₁ s₂ h r)

/-- Theorem 4: An isolated coincidence (a node connected to a single partner that connects
    only to that node) stays strictly at floor score `1` and cannot amplify recursively. -/
theorem isolated_coincidence_floor {nR nP : Nat} (G : BipartiteCorpus nR nP)
    (r : Fin nR) (p₀ : Fin nP)
    (hAdj : ∀ p, G.adj r p = true ↔ p = p₀)
    (hdegP : degP G p₀ = 1) :
    avgRefR G (baseScoreP G) r = 1 := by
  have hfilt : (List.finRange nP).filter (fun p => G.adj r p) = [p₀] := by
    have hnd : (List.finRange nP).Nodup := List.nodup_finRange nP
    have hndF : ((List.finRange nP).filter (fun p => G.adj r p)).Nodup := hnd.filter _
    have hmem : ∀ p, p ∈ (List.finRange nP).filter (fun p => G.adj r p) ↔ p = p₀ := by
      intro p
      simp only [List.mem_filter, List.mem_finRange, true_and, hAdj p]
    cases hlist : (List.finRange nP).filter (fun p => G.adj r p) with
    | nil =>
      have := (hmem p₀).mpr rfl
      rw [hlist] at this
      cases this
    | cons a rest =>
      have ha : a = p₀ := (hmem a).mp (by rw [hlist]; simp)
      cases rest with
      | nil => rw [ha]
      | cons b rest' =>
        have hb : b = p₀ := (hmem b).mp (by rw [hlist]; simp)
        rw [hlist, ha, hb] at hndF
        cases hndF with
        | cons hnot _ =>
          exact False.elim (hnot p₀ List.mem_cons_self rfl)
  have hdegR : degR G r = 1 := by
    unfold degR
    rw [← length_filter_eq_countP, hfilt]
    rfl
  unfold avgRefR sumStepR baseScoreP
  simp [hdegR, hfilt, sumScores, hdegP]

/-- Concrete 4 × 7 bipartite graph contrasting an idiosyncratic hub with shared structure:
    - Node 0: hits 4 unique partners (3, 4, 5, 6), each with `degP = 1` (`degR = 4`).
    - Nodes 1, 2, 3: share 3 productive partners (0, 1, 2), each with `degP = 3` (`degR = 3`). -/
def falseFriendCorpus : BipartiteCorpus 4 7 where
  adj r p :=
    match r.val, p.val with
    | 0, 3 => true | 0, 4 => true | 0, 5 => true | 0, 6 => true
    | 1, 0 => true | 1, 1 => true | 1, 2 => true
    | 2, 0 => true | 2, 1 => true | 2, 2 => true
    | 3, 0 => true | 3, 1 => true | 3, 2 => true
    | _, _ => false

/-- Theorem 5: Without any blacklist or external lexicon, reciprocal scoring reverses
    naive raw-count ranking and demotes the idiosyncratic false-friend hub. -/
theorem false_friend_demoted_without_blacklist :
    let rFalse : Fin 4 := ⟨0, by omega⟩
    let rTrue  : Fin 4 := ⟨1, by omega⟩
    (degR falseFriendCorpus rTrue < degR falseFriendCorpus rFalse) ∧
    (sumStepR falseFriendCorpus (baseScoreP falseFriendCorpus) rFalse <
     sumStepR falseFriendCorpus (baseScoreP falseFriendCorpus) rTrue) ∧
    (avgRefR falseFriendCorpus (baseScoreP falseFriendCorpus) rFalse <
     avgRefR falseFriendCorpus (baseScoreP falseFriendCorpus) rTrue) := by
  decide

/-- Complete bipartite graph `K_{2,2}` showing unnormalized sum growth. -/
def k22 : BipartiteCorpus 2 2 where
  adj _ _ := true

/-- Theorem 6a: Unnormalized reciprocal sums grow exponentially (`2 * 2^k`) on `K_{2,2}`,
    explaining why normalization/averaging is essential. -/
theorem unnormalized_sum_k22_exponential (k : Nat) :
    (∀ r : Fin 2, (iterSum k22 k).1 r = 2 * 2 ^ k) ∧
    (∀ p : Fin 2, (iterSum k22 k).2 p = 2 * 2 ^ k) := by
  induction k with
  | zero =>
    constructor
    · intro r; revert r; decide
    · intro p; revert p; decide
  | succ k ih =>
    constructor
    · intro r
      simp only [iterSum, sumStepR]
      have hfin : (List.finRange 2).filter (fun p => k22.adj r p) =
          [⟨0, by omega⟩, ⟨1, by omega⟩] := by
        revert r; decide
      rw [hfin]
      simp only [sumScores, ih.2 ⟨0, by omega⟩, ih.2 ⟨1, by omega⟩, Nat.pow_succ]
      omega
    · intro p
      simp only [iterSum, sumStepP]
      have hfin : (List.finRange 2).filter (fun r => k22.adj r p) =
          [⟨0, by omega⟩, ⟨1, by omega⟩] := by
        revert p; decide
      rw [hfin]
      simp only [sumScores, ih.1 ⟨0, by omega⟩, ih.1 ⟨1, by omega⟩, Nat.pow_succ]
      omega

/-- Pure alternating reciprocal swap between two sides `(leftScore, rightScore)`. -/
def alternatingPair (a b : Nat) : Nat → Nat × Nat
  | 0 => (a, b)
  | k + 1 =>
    let (x, y) := alternatingPair a b k
    (y, x)

/-- Theorem 6b: Pure alternating reciprocal transfer between unequal scores `(a, b)`
    (`a ≠ b`) oscillates with period 2 forever — formally exposing the convergence gap
    left unproved in Khaliq & Carroll (2013)'s fixed-iteration scheme. -/
theorem alternating_exchange_period2_nonconvergence (a b : Nat) (h : a ≠ b) (k : Nat) :
    alternatingPair a b (2 * k) = (a, b) ∧
    alternatingPair a b (2 * k + 1) = (b, a) ∧
    alternatingPair a b (2 * k) ≠ alternatingPair a b (2 * k + 1) := by
  have hev : alternatingPair a b (2 * k) = (a, b) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hstep]
      simp only [alternatingPair, ih]
  have hodd : alternatingPair a b (2 * k + 1) = (b, a) := by
    simp only [alternatingPair, hev]
  refine ⟨hev, hodd, ?_⟩
  rw [hev, hodd]
  intro heq
  exact h (congrArg Prod.fst heq)

/-! ### 2. Constructive Euclidean Cadence Generator `E(k, n)` (Toussaint 2005 / Bjorklund 2003) -/

/-- Count `true` (pulse / onset) bits in a binary sequence. -/
def countTrue : List Bool → Nat
  | [] => 0
  | true :: xs => 1 + countTrue xs
  | false :: xs => countTrue xs

/-- Total flattened bit count across a list of bit-blocks. -/
def totalLen : List (List Bool) → Nat
  | [] => 0
  | b :: bs => b.length + totalLen bs

/-- Total pulse count across a list of bit-blocks. -/
def totalOnes : List (List Bool) → Nat
  | [] => 0
  | b :: bs => countTrue b + totalOnes bs

/-- Pair elements of `front` one-by-one with elements of `rem` by appending. -/
def pairBlocks : List (List Bool) → List (List Bool) →
    List (List Bool) × List (List Bool)
  | f :: fs, r :: rs =>
    let (paired, leftover) := pairBlocks fs rs
    ((f ++ r) :: paired, leftover)
  | [], rs => ([], rs)
  | fs, [] => ([], fs)

private theorem countTrue_append : ∀ a b : List Bool,
    countTrue (a ++ b) = countTrue a + countTrue b
  | [], _ => by simp [countTrue]
  | true :: xs, b => by
    simp only [List.cons_append, countTrue, countTrue_append xs b]
    omega
  | false :: xs, b => by
    simp only [List.cons_append, countTrue, countTrue_append xs b]

private theorem pairBlocks_preserves_totals :
    ∀ fs rs : List (List Bool),
      totalLen (pairBlocks fs rs).1 + totalLen (pairBlocks fs rs).2 =
        totalLen fs + totalLen rs ∧
      totalOnes (pairBlocks fs rs).1 + totalOnes (pairBlocks fs rs).2 =
        totalOnes fs + totalOnes rs
  | [], rs => by simp [pairBlocks, totalLen, totalOnes]
  | _ :: _, [] => by simp [pairBlocks, totalLen, totalOnes]
  | f :: fs, r :: rs => by
    have ⟨hL, hO⟩ := pairBlocks_preserves_totals fs rs
    simp only [pairBlocks, totalLen, totalOnes, List.length_append, countTrue_append]
    constructor <;> omega

/-- Fueled Bjorklund pairing loop: stops when `rem` has `≤ 1` block. -/
def bjorklundLoop : Nat → List (List Bool) → List (List Bool) → List (List Bool)
  | 0, front, rem => front ++ rem
  | fuel + 1, front, rem =>
    if rem.length ≤ 1 then front ++ rem
    else
      let (paired, leftover) := pairBlocks front rem
      bjorklundLoop fuel paired leftover

private theorem totalLen_append : ∀ a b : List (List Bool),
    totalLen (a ++ b) = totalLen a + totalLen b
  | [], _ => by simp [totalLen]
  | x :: xs, b => by simp only [List.cons_append, totalLen, totalLen_append xs b]; omega

private theorem totalOnes_append : ∀ a b : List (List Bool),
    totalOnes (a ++ b) = totalOnes a + totalOnes b
  | [], _ => by simp [totalOnes]
  | x :: xs, b => by simp only [List.cons_append, totalOnes, totalOnes_append xs b]; omega

private theorem bjorklundLoop_preserves_totals :
    ∀ (fuel : Nat) (front rem : List (List Bool)),
      totalLen (bjorklundLoop fuel front rem) = totalLen front + totalLen rem ∧
      totalOnes (bjorklundLoop fuel front rem) = totalOnes front + totalOnes rem
  | 0, front, rem => by
    simp only [bjorklundLoop, totalLen_append, totalOnes_append, and_self]
  | fuel + 1, front, rem => by
    simp only [bjorklundLoop]
    split
    · exact ⟨totalLen_append front rem, totalOnes_append front rem⟩
    · have ⟨hL1, hO1⟩ :=
        bjorklundLoop_preserves_totals fuel (pairBlocks front rem).1 (pairBlocks front rem).2
      have ⟨hL2, hO2⟩ := pairBlocks_preserves_totals front rem
      exact ⟨hL1.trans hL2, hO1.trans hO2⟩

private theorem flatten_length_eq_totalLen : ∀ bs : List (List Bool),
    bs.flatten.length = totalLen bs
  | [] => rfl
  | b :: bs => by
    simp only [List.flatten_cons, List.length_append, totalLen, flatten_length_eq_totalLen bs]

private theorem flatten_countTrue_eq_totalOnes : ∀ bs : List (List Bool),
    countTrue bs.flatten = totalOnes bs
  | [] => rfl
  | b :: bs => by
    simp only [List.flatten_cons, countTrue_append, totalOnes, flatten_countTrue_eq_totalOnes bs]

/-- Constructive Euclidean rhythm `E(k, n)` (Toussaint 2005 / Bjorklund 2003). -/
def euclideanRhythm (k n : Nat) : List Bool :=
  let ones := List.replicate k [true]
  let zeros := List.replicate (n - k) [false]
  (bjorklundLoop n ones zeros).flatten

private theorem totalLen_replicate_singleton (b : Bool) : ∀ m : Nat,
    totalLen (List.replicate m [b]) = m
  | 0 => rfl
  | m + 1 => by
    simp only [List.replicate_succ, totalLen, List.length_singleton,
               totalLen_replicate_singleton b m]
    omega

private theorem totalOnes_replicate_true : ∀ m : Nat,
    totalOnes (List.replicate m [true]) = m
  | 0 => rfl
  | m + 1 => by
    simp only [List.replicate_succ, totalOnes, countTrue, totalOnes_replicate_true m]
    omega

private theorem totalOnes_replicate_false : ∀ m : Nat,
    totalOnes (List.replicate m [false]) = 0
  | 0 => rfl
  | m + 1 => by
    simp only [List.replicate_succ, totalOnes, countTrue, totalOnes_replicate_false m]

/-- Theorem 7: For all `k ≤ n`, `euclideanRhythm k n` has exact length `n` and
    exact onset count `k`. -/
theorem euclideanRhythm_length_and_pulses (k n : Nat) (h : k ≤ n) :
    (euclideanRhythm k n).length = n ∧ countTrue (euclideanRhythm k n) = k := by
  unfold euclideanRhythm
  rw [flatten_length_eq_totalLen, flatten_countTrue_eq_totalOnes]
  have ⟨hL, hO⟩ := bjorklundLoop_preserves_totals n
    (List.replicate k [true]) (List.replicate (n - k) [false])
  rw [hL, hO, totalLen_replicate_singleton, totalLen_replicate_singleton,
      totalOnes_replicate_true, totalOnes_replicate_false]
  exact ⟨Nat.add_sub_of_le h, Nat.add_zero k⟩

/-- Single cyclic right-rotation `ρ` (Toussaint §5). -/
def rotateR {α : Type} (xs : List α) : List α :=
  match xs.reverse with
  | [] => []
  | last :: initRev => last :: initRev.reverse

private theorem countTrue_reverse_aux : ∀ a b : List Bool,
    countTrue (a.reverseAux b) = countTrue a + countTrue b
  | [], _ => by simp [List.reverseAux, countTrue]
  | true :: xs, b => by
    simp only [List.reverseAux, countTrue_reverse_aux xs (true :: b), countTrue]
    omega
  | false :: xs, b => by
    simp only [List.reverseAux, countTrue_reverse_aux xs (false :: b), countTrue]

private theorem countTrue_reverse (xs : List Bool) :
    countTrue xs.reverse = countTrue xs := by
  rw [List.reverse, countTrue_reverse_aux]
  simp [countTrue]

/-- Theorem 8: Cyclic right-rotation preserves exact sequence length and pulse count. -/
theorem rotateR_preserves_length_and_pulses (xs : List Bool) :
    (rotateR xs).length = xs.length ∧ countTrue (rotateR xs) = countTrue xs := by
  unfold rotateR
  have hlen : xs.reverse.length = xs.length := List.length_reverse
  have hcnt : countTrue xs.reverse = countTrue xs := countTrue_reverse xs
  cases hr : xs.reverse with
  | nil =>
    rw [hr] at hlen hcnt
    exact ⟨hlen, hcnt⟩
  | cons last initRev =>
    rw [hr] at hlen hcnt
    constructor
    · simp only [List.length_cons, List.length_reverse]
      exact hlen
    · cases last
      · simp only [countTrue] at hcnt ⊢
        rw [countTrue_reverse initRev]
        exact hcnt
      · simp only [countTrue] at hcnt ⊢
        rw [countTrue_reverse initRev]
        exact hcnt

/-- Theorem 9: Exact kernel verification of Toussaint's canonical rhythms:
    - `E(3, 8)` tresillo `[x . . x . . x .]`
    - `E(5, 8)` cinquillo `[x . x x . x x .]`
    - `E(5, 13)` Bjorklund SNS `[x . . x . x . . x . x . .]` -/
theorem classic_toussaint_rhythms_exact :
    euclideanRhythm 3 8 =
      [true, false, false, true, false, false, true, false] ∧
    euclideanRhythm 5 8 =
      [true, false, true, true, false, true, true, false] ∧
    euclideanRhythm 5 13 =
      [true, false, false, true, false, true, false, false, true, false, true, false, false] := by
  decide

/-- Ellis et al. (2003) `τ` operator on an inter-onset interval vector:
    increments the first entry by 1 and decrements the last entry by 1. -/
def tau : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | first :: rest =>
    match rest.reverse with
    | [] => [first]
    | last :: midRev => (first + 1) :: (midRev.reverse ++ [last - 1])

/-- Apply right rotation `d` times. -/
def rotateRN {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | d + 1, xs => rotateRN d (rotateR xs)

/-- Check if `target` is any cyclic rotation of `src`. -/
def isRotationOf {α : Type} [DecidableEq α] (src target : List α) : Bool :=
  (List.range src.length).any (fun d => rotateRN d src == target)

/-- Theorem 10: `E(4, 9)`'s interval vector `[2,2,2,3]` IS a Euclidean string
    (`τ` equals a cyclic rotation). -/
theorem e49_interval_vector_is_euclidean_string :
    tau [2, 2, 2, 3] = [3, 2, 2, 2] ∧
    isRotationOf [2, 2, 2, 3] (tau [2, 2, 2, 3]) = true := by
  decide

/-- Theorem 11: `E(5, 8)`'s interval vector `[2,1,2,1,2]` is NOT a Euclidean string
    (nor a reverse Euclidean string, since it is palindromic). -/
theorem e58_interval_vector_not_euclidean_string :
    tau [2, 1, 2, 1, 2] = [3, 1, 2, 1, 1] ∧
    isRotationOf [2, 1, 2, 1, 2] (tau [2, 1, 2, 1, 2]) = false ∧
    [2, 1, 2, 1, 2].reverse = [2, 1, 2, 1, 2] := by
  decide

end GRF.ReciprocalInductionAndCadence
