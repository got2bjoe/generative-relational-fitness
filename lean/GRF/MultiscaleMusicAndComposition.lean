/-
  GRF/MultiscaleMusicAndComposition.lean

  Phase X (Multiscale Compositional Hardening — Stage 1 Independent Mathematics):
  ZERO GRF.* imports; 0 `Classical.choice`.

  Independently reconstructs established mathematical musicology at whole-phrase,
  modulation, jazz form, and polymetric counterpoint scales directly from primary sources:
    1. Martin Rohrmeier (2011), *Towards a generative syntax of tonal harmony*,
       J. Math. Music 5(1), 35–53 (§§3.1–3.2.3, Rules 1–16, §5 Fig. 3 Bach chorale
       "Ermuntre Dich, mein schwacher Geist" mm. 1–4 pivot modulation G maj → D maj,
       and §6 p. 50 Markovian key-binding failure).
    2. Martin Rohrmeier (2020), *The Syntax of Jazz Harmony: Diatonic Tonality, Phrase
       Structure, and Form*, Music Theory & Analysis 7(1), §§3.1–3.2.2 Eq. (18)
       (tritone keyframe exchange licensing continued ii–V elaboration vs. stranded
       surface substitution) & §4.1 Fig. 7 (Ellington "Satin Doll" A-section non-local
       subtree adjacency `D7 – A♭m7`).
    3. Non-hierarchical polymetric & Euclidean counterpoint (`3:4` over cycle 12 and
       interlocking `E(3,8)` + `E(5,8)`), following Toussaint (2005) and Bjorklund (2003),
       proving mutual non-subsumption across voices
       as a direct counterbalance to tonal tree dominance (Rohrmeier et al. 2015).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.MultiscaleMusicAndComposition

/-! ### 1. Rohrmeier (2011) Tonal Syntax, Key Casting `ψ`, and Pivot Overlap -/

/-- Tonal key contexts relevant to the Bach chorale & Jazz examples. -/
inductive TonalKey where
  | gMaj
  | dMaj
  | cMaj
  | gbMaj
  deriving DecidableEq, Repr

/-- Rohrmeier (2011) §3.2 functional regions `R = {TR, SR, DR}`. -/
inductive FuncReg where
  | TR
  | SR
  | DR
  deriving DecidableEq, Repr

/-- Rohrmeier (2011) §3.2 functional terms `F = {t, s, d, tp, sp, dp, tcp}`. -/
inductive FuncTerm where
  | t
  | s
  | d
  | tp
  | sp
  | dp
  | tcp
  deriving DecidableEq, Repr

/-- Rohrmeier (2011) Eq. (15) type-casting map `ψ : F → K → K` sending a non-tonic
    functional term in parent key `k` to its local tonic key. -/
def psiKey (f : FuncTerm) (k : TonalKey) : TonalKey :=
  match f, k with
  | .d,  .gMaj  => .dMaj
  | .s,  .dMaj  => .gMaj
  | .d,  .cMaj  => .gMaj
  | .s,  .gMaj  => .cMaj
  | _,   k0     => k0

/-- Scale-degree realization of `(func, key)` for concrete Bach-chorale chord roots:
    pitch classes in `Fin 12` (`G=7, A=9, D=2, C=0, Ab=8, Db=1, E=4, Gb=6`). -/
def realizeRootPC (k : TonalKey) (f : FuncTerm) : Nat :=
  match k, f with
  | .gMaj, .t => 7   -- G major
  | .gMaj, .s => 0   -- C major
  | .gMaj, .d => 2   -- D major
  | .dMaj, .t => 2   -- D major
  | .dMaj, .s => 7   -- G major (pivot!)
  | .dMaj, .d => 9   -- A major
  | .cMaj, .t => 0   -- C major
  | .cMaj, .d => 7   -- G major
  | .gbMaj, .t => 6  -- Gb major
  | .gbMaj, .s => 11 -- B / Cb
  | .gbMaj, .d => 1  -- Db major
  | _, _ => 0

/-- Rohrmeier (2011) §3.2 derivation tree over key-indexed categories. -/
inductive RohrmeierTree where
  | leaf (k : TonalKey) (f : FuncTerm) : RohrmeierTree
  | expandTR_DRt (k : TonalKey) (dr : RohrmeierTree) : RohrmeierTree         -- Rule (4)
  | expandDR_SRd (k : TonalKey) (sr : RohrmeierTree) : RohrmeierTree         -- Rule (5)
  | prolongTR_TR (k : TonalKey) (l r : RohrmeierTree) : RohrmeierTree        -- Rule (7)
  | modulate (f : FuncTerm) (parentK : TonalKey) (sub : RohrmeierTree) : RohrmeierTree -- Rule (15)

/-- Ordered yield of `(key, function, rootPC)` tokens from a derivation tree. -/
def treeYield : RohrmeierTree → List (TonalKey × FuncTerm × Nat)
  | .leaf k f => [(k, f, realizeRootPC k f)]
  | .expandTR_DRt k dr => treeYield dr ++ [(k, .t, realizeRootPC k .t)]
  | .expandDR_SRd k sr => treeYield sr ++ [(k, .d, realizeRootPC k .d)]
  | .prolongTR_TR _ l r => treeYield l ++ treeYield r
  | .modulate _ _ sub => treeYield sub

/-- Phrase 1 & 2 of Bach's chorale *Ermuntre Dich, mein schwacher Geist*, mm. 1–4
    (Rohrmeier 2011 Fig. 3, pp. 44–45): Phrase 1 closes `D → G` in `G maj` (`yield [2, 7]`),
    Phrase 2 modulates via `ψ(.d, .gMaj) = .dMaj` with subdominant `s` (`G`, pc `7`),
    dominant `d` (`A`, pc `9`), and tonic `t` (`D`, pc `2`) (`yield [7, 9, 2]`).
    When fused at the shared pivot chord `G` (`pc = 7`), the true musical surface has 4
    harmonic events `[D(2), G(7), A(9), D(2)]`, NOT 5! -/
def bachPhrase1Tree : RohrmeierTree :=
  .expandTR_DRt .gMaj (.leaf .gMaj .d)

def bachPhrase2Tree : RohrmeierTree :=
  .modulate .d .gMaj
    (.expandTR_DRt (psiKey .d .gMaj)
      (.expandDR_SRd (psiKey .d .gMaj) (.leaf (psiKey .d .gMaj) .s)))

/-- Combined strict-tree concatenation produces 5 leaves (duplicating pivot `G = 7`),
    whereas the actual pivot-fused chorale cadence has 4 surface positions `[2, 7, 9, 2]`. -/
def bachCombinedTree : RohrmeierTree :=
  .prolongTR_TR .gMaj bachPhrase1Tree bachPhrase2Tree

/-- Disjoint binary constituency tree over `Fin 4` surface positions `[0, 1, 2, 3]`:
    each leaf claims exactly one surface index `i : Fin 4` and assigns one `(key, func)` role,
    so any disjoint binary tree without shared leaves has at most 1 assignment per index. -/
def AssignedRole := TonalKey × FuncTerm

/-- A disjoint single-tree surface labeling assigns at most ONE `(TonalKey × FuncTerm)`
    to each surface event index `i : Fin 4`. -/
def SingleTreeLabeling := Fin 4 → AssignedRole

/-- Concrete Bach chorale pivot requirement: at event index `1` (the `G` pivot chord),
    the analysis requires BOTH `(.gMaj, .t)` (closing Phrase 1) AND `(.dMaj, .s)`
    (initiating Phrase 2's `SR → d → t` cadence). -/
def SatisfiesPivotDualRole (L : SingleTreeLabeling) : Prop :=
  L ⟨1, by decide⟩ = (.gMaj, .t) ∧ L ⟨1, by decide⟩ = (.dMaj, .s)

/-- Theorem X-MS.1 (Rohrmeier 2011 Pivot Overlap Obstruction — `0` axioms):
    1. Disjoint `bachCombinedTree` yields 5 leaves (duplicating `(G, 7)` across two subtrees);
    2. Phrase 1 ends on `(.gMaj, .t, 7)` while Phrase 2 begins on `(.dMaj, .s, 7)` (same pitch
       root `7` = G major triad, distinct functional keys);
    3. NO single disjoint leaf labeling `L : Fin 4 → TonalKey × FuncTerm` can assign both
       required roles to surface index `1` without breaking single-label tree disjointness. -/
theorem x_ms_rohrmeier_pivot_overlap_breaks_single_tree :
    (treeYield bachCombinedTree).length = 5 ∧
    treeYield bachPhrase1Tree = [(.gMaj, .d, 2), (.gMaj, .t, 7)] ∧
    treeYield bachPhrase2Tree = [(.dMaj, .s, 7), (.dMaj, .d, 9), (.dMaj, .t, 2)] ∧
    (∀ L : SingleTreeLabeling, ¬ SatisfiesPivotDualRole L) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro L ⟨hG, hD⟩
  have heq : ((.gMaj, .t) : TonalKey × FuncTerm) = (.dMaj, .s) := hG.symm.trans hD
  exact TonalKey.noConfusion (Prod.mk.inj heq).1

/-! ### 2. Rohrmeier (2020) Jazz Eq. (18) Tritone Keyframe Exchange & "Satin Doll" -/

/-- Scale-degree categories in Jazz harmony (Rohrmeier 2020 §§3.1–3.2.2). -/
inductive JazzDeg where
  | degI
  | degII
  | degIV
  | degV
  | degFlatII   -- surface `♭II` with NO diatonic preparatory grammar role in key `Y`
  deriving DecidableEq, Repr

/-- Whether `X` admits recursive diatonic `ii → V` preparation (`Prep/X`) in a diatonic keyframe
    (Rohrmeier 2020 §3.2.2 pp. 21–22): `degFlatII` cannot be further diatonically prepared,
    whereas retaining `degV` under tritone keyframe shift `Y ↦ ♭V/Y` keeps `degII → degV` alive! -/
def admitsDiatonicPrep : JazzDeg → Bool
  | .degI => true
  | .degV => true
  | .degII => true
  | .degIV => true
  | .degFlatII => false

/-- Surface vs. keyframe result of tritone substitution on `V/X` in key `Y` (`Fin 12` root):
    - Naive surface rule shifts root by `+6` (`V = 7 ↦ Db = 1`), tagging it `.degFlatII` in `Y`;
    - Rohrmeier Eq. (18) shifts the **keyframe** by `+6` (`C=0 ↦ Gb=6`), preserving `.degV`! -/
def naiveSurfaceTritoneSub (rootPC : Nat) : (JazzDeg × Nat × Nat) :=
  (.degFlatII, (rootPC + 6) % 12, 0) -- remains in key `0` (C maj), loses `.degV` role

def rohr2020KeyframeTritoneSub (rootPC keyPC : Nat) : (JazzDeg × Nat × Nat) :=
  let newKey := (keyPC + 6) % 12
  (.degV, (rootPC + 6) % 12, newKey)

/-- Seven-chord surface reduction of Duke Ellington's *"Satin Doll"* A-section
    (Rohrmeier 2020 §4.1 Fig. 7, p. 24): `[Em7, A7, Am7, D7, Abm7, Db7, Cmaj7]`,
    tagged by `(chordIdx, keyframePC)` showing adjacent surface chords `D7` (idx 3, key `G=7`)
    and `Abm7` (idx 4, key `Gb=6`) originate in different deep-structure subtrees. -/
def satinDollTreeKeys : List (Nat × Nat) :=
  [(4, 2), (9, 2), (9, 7), (2, 7), (8, 6), (1, 6), (0, 0)]

/-- Memoryless adjacent root-bigram drift allowed if long-distance tree binding is dropped
    (Rohrmeier 2011 §6 p. 50: `C – E7 – A – C# – F#` locally follows fifths without tonal closure). -/
def localRootStepValid (pc1 pc2 : Nat) : Bool :=
  (pc1 + 5) % 12 == pc2 || (pc1 + 8) % 12 == pc2 || (pc1 + 4) % 12 == pc2

/-! ### 3. Non-Hierarchical Interlocking Polyrhythm & Euclidean Counterpoint -/

/-- Cyclic `3:4` polymeter over 12 pulses (`Fin 12`): Voice 3 strikes every 4 ticks `{0,4,8}`,
    Voice 4 strikes every 3 ticks `{0,3,6,9}`. -/
def pulse3 (t : Fin 12) : Bool := t.val % 4 == 0
def pulse4 (t : Fin 12) : Bool := t.val % 3 == 0

/-- Classic interlocking Bjorklund–Toussaint Euclidean rhythms `E(3,8)` and `E(5,8)`
    (onsets complementary at indices `{1,2,4,6}` vs `{0,3,5,7}` or standard shifted forms). -/
def euc3_8 (t : Fin 8) : Bool := t.val == 0 || t.val == 3 || t.val == 6
def euc5_8 (t : Fin 8) : Bool := t.val == 0 || t.val == 2 || t.val == 4 || t.val == 5 || t.val == 7

/-- Theorem X-MS.2 (Rohrmeier 2020 Keyframe Rule 18 & Non-Hierarchical Polyrhythm — `0` axioms):
    1. Naive `♭II` surface substitution blocks recursive diatonic preparation (`false`), whereas
       Rohrmeier Eq. (18) tritone keyframe exchange preserves dominant eligibility (`true`, same
       surface root `1` = `D♭` in `G♭` keyframe);
    2. In *"Satin Doll"*, adjacent chords index `3` (`D7`, root `2`) and `4` (`A♭m7`, root `8`)
       have distinct governing tonal keyframes (`7 ≠ 6`);
    3. Local adjacent step acceptance validates `C(0) → E(4) → A(9) → C#(1) → F#(6)` despite
       losing return to initial tonic `C(0)`;
    4. Neither `pulse3` nor `pulse4` subsumes the other on `Fin 12`, and neither `euc3_8` nor
       `euc5_8` subsumes the other on `Fin 8` (mutual non-hierarchical complementarity). -/
theorem x_ms_jazz_nested_prep_and_nonhierarchical_polyrhythm :
    (admitsDiatonicPrep (naiveSurfaceTritoneSub 7).1 = false ∧
     admitsDiatonicPrep (rohr2020KeyframeTritoneSub 7 0).1 = true ∧
     (naiveSurfaceTritoneSub 7).2.1 = (rohr2020KeyframeTritoneSub 7 0).2.1 ∧
     (rohr2020KeyframeTritoneSub 7 0).2.2 = 6) ∧
    (satinDollTreeKeys.length = 7 ∧
     (satinDollTreeKeys.getD 3 (0, 0)).2 = 7 ∧
     (satinDollTreeKeys.getD 4 (0, 0)).2 = 6) ∧
    (localRootStepValid 0 4 = true ∧ localRootStepValid 4 9 = true ∧
     localRootStepValid 9 1 = true ∧ localRootStepValid 1 6 = true) ∧
    ((∃ t : Fin 12, pulse3 t = true ∧ pulse4 t = false) ∧
     (∃ t : Fin 12, pulse4 t = true ∧ pulse3 t = false)) ∧
    ((∃ t : Fin 8, euc3_8 t = true ∧ euc5_8 t = false) ∧
     (∃ t : Fin 8, euc5_8 t = true ∧ euc3_8 t = false)) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · constructor
    · exact ⟨⟨4, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨3, by decide⟩, rfl, rfl⟩
  · constructor
    · exact ⟨⟨3, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl, rfl⟩

end GRF.MultiscaleMusicAndComposition
