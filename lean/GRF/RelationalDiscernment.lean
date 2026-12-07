/-
  GRF/RelationalDiscernment.lean

  Phase V4 — Endogenous Boundaries, Disjunctive Dependency & Co-Constitution (CE46).

  Addresses the boundary-selection problem (Phases I–J, U3): separates possible, necessary,
  redundant, reciprocal, asymmetric, and participation-transformed dependencies without
  stipulating external observers or moral labels; refutes naive `MayEnable` closure over
  redundant supports (CE46); and demonstrates joint co-constitution of operational identity,
  endogenous boundary, and necessary dependency from a single raw participation relation.

  Proves constructively (`0` axioms / `0` `Classical.choice` throughout):
    1. `v4_six_way_dependency_distinction`:
       Universal implication `MustEnable → MayEnable`, strict separation of `RedundantPair`
       (`MayEnable ∧ ¬ MustEnable`), `RecipMust` vs `AsymMust`, and participation-induced
       shift from `MustEnable` to `RedundantPair`.
    2. Counterexample CE46 (`v4_ce46_naive_closure_over_inclusion_and_dynamic_boundary_shift`):
       On disjunctive redundant support `RedundSupport` (`n0` supported by `{n1}` OR `{n2}`),
       naive `MayEnable` marks BOTH `{n1, n2}` as essential even though `n0` survives deleting
       either `n1` or `n2` alone (requiring joint hitting set `{n1, n2}` to collapse); furthermore,
       participatory reconditioning shifts the necessary boundary from `{n0, n1}` to `{n0, n2}`.
    3. `v4_joint_identity_boundary_dependency_coconstitution`:
       From ONE unlabeled relation `RawRel`, simultaneously derives operational identity
       (`SameRole`), endogenous mutual boundary (`InMutualBoundary`), and necessary dependency
       (`RawMust`), proving role invariance and boundary separation (`{n0, n1}` vs `{n2, n3}`).

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

namespace GRF.RelationalDiscernment

/-- Disjunctive support system: `Supports v S` specifies when set `S` is a valid enabling support of `v`. -/
structure DisjEnabling (V : Type) where
  Supports : V → (V → Prop) → Prop

/-- Possible enabling: `u` belongs to at least one valid support of `v`. -/
def MayEnable {V : Type} (E : DisjEnabling V) (u v : V) : Prop :=
  ∃ S, E.Supports v S ∧ S u

/-- Necessary enabling: `v` has some support, and `u` belongs to EVERY valid support of `v`. -/
def MustEnable {V : Type} (E : DisjEnabling V) (u v : V) : Prop :=
  (∃ S, E.Supports v S) ∧ ∀ S, E.Supports v S → S u

/-- Redundant/interchangeable alternatives: `u1 ≠ u2` each sustain `v` without the other. -/
def RedundantPair {V : Type} (E : DisjEnabling V) (u1 u2 v : V) : Prop :=
  u1 ≠ u2 ∧
  (∃ S1, E.Supports v S1 ∧ S1 u1 ∧ ¬ S1 u2) ∧
  (∃ S2, E.Supports v S2 ∧ S2 u2 ∧ ¬ S2 u1)

/-- Reciprocal necessary constitution: `u` and `v` each necessarily enable the other. -/
def RecipMust {V : Type} (E : DisjEnabling V) (u v : V) : Prop :=
  MustEnable E u v ∧ MustEnable E v u

/-- Asymmetric necessary dependency: `u` necessarily enables `v`, while `v` never even possibly enables `u`. -/
def AsymMust {V : Type} (E : DisjEnabling V) (u v : V) : Prop :=
  MustEnable E u v ∧ ¬ MayEnable E v u

/-- Three-node carrier `{n0, n1, n2}` for disjunctive support & boundary-shift witnesses. -/
inductive Node3
  | n0
  | n1
  | n2

/-- Redundant support for `n0`: either singleton `{n1}` OR singleton `{n2}` suffices (`0` axioms). -/
inductive RedundSup : Node3 → (Node3 → Prop) → Prop
  | by1 : RedundSup .n0 (fun x => x = .n1)
  | by2 : RedundSup .n0 (fun x => x = .n2)

def redundSys : DisjEnabling Node3 where
  Supports := RedundSup

/-- Pre-reconditioning support: `n0` necessarily requires `{n1}`, while `n1` requires `{n0}` (reciprocal). -/
inductive PreSup : Node3 → (Node3 → Prop) → Prop
  | n0_by1 : PreSup .n0 (fun x => x = .n1)
  | n1_by0 : PreSup .n1 (fun x => x = .n0)

/-- Post-reconditioning support: `n0` shifts to require `{n2}` (asymmetric, since `n2` has empty need here). -/
inductive PostSup : Node3 → (Node3 → Prop) → Prop
  | n0_by2 : PostSup .n0 (fun x => x = .n2)

def preSys : DisjEnabling Node3 where Supports := PreSup
def postSys : DisjEnabling Node3 where Supports := PostSup

/-- V4.1 (`0` axioms — Six-Way Separation of Enabling Dependencies):
    1. `MustEnable → MayEnable` holds universally for every `DisjEnabling`;
    2. `RedundantPair` separates `MayEnable` from `MustEnable` cleanly (`redundSys`);
    3. `RecipMust` (`preSys`) separates from `AsymMust` (`postSys`);
    4. Participation shifts `n1`'s role from `MustEnable` (`preSys`) to excluded (`postSys`)
       or interchangeable (`redundSys`). -/
theorem v4_six_way_dependency_distinction :
    (∀ {V : Type} (E : DisjEnabling V) (u v : V), MustEnable E u v → MayEnable E u v) ∧
    (MayEnable redundSys .n1 .n0 ∧ MayEnable redundSys .n2 .n0 ∧
      ¬ MustEnable redundSys .n1 .n0 ∧ ¬ MustEnable redundSys .n2 .n0 ∧
      RedundantPair redundSys .n1 .n2 .n0) ∧
    (RecipMust preSys .n1 .n0 ∧ ¬ AsymMust preSys .n1 .n0) ∧
    (AsymMust postSys .n2 .n0 ∧ ¬ RecipMust postSys .n2 .n0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V E u v ⟨⟨S, hS⟩, hAll⟩
    exact ⟨S, hS, hAll S hS⟩
  · refine ⟨⟨_, .by1, rfl⟩, ⟨_, .by2, rfl⟩, ?_, ?_, ?_⟩
    · intro ⟨_, hAll⟩
      have hEq := hAll _ .by2
      cases hEq
    · intro ⟨_, hAll⟩
      have hEq := hAll _ .by1
      cases hEq
    · exact ⟨fun h => Node3.noConfusion h,
        ⟨_, .by1, rfl, fun h => Node3.noConfusion h⟩,
        ⟨_, .by2, rfl, fun h => Node3.noConfusion h⟩⟩
  · refine ⟨⟨⟨⟨_, .n0_by1⟩, fun _ h => by cases h; rfl⟩,
            ⟨⟨_, .n1_by0⟩, fun _ h => by cases h; rfl⟩⟩, ?_⟩
    rintro ⟨_, hNoMay⟩
    exact hNoMay ⟨_, .n1_by0, rfl⟩
  · refine ⟨⟨⟨⟨_, .n0_by2⟩, fun _ h => by cases h; rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨S, hS, _⟩; cases hS
    · rintro ⟨_, ⟨⟨S, hS⟩, _⟩⟩; cases hS

/-- Counterexample CE46 (`0` axioms — Naive Closure Over-Inclusion & Dynamic Boundary Migration):
    1. In `redundSys`, BOTH `n1` and `n2` lie in naive `MayEnable` closure, yet deleting `n1` alone
       still admits a valid support for `n0` (`by2`) and deleting `n2` alone still admits `by1`;
       only removing the joint hitting set `{n1, n2}` destroys support;
    2. Reconditioning `preSys ↦ postSys` shifts the necessary boundary of `n0` from `{n1}` to `{n2}`. -/
theorem v4_ce46_naive_closure_over_inclusion_and_dynamic_boundary_shift :
    ((MayEnable redundSys .n1 .n0 ∧ MayEnable redundSys .n2 .n0) ∧
     (∃ S, redundSys.Supports .n0 S ∧ ¬ S .n1) ∧
     (∃ S, redundSys.Supports .n0 S ∧ ¬ S .n2) ∧
     (¬ ∃ S, redundSys.Supports .n0 S ∧ ¬ S .n1 ∧ ¬ S .n2)) ∧
    ((MustEnable preSys .n1 .n0 ∧ ¬ MayEnable preSys .n2 .n0) ∧
     (MustEnable postSys .n2 .n0 ∧ ¬ MayEnable postSys .n1 .n0)) := by
  refine ⟨⟨⟨⟨_, .by1, rfl⟩, ⟨_, .by2, rfl⟩⟩,
    ⟨_, .by2, fun h => by cases h⟩,
    ⟨_, .by1, fun h => by cases h⟩,
    ?_⟩,
    ⟨⟨⟨⟨_, .n0_by1⟩, fun _ h => by cases h; rfl⟩, fun ⟨_, h, hx⟩ => by cases h <;> cases hx⟩,
     ⟨⟨⟨_, .n0_by2⟩, fun _ h => by cases h; rfl⟩, fun ⟨_, h, hx⟩ => by cases h <;> cases hx⟩⟩⟩
  rintro ⟨S, hS, hn1, hn2⟩
  cases hS
  · exact hn1 rfl
  · exact hn2 rfl

/-- Unlabeled 4-element carrier for simultaneous identity, boundary, and dependency co-constitution. -/
inductive Node4
  | n0
  | n1
  | n2
  | n3

/-- Raw enabling incidence `RawRel`: `{n0, n1}` mutually co-constitute (`n0 ↔ n1`), while `n2 → n3`
    forms an asymmetric one-way dependency tail. -/
inductive RawRel : Node4 → Node4 → Prop
  | m01 : RawRel .n0 .n1
  | m10 : RawRel .n1 .n0
  | tail23 : RawRel .n2 .n3

/-- Operational role equivalence derived solely from `RawRel`. -/
def SameRole (R : Node4 → Node4 → Prop) (u v : Node4) : Prop :=
  ∀ z, (R u z ↔ R v z) ∧ (R z u ↔ R z v)

/-- Endogenous mutual boundary derived solely from `RawRel`. -/
def InMutualBoundary (R : Node4 → Node4 → Prop) (u : Node4) : Prop :=
  ∃ v, u ≠ v ∧ R u v ∧ R v u

/-- Unique necessary dependency derived solely from `RawRel`. -/
def RawMust (R : Node4 → Node4 → Prop) (u v : Node4) : Prop :=
  R u v ∧ ∀ w, R w v → w = u

/-- V4.2 (`0` axioms — Simultaneous Co-Constitution of Identity, Boundary, and Dependency):
    From `RawRel` alone without pre-assigned labels:
    1. `InMutualBoundary RawRel` selects `{n0, n1}` and excludes `{n2, n3}`;
    2. `SameRole RawRel` leaves `InMutualBoundary` invariant and separates `{n0, n1}` from `{n2, n3}`
       (`¬ SameRole RawRel .n0 .n2`, `¬ SameRole RawRel .n0 .n3`, `¬ SameRole RawRel .n2 .n3`);
    3. `RawMust RawRel .n2 .n3` captures the asymmetric dependency tail while remaining outside
       the mutual boundary. -/
theorem v4_joint_identity_boundary_dependency_coconstitution :
    (InMutualBoundary RawRel .n0 ∧ InMutualBoundary RawRel .n1 ∧
      ¬ InMutualBoundary RawRel .n2 ∧ ¬ InMutualBoundary RawRel .n3) ∧
    (∀ u v, SameRole RawRel u v → (InMutualBoundary RawRel u ↔ InMutualBoundary RawRel v)) ∧
    (¬ SameRole RawRel .n0 .n2 ∧ ¬ SameRole RawRel .n0 .n3 ∧ ¬ SameRole RawRel .n2 .n3) ∧
    RawMust RawRel .n2 .n3 := by
  refine ⟨⟨⟨.n1, fun h => Node4.noConfusion h, .m01, .m10⟩,
          ⟨.n0, fun h => Node4.noConfusion h, .m10, .m01⟩,
          ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨.tail23, ?_⟩⟩
  · rintro ⟨v, _, h1, h2⟩; cases h1; cases h2
  · rintro ⟨v, _, h1, _⟩; cases h1
  · intro u v hSame
    constructor
    · rintro ⟨w, _, huw, hwu⟩
      have hvw : RawRel v w := (hSame w).1.mp huw
      have hwv : RawRel w v := (hSame w).2.mp hwu
      refine ⟨w, ?_, hvw, hwv⟩
      intro hEq
      subst hEq
      cases hvw
    · rintro ⟨w, _, hvw, hwv⟩
      have huw : RawRel u w := (hSame w).1.mpr hvw
      have hwu : RawRel w u := (hSame w).2.mpr hwv
      refine ⟨w, ?_, huw, hwu⟩
      intro hEq
      subst hEq
      cases huw
  · intro hSame
    have h := (hSame .n1).1.mp .m01
    cases h
  · intro hSame
    have h := (hSame .n1).1.mp .m01
    cases h
  · intro hSame
    have h := (hSame .n3).1.mp .tail23
    cases h
  · intro w hw
    cases hw
    rfl

end GRF.RelationalDiscernment
