/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/FiberBundle/Pullback.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.FiberBundle.Constructions
public import TauCeti.Topology.Constructions.Basic

/-!
# Pullbacks of fibre bundles

Seven facts about Mathlib's pullback bundle `f *ᵖ E`, whose fibre over `x` is the fibre of `E` over
`f x`, needed to pull back bundles with extra structure on their fibres or on their atlas.

* The fibres of `f *ᵖ E` carry the scalar operations and monoid actions on the fibres of `E`
  (`Bundle.Pullback.instSMul`, `Bundle.Pullback.instMulAction`), as Mathlib already does for
  module structures. This is what
  makes the pullback of a principal bundle again carry a right action on its fibres.
* The coordinate change between the pullbacks `e.pullback f` and `e'.pullback f` of two
  trivializations, over a point `x` with `f x` in the base set of `e`, is the coordinate change
  between `e` and `e'` over `f x` (`Bundle.Trivialization.coordChange_pullback`). This transfers
  regularity of the coordinate changes of `E` to those of `f *ᵖ E`.
* The canonical lift `Bundle.Pullback.lift f : TotalSpace F (f *ᵖ E) → TotalSpace F E` has range
  `(π F E) ⁻¹' Set.range f` and inherits injectivity, inducingness, and topological (or open /
  closed) embedding properties from `f` (`Bundle.Pullback.isEmbedding_lift`). A point of the
  total space of `f *ᵖ E` is determined by its projection and its lift
  (`Bundle.Pullback.totalSpace_ext`).
* A map into the total space of `f *ᵖ E` is continuous exactly when its projection and its lift to
  the total space of `E` are (`Bundle.Pullback.continuous_iff`); in particular continuous
  fibrewise maps pull back to continuous fibrewise maps (`Bundle.Pullback.continuous_fiberwise`),
  and continuous sections to continuous sections (`Bundle.Pullback.continuous_section_comp`).
* The total space of `f *ᵖ E` is homeomorphic to the fibre product of the projection of `E` with
  `f`, by sending a point to its lift and its projection (`Bundle.Pullback.totalSpaceHomeomorph`).
* The canonical lift is the base change of `f` along the projection of `E`, so it inherits
  openness from `f` (`Bundle.Pullback.isOpenMap_lift`). If `f` is the quotient map of a covering
  action of a group `G` and `G` acts on the total space of `f *ᵖ E` over its action on the base,
  fixing the lifts of points, then the lift is the quotient map of this action
  (`Bundle.Pullback.isQuotientCoveringMap_lift`). For the orientation double cover this makes the
  total space of the bundle pulled back to the cover a double cover of the original total space.
* If a monoid `G` acts on `B'` and `f` is invariant, `f (g • x) = f x`, then `G` acts on the total
  space of `f *ᵖ E` by moving base points and keeping vectors
  (`Bundle.Pullback.totalSpaceMulAction`). This action covers the action on `B'`, fixes the lifts
  of points, and is continuous when the action on `B'` is; for a quotient covering map `f` it
  presents the total space of `E` as the quotient of the total space of `f *ᵖ E`
  (`Bundle.Pullback.totalSpaceMulAction_isQuotientCoveringMap_lift`). For the universal cover of
  the base, this is the deck action of the fundamental group on the bundle pulled back to the
  universal cover.
-/

public section

open Bundle Set Topology

variable {B B' : Type*}

section Lift

variable {F : Type*} {E : B → Type*}

section TotalSpaceMulAction

variable {G : Type*} [Monoid G] [MulAction G B'] {f : B' → B}

end TotalSpaceMulAction

variable [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace (TotalSpace F E)]

omit [TopologicalSpace B] in
/-- A map into the total space of a pullback bundle `f *ᵖ E` is continuous exactly when its
projection to the new base and its lift to the total space of `E` are continuous. -/
theorem Bundle.Pullback.continuous_iff {Z : Type*} [TopologicalSpace Z] {f : B' → B}
    {g : Z → TotalSpace F (f *ᵖ E)} :
    Continuous g ↔ Continuous (fun z ↦ (g z).proj) ∧ Continuous (fun z ↦ Pullback.lift f (g z)) :=
  (inducing_pullbackTotalSpaceEmbedding F E f).continuous_iff.trans continuous_prodMk

section TotalSpaceMulAction

variable {G : Type*} [Monoid G] [MulAction G B'] {f : B' → B}

end TotalSpaceMulAction

variable [TopologicalSpace F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

end Lift

variable {F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, Nonempty (E b)] {K : Type*} [FunLike K B' B]
  [ContinuousMapClass K B' B]
