/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/OpenPartialHomeomorph/Constructions.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Constructions for open partial homeomorphisms

An open partial homeomorphism restricts to a chart on a subtype when membership in the subtype is
detected by a parametrized coordinate slice. This file packages that topological construction;
zero-slice subgroup charts use it after translating an ambient chart. Continuous maps that are
inverse on open sets also give an open partial homeomorphism on their mutual restrictions
(`ContinuousOn.toOpenPartialHomeomorph`). Composing with an open partial homeomorphism preserves
open embeddings whose ranges lie in its source (`OpenPartialHomeomorph.isOpenEmbedding_comp`).
An open embedding of a nonempty open subset extends to an open partial homeomorphism with that
source (`OpenPartialHomeomorph.exists_source_eq_of_isOpenEmbedding`); a homeomorphism of nonempty
open subsets extends to one with that source and target
(`OpenPartialHomeomorph.exists_source_eq_target_eq_of_homeomorph`).
Finite products of open partial homeomorphisms commute with inverses and composition
(`OpenPartialHomeomorph.pi_symm`, `OpenPartialHomeomorph.pi_trans`), as for partial equivalences.

## Main definitions

* `ContinuousOn.toOpenPartialHomeomorph` constructs an open partial homeomorphism from continuous
  maps inverse on their mutual restrictions.

* `OpenPartialHomeomorph.subtypeCoord` restricts an open partial homeomorphism to a subtype and
  reads its coordinates through a retraction onto the parametrized slice.

* `OpenPartialHomeomorph.slice` restricts an open partial homeomorphism of products `P × X` and
  `P × Y` that preserves the first coordinate to the slice over one point of `P`.

* `OpenPartialHomeomorph.subtypeFst` restricts an open partial homeomorphism with values in a
  product `Y × W` to the subtype it reads as `t × W`, for a subset `t` of the first factor.

* `OpenPartialHomeomorph.subtypeProd` combines open partial homeomorphisms of subspaces `s` of `X`
  and `t` of `Y` into one of the subspace `s ×ˢ t` of `X × Y`.

* `Homeomorph.liftCodTransition` lifts an open partial homeomorphism of `Y` along a homeomorphism
  `L : X ≃ₜ Y × Z` by acting as the identity on `Z`.

## References

This construction abstracts the concrete subtype charts in the following Tau Ceti formalizations:

* `boundaryChart` in `TauCeti/Geometry/Manifold/Boundary/OfHomeomorph.lean`.
* `TauCeti.levelSetChart` in `TauCeti/Analysis/Fredholm/LevelSet/Basic.lean`.
-/

public section

open Set Topology

namespace OpenPartialHomeomorph

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open scoped Classical in
/-- Restrict an open partial homeomorphism to a subtype represented by a parametrized coordinate
slice.

The map `ι : Z → Y` parametrizes the slice and `π : Y → Z` reads its coordinates. The hypotheses
say that ambient inverse images of slice points belong to `s`, that points of `s` visible in the
source lie on the slice, and that `π` is a left inverse of `ι` wherever the slice meets the target.
Only continuity of `π` where the parametrized slice meets the target is needed. Outside the target,
the inverse uses the canonical choice supplied by `Nonempty s`; its value there is irrelevant to an
open partial homeomorphism. -/
noncomputable def subtypeCoord (e : OpenPartialHomeomorph X Y) (s : Set X) (hs : Nonempty s)
    (ι : Z → Y) (π : Y → Z)
    (hι : ∀ {z}, ι z ∈ e.target → e.symm (ι z) ∈ s)
    (hslice : ∀ {x}, x ∈ e.source → x ∈ s → ι (π (e x)) = e x)
    (hπι : Set.LeftInvOn π ι (ι ⁻¹' e.target)) (hιc : Continuous ι)
    (hπc : ContinuousOn π (e.target ∩ Set.range ι)) : OpenPartialHomeomorph s Z where
  toFun x := π (e x.val)
  invFun z := if h : ι z ∈ e.target then ⟨e.symm (ι z), hι h⟩ else Classical.choice hs
  source := Subtype.val ⁻¹' e.source
  target := ι ⁻¹' e.target
  map_source' x hx := by
    rw [mem_preimage, hslice hx x.property]
    exact e.map_source hx
  map_target' z hz := by
    simp only [mem_preimage] at hz ⊢
    rw [dite_eq_left hz]
    exact e.map_target hz
  left_inv' x hx := Subtype.ext <| by
    simp [hslice hx x.property, e.map_source hx, e.left_inv hx]
  right_inv' z hz := by
    simp only [mem_preimage] at hz
    rw [dite_eq_left hz, e.right_inv hz]
    exact hπι hz
  open_source := e.open_source.preimage continuous_subtypeVal
  open_target := e.open_target.preimage hιc
  continuousOn_toFun :=
    hπc.comp
      (e.continuousOn.comp continuous_subtypeVal.continuousOn (mapsTo_preimage _ _))
      (fun x hx => ⟨e.map_source hx, ⟨π (e x.val), hslice hx x.property⟩⟩)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr
      (e.symm.continuousOn.comp hιc.continuousOn (mapsTo_preimage _ _)) fun z hz => ?_
    simp [mem_preimage.mp hz]

section SubtypeCoord

variable (e : OpenPartialHomeomorph X Y) (s : Set X) (hs : Nonempty s) (ι : Z → Y) (π : Y → Z)
  (hι : ∀ {z}, ι z ∈ e.target → e.symm (ι z) ∈ s)
  (hslice : ∀ {x}, x ∈ e.source → x ∈ s → ι (π (e x)) = e x)
  (hπι : Set.LeftInvOn π ι (ι ⁻¹' e.target)) (hιc : Continuous ι)
  (hπc : ContinuousOn π (e.target ∩ Set.range ι))

/-- The source of `subtypeCoord` is the part of the subtype in the ambient source. -/
@[simp]
theorem subtypeCoord_source :
    (e.subtypeCoord s hs ι π hι hslice hπι hιc hπc).source = Subtype.val ⁻¹' e.source := (rfl)

/-- The target of `subtypeCoord` is the preimage of the ambient target under the slice
parametrization. -/
@[simp]
theorem subtypeCoord_target :
    (e.subtypeCoord s hs ι π hι hslice hπι hιc hπc).target = ι ⁻¹' e.target := (rfl)

/-- `subtypeCoord` reads a subtype point using the ambient map followed by the coordinate
retraction. -/
@[simp]
theorem subtypeCoord_apply (x : s) :
    e.subtypeCoord s hs ι π hι hslice hπι hιc hπc x = π (e x.val) := (rfl)

/-- On its target, the inverse of `subtypeCoord` is the ambient inverse evaluated on the
parametrized slice. -/
@[simp]
theorem coe_subtypeCoord_symm_apply {z : Z} (hz : ι z ∈ e.target) :
    ((e.subtypeCoord s hs ι π hι hslice hπι hιc hπc).symm z : X) = e.symm (ι z) := by
  simp [subtypeCoord, hz]

end SubtypeCoord

section SubtypeFst

variable {W : Type*} [TopologicalSpace W] (e : OpenPartialHomeomorph X (Y × W)) {s : Set X}
  {t : Set Y} (h : ∀ x ∈ e.source, x ∈ s ↔ (e x).1 ∈ t)

variable [Nonempty t]

variable [Nonempty s]

variable (c : OpenPartialHomeomorph t Z)

end SubtypeFst

section SubtypeProd

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {s : Set X} {t : Set Y}
  (e : OpenPartialHomeomorph s M) (f : OpenPartialHomeomorph t N)

end SubtypeProd

section Pi

variable {ι : Type*} [Finite ι] {X Y Z : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)] [∀ i, TopologicalSpace (Z i)]

end Pi

section Slice

variable {P : Type*} [TopologicalSpace P] (e : OpenPartialHomeomorph (P × X) (P × Y))
  (he : ∀ q ∈ e.source, (e q).1 = q.1) (s : P)

end Slice

end OpenPartialHomeomorph

namespace ContinuousOn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → X} {U : Set X} {V : Set Y}
    (hf : ContinuousOn f U) (hg : ContinuousOn g V) (hU : IsOpen U) (hV : IsOpen V)
    (hgf : LeftInvOn g f (U ∩ f ⁻¹' V)) (hfg : RightInvOn g f (V ∩ g ⁻¹' U))

end ContinuousOn

namespace Homeomorph

section LiftCodTransition

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

end LiftCodTransition

end Homeomorph
