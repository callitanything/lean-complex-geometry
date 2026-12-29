/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Convex/Topology.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Topological properties of convex sets and segment unions

In a Hausdorff finite-dimensional real topological vector space, the interior of the closure of a
convex set equals its interior (`Convex.interior_closure`, Rockafellar, *Convex Analysis*,
Theorem 6.3); unlike Mathlib's `Convex.interior_closure_eq_interior_of_nonempty_interior`, no
nonempty-interior assumption is needed, because an affine subspace in finite dimension is closed and
so a convex set with empty interior lies in a closed proper affine subspace. Hence a convex set and
its closure have the same frontier (`Convex.frontier_closure`), so measurements of the frontier of a
bounded convex set, such as its surface area, may be computed on its compact closure.

A closed simplex in a finite-dimensional real normed space has nonempty interior exactly when its
vertices span the whole space
(`Affine.Simplex.interior_closedInterior_nonempty_iff_affineSpan_eq_top`), in particular when it
is full-dimensional (`Affine.Simplex.interior_closedInterior_nonempty`).

A convex set symmetric about the origin has `0` in its interior if and only if its interior is
nonempty. This lets volume arguments obtain the neighbourhood of the origin needed to use the
gauge of a symmetric convex set.

The interior of a sum of two convex sets with nonempty interiors is the sum of their
interiors. In particular, this describes the interior of the sum of two interval supports.

A closed segment `segment 𝕜 x y` is compact, being the continuous image of `Icc 0 1`
(`TauCeti.isCompact_segment`). More generally, for segments from a fixed apex `x₀`, the union
`⋃ x ∈ K, segment 𝕜 x₀ x` over a compact set `K` is compact (`IsCompact.biUnion_segment`), and if a
closed set `C` misses `⋃ x ∈ s, segment 𝕜 x₀ x` for an arbitrary set `s`, then `C` also misses
`[x₀, y]` for all `y` in a neighbourhood of `s` (`IsClosed.eventually_disjoint_segment`). In a
topological additive group, the convex join of any two compact sets is compact
(`IsCompact.convexJoin`), so every compact set `K` lies in a compact set star-convex about any
given point `y`, the union of the segments from `y` to `y` and to the points of `K`
(`TopologicalSpace.Compacts.starHull`). For an inducing map `j : U → E` whose range is star-convex
about `y ∈ range j`, the preimages of these star hulls are cofinal among the compact subsets of `U`
(`Topology.IsInducing.exists_compacts_le_starConvex_image`). Over a linearly ordered field with
compact closed intervals (`CompactIccSpace`), in a Hausdorff space with continuous addition and
scalar multiplication, if `convexHull 𝕜 K` is compact and contains `s`, then the closed convex hull
of `insert x s` lies in any set containing `x` and star-convex about every point of `K`
(`IsCompact.closure_convexHull_insert_subset_of_forall_starConvex`). Over a linearly ordered field
with compact closed intervals (`CompactIccSpace`), in a topological vector space, the
convex hull of a finite union of sets with compact convex hulls is compact
(`TauCeti.isCompact_convexHull_union`, `Finset.isCompact_convexHull_biUnion`), although the convex
hull of a single compact set need not be in infinite dimension.

If the unit ray `t • x`, for `t ∈ [0, 1]`, lies in an open set, it has an open parameter
neighborhood whose rays stay in the set throughout a common closed time interval
(`IsOpen.exists_open_radialParameterSet`).
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Affine.Simplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

end Affine.Simplex

namespace TauCeti

/-- A closed segment is compact: it is the continuous image of `Icc 0 1`. -/
theorem isCompact_segment (𝕜 : Type*) {E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜]
    [TopologicalSpace 𝕜] [CompactIccSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] (x y : E) :
    IsCompact (segment 𝕜 x y) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

end TauCeti

section Segments

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜] [TopologicalSpace 𝕜]
  [CompactIccSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul 𝕜 E]

end Segments

/-- The convex join of two compact sets is compact: it is the image of `s ×ˢ t ×ˢ [0, 1]` under
`((a, b), θ) ↦ a + θ • (b - a)`. -/
theorem IsCompact.convexJoin {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜]
    [TopologicalSpace 𝕜] [CompactIccSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] {s t : Set E} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (convexJoin 𝕜 s t) := by
  have : _root_.convexJoin 𝕜 s t = (fun p : (E × E) × 𝕜 ↦ p.1.1 + p.2 • (p.1.2 - p.1.1)) ''
      ((s ×ˢ t) ×ˢ Icc 0 1) := by
    ext x
    simp only [mem_convexJoin, segment_eq_image', mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, θ, hθ, rfl⟩
      exact ⟨a, b, θ, ⟨⟨ha, hb⟩, hθ⟩, rfl⟩
    · rintro ⟨a, b, θ, ⟨⟨ha, hb⟩, hθ⟩, rfl⟩
      exact ⟨a, ha, b, hb, θ, hθ, rfl⟩
  rw [this]
  exact ((hs.prod ht).prod isCompact_Icc).image (by fun_prop)

section ConvexHullUnion

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [CompactIccSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

end ConvexHullUnion

namespace TopologicalSpace.Compacts

variable (𝕜 : Type*) {E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
  [TopologicalSpace 𝕜] [CompactIccSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] (y : E) (K : Compacts E)

/-- The star hull of a compact set `K` about `y`: the union of the segments from `y` to `y` and to
the points of `K`. It is a compact set containing `y` and `K` and star-convex about `y`. -/
def starHull : Compacts E :=
  ⟨convexJoin 𝕜 {y} (insert y K), isCompact_singleton.convexJoin (K.isCompact.insert y)⟩

@[simp]
theorem coe_starHull : (K.starHull 𝕜 y : Set E) = convexJoin 𝕜 {y} (insert y (K : Set E)) :=
  (rfl)

theorem insert_subset_starHull : insert y (K : Set E) ⊆ K.starHull 𝕜 y :=
  subset_convexJoin_right (singleton_nonempty y)

theorem mem_starHull_self : y ∈ K.starHull 𝕜 y :=
  insert_subset_starHull 𝕜 y K (mem_insert y _)

theorem le_starHull : K ≤ K.starHull 𝕜 y :=
  (subset_insert y _).trans (insert_subset_starHull 𝕜 y K)

theorem singleton_le_starHull : {y} ≤ K.starHull 𝕜 y :=
  singleton_le_iff.2 (mem_starHull_self 𝕜 y K)

theorem starConvex_starHull : StarConvex 𝕜 y (K.starHull 𝕜 y : Set E) :=
  TauCeti.starConvex_convexJoin_singleton_left y _

variable {𝕜 y K} in
/-- The star hull of `K` about `y` is the least set containing `y` and `K` and star-convex about
`y`. -/
theorem starHull_subset {s : Set E} (hs : StarConvex 𝕜 y s) (hy : y ∈ s) (hK : (K : Set E) ⊆ s) :
    (K.starHull 𝕜 y : Set E) ⊆ s := by
  rw [coe_starHull]
  exact hs.convexJoin_singleton_subset (insert_subset hy hK)

end TopologicalSpace.Compacts

open TopologicalSpace in
/-- For an inducing map `j : U → E` whose range is star-convex about one of its points `y`, every
compact subset `K₀` of `U` lies in a compact subset `K` whose image contains `y` and is star-convex
about `y`: the preimage of the star hull about `y` of the image of `K₀`, which lies in the range of
`j`. -/
theorem Topology.IsInducing.exists_compacts_le_starConvex_image {𝕜 E U : Type*} [Ring 𝕜]
    [PartialOrder 𝕜] [IsOrderedRing 𝕜] [TopologicalSpace 𝕜] [CompactIccSpace 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [TopologicalSpace U] {j : U → E} (hj : IsInducing j) {y : E} (hU : StarConvex 𝕜 y (range j))
    (hy : y ∈ range j) (K₀ : Compacts U) :
    ∃ K : Compacts U, K₀ ≤ K ∧ StarConvex 𝕜 y (j '' (K : Set U)) ∧ y ∈ j '' (K : Set U) := by
  let S := (K₀.map j hj.continuous).starHull 𝕜 y
  have hS : (S : Set E) ⊆ range j := Compacts.starHull_subset hU hy (image_subset_range _ _)
  have hjS : j '' (j ⁻¹' S) = S := image_preimage_eq_of_subset hS
  refine ⟨⟨j ⁻¹' S, hj.isCompact_preimage' S.isCompact hS⟩,
    fun u hu ↦ Compacts.le_starHull 𝕜 y _ ⟨u, hu, rfl⟩, ?_, ?_⟩
  · rw [Compacts.coe_mk, hjS]
    exact Compacts.starConvex_starHull 𝕜 y _
  · rw [Compacts.coe_mk, hjS]
    exact Compacts.mem_starHull_self 𝕜 y _
