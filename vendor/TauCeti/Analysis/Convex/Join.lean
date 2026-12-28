/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Convex/Join.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convex.Join
public import TauCeti.Analysis.Convex.Star

import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.Module

/-!
# Convex hulls with a point adjoined

Mathlib's `convexHull_insert` writes the convex hull of `insert a s` as the convex join of `{a}`
with the convex hull of `s`, provided `s` is nonempty. This file states the membership form with
no nonemptiness hypothesis: a point of the convex hull of `insert a s` is either `a` itself or
lies on a segment from `a` to a point of the convex hull of `s` (`TauCeti.mem_convexHull_insert`).
Consequently, if `x ∈ t` and `t` is star-convex about every point of `s`, then
`convexHull 𝕜 (insert x s) ⊆ t` (`TauCeti.convexHull_insert_subset_of_forall_starConvex`). No
convexity of `s` is needed, because the points about which `t` is star-convex form a convex set
(`Set.convex_setOf_starConvex`).

The convex join of a point `x` with any set is star-convex about `x`
(`TauCeti.starConvex_convexJoin_singleton_left`), and it lies in every set star-convex about `x`
that contains the set (`StarConvex.convexJoin_singleton_subset`).

The image of a convex join under an affine map is the convex join of the images
(`AffineMap.image_convexJoin`).

The convex join of `{a}` with the segment `[b, c]`, the triangle with vertices `a`, `b` and `c`, is
the image of the standard triangle `{z ≥ 0, z 0 + z 1 ≤ 1}` under the affine map
`z ↦ a + z 0 (b - a) + z 1 (c - a)` (`TauCeti.convexJoin_singleton_segment_eq_image`). This
parametrisation computes the volume of a triangle from the volume of the standard one.
-/

public section

open Set

namespace TauCeti

section LinearOrderedField

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s t : Set E} {a x : E}

end LinearOrderedField

section OrderedSemiring

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommMonoid E]
  [Module 𝕜 E]

/-- The convex join of `{x}` with any set, the union of the segments from `x` to its points, is
star-convex about `x`. -/
theorem starConvex_convexJoin_singleton_left (x : E) (t : Set E) :
    StarConvex 𝕜 x (convexJoin 𝕜 {x} t) := by
  rw [convexJoin_singleton_left]
  exact starConvex_iUnion₂ fun y _ ↦ (convex_segment x y).starConvex (left_mem_segment 𝕜 x y)

end OrderedSemiring

end TauCeti

section OrderedSemiring

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  {s t : Set E} {x : E}

/-- The convex join of `{x}` with a subset `t` of a set `s` star-convex about `x`, the union of the
segments from `x` to the points of `t`, lies in `s`. -/
theorem StarConvex.convexJoin_singleton_subset (hs : StarConvex 𝕜 x s) (ht : t ⊆ s) :
    convexJoin 𝕜 {x} t ⊆ s := by
  rw [convexJoin_singleton_left]
  exact iUnion₂_subset fun y hy ↦ hs.segment_subset (ht hy)

end OrderedSemiring

section OrderedRing

variable {𝕜 E F : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

end OrderedRing
