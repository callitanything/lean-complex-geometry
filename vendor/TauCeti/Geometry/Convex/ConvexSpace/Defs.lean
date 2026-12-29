/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Convex/ConvexSpace/Defs.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Data.Finset.Sort
import TauCeti.Data.Set.Function
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Faces of the standard simplex

Complements to Mathlib's `Convexity.StdSimplex`, mostly about the maps `StdSimplex.map f`.  A point
is determined by its weight function (`StdSimplex.toFun_comp_weights_injective`), and
`StdSimplex.extendWeights p` inverts the weight function on its range, sending every other
function to the fallback point `p`.  An arbitrary map adds weights over its fibres.  An injective
map embeds a standard simplex as a face of a larger one and keeps the weights of a point, so it is
injective; a point `y` can be pulled back along any map `f` restricting to a bijection from the
full preimage of `y`'s support onto `y`'s support (`StdSimplex.comap`).  Over strict ordered
semirings, `StdSimplex.map_comap` recovers `y` under that bijection hypothesis on `y`'s support,
and `StdSimplex.comap_map` recovers `x` from `x.map f` when `f` restricts to a bijection from the
full preimage of `(x.map f)`'s support onto `(x.map f)`'s support.  For `f = j.succAbove` its image
is the facet on which the `j`-th weight vanishes; for the last vertex this facet is the smaller
simplex with a zero last weight appended.  A function taking a constant value on every facet
takes that value wherever some weight vanishes.  Two facets, opposite `j < k`, meet in the
codimension-two face opposite both: a common point of the two facets comes from that face through
both composites of face maps, the two sides of the simplicial identity
`SimplexCategory.δ_comp_δ`. Reversing the vertices of a point of `StdSimplex R (Fin n)` is an
involution (`StdSimplex.map_finRev_map_finRev`).

The weight vectors of the standard simplex are the vectors with nonnegative coordinates summing to
one (`StdSimplex.mem_range_toFun_comp_weights_iff`), include the vertices `Pi.single x 1`, and form
the empty set on an empty index type (`StdSimplex.range_toFun_comp_weights_of_isEmpty`) and a
singleton on a one-element index type (`StdSimplex.range_toFun_comp_weights_of_unique`). A
coordinate of a weight vector is less than one when another coordinate is positive, and a point
with no weight away from `x` is the vertex `x`. A linear map carrying the standard simplex into a
standard simplex preserves coordinate sums.

The prefix sums `TauCeti.prefixSum N x.weights` of the weights of a point `x` of
`StdSimplex R (Fin n)` lie between `0` and `1`. Scalar pushforward `StdSimplex.mapRange` along an
additive homomorphism sending `1` to `1` and nonnegative elements to nonnegative elements applies
the homomorphism to each weight, and over strict ordered semirings on both scalar types it commutes
with `StdSimplex.map` (`StdSimplex.mapRange_map`).

Pushing a point forward along `f` maps the support of its weights by `f`
(`StdSimplex.support_weights_map`), so every point of `StdSimplex R X` on a linear order `X` strips
uniquely along a strictly monotone map from `Fin (k + 1)` to an interior point with
nowhere-vanishing coordinates (`StdSimplex.exists_strictMono_map_eq`,
`StdSimplex.equivOfInjectiveMapEq`, `StdSimplex.eq_of_strictMono_map_eq`), and monotone maps out of
a linear order are determined by the pushforward of any interior point
(`StdSimplex.eq_of_monotone_map_eq_of_weights_ne_zero`).
-/

public section

namespace Convexity.StdSimplex

section AddCommMonoid

variable {R : Type*} [LE R] [AddCommMonoid R] [One R]

variable {ι : Type*}

variable {X Y : Type*}

end AddCommMonoid

section Semiring

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {X Y : Type*}

/-- Mapping a standard simplex adds the weights over each fibre of the map. -/
theorem weights_map_apply [Fintype X] [DecidableEq Y]
    (f : X → Y) (x : StdSimplex R X) (y : Y) :
    (x.map f).weights y = ∑ i with f i = y, x.weights i := by
  simp [weights_map, Finsupp.mapDomain_fintype, Finsupp.single_apply,
    Finset.sum_filter, eq_comm]

end Semiring

section WeightVectors

variable {R : Type*} [AddCommMonoid R] [One R]

end WeightVectors

section PrefixSum

variable {R : Type*} [Preorder R] [AddCommMonoid R] [IsOrderedAddMonoid R] [One R]

end PrefixSum

section MapRange

variable {R S T X Y : Type*} [LE R] [AddCommMonoid R] [One R] [LE S] [AddCommMonoid S] [One S]
  [LE T] [AddCommMonoid T] [One T]

end MapRange

section MapRangeOrderedSemiring

variable {R S X Y : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] [PartialOrder S]
  [Semiring S] [IsStrictOrderedRing S]

end MapRangeOrderedSemiring

section Semiring

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {X Y : Type*}

end Semiring

end Convexity.StdSimplex
