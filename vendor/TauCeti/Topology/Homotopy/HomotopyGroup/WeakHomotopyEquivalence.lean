/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/HomotopyGroup/WeakHomotopyEquivalence.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange

/-!
# Weak homotopy equivalences

A continuous map `f : X → Y` is a *weak homotopy equivalence* if it induces a bijection on path
components and a bijection `π_n(X, x) → π_n(Y, f x)` for every `n ≥ 1` and every point `x : X`
(Hatcher, *Algebraic Topology*, Section 4.1). This file defines the predicate
`ContinuousMap.IsWeakHomotopyEquivalence` on Mathlib's cubical homotopy groups and proves its
closure properties: homotopy equivalences are weak homotopy equivalences, the predicate depends
only on the homotopy class of the map, and it is closed under composition, under left and right
cancellation, and under retracts. In a commuting square whose two parallel maps are weak homotopy
equivalences, the other two maps have the same connectivity.

Whitehead's theorem, that a weak homotopy equivalence between spaces of CW type is a homotopy
equivalence, is `ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv` in
`TauCeti.AlgebraicTopology.Homotopy.Whitehead`.

## Main declarations

* `ContinuousMap.IsWeakHomotopyEquivalence`: the predicate.
* `ContinuousMap.IsWeakHomotopyEquivalence.map_bijective`: the induced map on the homotopy group
  indexed by any finite type of cube directions is bijective.
* `ContinuousMap.joined_iff_of_injective_homotopyGroupMap`,
  `ContinuousMap.IsWeakHomotopyEquivalence.joined_iff`: injectivity on `π_0` (and in particular a
  weak homotopy equivalence) means injectivity on path components.
* `ContinuousMap.IsWeakHomotopyEquivalence.pathConnectedSpace_iff`: a weak homotopy equivalence
  preserves and reflects path-connectedness.
* `ContinuousMap.IsWeakHomotopyEquivalence.mapOfEq_bijective`: a weak homotopy
  equivalence induces bijections of fundamental groups.
* `ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective`: on a path-connected space it
  suffices to check bijectivity on homotopy groups at a single base point.
* `ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ`: between path-connected
  spaces it suffices to check bijectivity on positive-dimensional homotopy groups at a single base
  point.
* `HomotopyGroup.map_injective_of_isEmpty_of_joined`,
  `HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined`: in degree zero, the induced map is
  injective or surjective as soon as the map is on path components.
* `ContinuousMap.isWeakHomotopyEquivalence_iff_joined`: a weak homotopy equivalence is a bijection
  on path components inducing bijections on the positive-dimensional homotopy groups.
* `ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence`: a homotopy equivalence is a weak
  homotopy equivalence.
* `ContinuousMap.isWeakHomotopyEquivalence_inclusion_preimage_val_iff`: an inclusion of subsets
  of a subspace `W` is a weak homotopy equivalence exactly when the inclusion of their preimages
  in `W` is.
* `ContinuousMap.IsWeakHomotopyEquivalence.of_homotopic`,
  `ContinuousMap.IsWeakHomotopyEquivalence.comp`,
  `ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp`,
  `ContinuousMap.IsWeakHomotopyEquivalence.of_precomp`,
  `ContinuousMap.IsWeakHomotopyEquivalence.postcomp_iff`,
  `ContinuousMap.IsWeakHomotopyEquivalence.precomp_iff`,
  `ContinuousMap.IsWeakHomotopyEquivalence.comp_comp_iff`: invariance under homotopy, composition,
  and left, right, and two-sided cancellation (two out of three).
* `ContinuousMap.IsWeakHomotopyEquivalence.of_retract`: a retract of a weak homotopy equivalence is
  a weak homotopy equivalence.
* `ContinuousMap.isWeakHomotopyEquivalence_of_subsingleton_homotopyGroup`,
  `ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace`: every map between path-connected
  spaces with trivial positive-dimensional homotopy groups (in particular, between contractible
  spaces) is a weak homotopy equivalence.
* `ContinuousMap.IsWeakHomotopyEquivalence.forall_surjective_map_iff_of_comp_eq`,
  `ContinuousMap.IsWeakHomotopyEquivalence.forall_injective_map_iff_of_comp_eq`: in a square
  `g ∘ i = j ∘ f` with `f` and `g` weak homotopy equivalences, `j` induces surjections
  (injections) on a homotopy group at every base point exactly when `i` does.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, the definition of weak homotopy equivalence preceding Theorem 4.5.
-/

public section

open scoped Topology Topology.Homotopy ContinuousMap
open Topology.Homotopy

namespace HomotopyGroup

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty N] {x : X} {y : Y}

/-- **Surjectivity in degree zero through path components.** For an empty type `N` of cube
directions, `π_N(Y, y)` is the set of path components of `Y`, so the map induced by `f` is
surjective when every point of `Y` is joined to a point of the image of `f`. -/
theorem map_surjective_of_isEmpty_of_exists_joined (f : C(X, Y)) (hf : f x = y)
    (h : ∀ b, ∃ a, Joined (f a) b) : Function.Surjective (map (N := N) f hf) := by
  intro c
  induction c using Quotient.inductionOn with | h γ => ?_
  obtain ⟨a, ha⟩ := h (γ 0)
  refine ⟨⟦(genLoopHomeoOfIsEmpty N x).symm a⟧,
    (homotopyGroupEquivZerothHomotopyOfIsEmpty N y).injective ?_⟩
  rw [homotopyGroupEquivZerothHomotopyOfIsEmpty_map_mk,
    homotopyGroupEquivZerothHomotopyOfIsEmpty_mk, genLoopHomeoOfIsEmpty_symm_apply]
  exact ZerothHomotopy.sound ha.somePath

end HomotopyGroup

namespace ContinuousMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(X, Y)} {g : C(Y, Z)}

namespace IsWeakHomotopyEquivalence

/-! ### Squares of weak homotopy equivalences

Let `g ∘ i = j ∘ f` for maps `i : X → X'` and `j : Y → Y'`, where `f : X → Y` and `g : X' → Y'`
are weak homotopy equivalences. Then `i` and `j` have the same connectivity: each of the
following properties holds for `i` exactly when it holds for `j`. Every point of the target is
joined by a path to a point of the image, and the induced map on a given homotopy group is
surjective, or injective, at every base point. -/

section Square

variable {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] {g : C(X', Y')}
  {i : C(X, X')} {j : C(Y, Y')}

end Square

end IsWeakHomotopyEquivalence

end ContinuousMap
