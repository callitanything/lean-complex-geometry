/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Fredholm/ContinuousFamily.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import TauCeti.Analysis.Fredholm.SmallPerturbation

import TauCeti.Analysis.Fredholm.Basic

/-!
# Continuous families of Fredholm operators

The Fredholm index is locally constant in a continuous family of Fredholm operators. Consequently,
it is constant when the parameter space is preconnected, and in particular at the endpoints of a
path of Fredholm operators, so it descends to the set of path components
`ZerothHomotopy {T : E →L[K] F // T.IsFredholm}` (`ZerothHomotopy.fredholmIndex`). Between
finite-dimensional spaces over a path-connected complete nontrivially normed field, every operator
is Fredholm and scalar interpolation makes the Fredholm locus path connected
(`ContinuousLinearMap.instPathConnectedSpaceIsFredholmOfFiniteDimensional`).

This is the continuous-family form of stability under small perturbations: a family can change index
only by leaving the Fredholm locus.

The proofs use the operator-norm neighborhood on which
`ContinuousLinearMap.IsFredholm.eventually_isFredholm_and_index_eq` makes the index constant,
together with Mathlib's general API for locally constant functions on preconnected spaces.

## Main declarations

* `Continuous.isLocallyConstant_index`: the index of a continuous Fredholm family is
  locally constant.
* `ContinuousOn.index_eq_of_isPreconnected`: two parameters in the same preconnected set
  give operators of equal index.
* `Continuous.index_eq_of_preconnectedSpace`: a continuous Fredholm family over a
  preconnected space has constant index.
* `Path.index_eq`: the endpoints of a continuous Fredholm path have equal index.
* `ContinuousLinearMap.index_eq_of_segment`: two operators joined by a Fredholm affine segment
  have equal index.
* `ContinuousLinearMap.bijective_of_surjective_of_segment`: a surjective operator joined to an
  injective one by a Fredholm affine segment is bijective.
* `ZerothHomotopy.fredholmIndex`: the Fredholm index descended to the path components of the
  Fredholm locus.
* `ContinuousLinearMap.instPathConnectedSpaceIsFredholmOfFiniteDimensional`: in finite dimensions
  over a path-connected complete nontrivially normed field, the Fredholm locus is path connected.

The index convention and its perturbation stability follow McDuff--Salamon,
*J-holomorphic Curves and Symplectic Topology*, Appendix A.1.
-/

public section

namespace TauCeti

variable {K E F X : Type*}
variable [NontriviallyNormedField K] [CompleteSpace K]
variable [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace K F]
variable [TopologicalSpace X]

/-- The Fredholm index of a continuous family of Fredholm operators is locally constant on the
parameter space. -/
theorem _root_.Continuous.isLocallyConstant_index {A : X → E →L[K] F}
    (hA : Continuous A) (hFredholm : ∀ x, ContinuousLinearMap.IsFredholm (A x)) :
    IsLocallyConstant fun x ↦ ContinuousLinearMap.index (A x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [hA.continuousAt (hFredholm x).eventually_isFredholm_and_index_eq] with y hy
  exact hy.2

/-- A continuous family of Fredholm operators over a preconnected parameter space has constant
index. -/
theorem _root_.Continuous.index_eq_of_preconnectedSpace [PreconnectedSpace X]
    {A : X → E →L[K] F} (hA : Continuous A)
    (hFredholm : ∀ x, ContinuousLinearMap.IsFredholm (A x)) (x y : X) :
    ContinuousLinearMap.index (A x) = ContinuousLinearMap.index (A y) :=
  (Continuous.isLocallyConstant_index hA hFredholm).apply_eq_of_preconnectedSpace x y

end TauCeti

section ZerothHomotopy

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end ZerothHomotopy

end
