/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Orientation/Preserving.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Orientation behavior of manifold maps

This file records the pointwise interface for a map to preserve or reverse manifold orientations.
The differential is required to be represented by a continuous linear equivalence, and its induced
orientation must agree with the target orientation (or its opposite). These predicates are the local
input for pullback orientations and orientation-sensitive integration. A local diffeomorphism at a
point either preserves or reverses orientations there
(`IsLocalDiffeomorphAt.isOrientationPreservingAt_or_isOrientationReversingAt`), so it fails to
preserve them exactly when it reverses them
(`IsLocalDiffeomorphAt.not_isOrientationPreservingAt_iff`).
The inverse of a diffeomorphism preserves orientation wherever the diffeomorphism does
(`IsOrientationPreservingAt.diffeomorph_symm`), so a diffeomorphism of `M` preserving an
orientation everywhere has all its integer powers orientation preserving
(`isOrientationPreservingAt_zpow`). These diffeomorphisms form the subgroup
`Diffeomorph.orientationPreservingSubgroup hn o` of the group of `Cⁿ` diffeomorphisms, for any
`n ≠ 0`. Likewise,
the inverse of a partial diffeomorphism, such as a chart, preserves orientation at the points of its
target where the partial diffeomorphism does (`IsOrientationPreservingAt.partialDiffeomorph_symm`).

For orientation lifts whose model orientations correspond under a linear equivalence of the model
spaces, the chart signs of the lifts compensate the sign of the coordinate Jacobian of an
orientation-preserving map, read in the source model through that equivalence.

For one-dimensional manifolds modelled on `ℝ` whose orientations are the standard orientation of
`ℝ` at the relevant points, `isOrientationPreservingAt_of_orientationAt_eq` and
`isOrientationReversingAt_of_orientationAt_eq` reduce preservation and reversal to the sign of the
real number by which the derivative multiplies. In particular, translations of `ℝ` preserve its
standard orientation (`isOrientationPreservingAt_add_const`).

On the model space `E` itself, every orientation is constant once the tangent spaces are identified
with `E` (`orientationAt_eq_orientationAt`). So the derivatives at two points of a map into `E`
preserving orientations there identify the two tangent spaces, carrying the orientation of the
source at one point to that at the other (`exists_linearEquiv_map_orientationAt`). Likewise a
continuous linear automorphism of `E` preserves or reverses every orientation of `E` according to
the sign of its determinant
(`isOrientationPreservingAt_of_det_pos`, `isOrientationReversingAt_of_det_neg`). In particular
precomposing with an automorphism of negative determinant exchanges preservation and reversal
(`isOrientationPreservingAt_comp_of_det_neg`, `isOrientationReversingAt_comp_of_det_neg`).
More generally, a map with negative derivative determinant reverses orientations at that point
(`isOrientationReversingAt_of_det_fderiv_neg`), and such a map of `E`, read in a model `H` through
`I` near interior points of the range of `I`, reverses the constant model orientation
(`isOrientationReversingAt_modelWithCorners_symm_comp_comp_of_det_neg`).

If the derivative carries a tangent basis `b` onto a basis `b'`, then, whether `b` is positively
or negatively oriented, preservation (reversal) means that `b` and `b'` have equal (opposite)
orientation signs (`isOrientationPreservingAt_iff_of_basis`,
`isOrientationReversingAt_iff_of_basis`).
-/

public section

noncomputable section

open scoped Manifold Topology

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [FiniteDimensional ℝ E']
  {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace M''] [ChartedSpace H'' M''] [FiniteDimensional ℝ E'']
  {ι : Type*} [Fintype ι]

/-- A map preserves orientations at `x` when its manifold derivative is an equivalence that maps
`o`'s tangent orientation at `x` to `o'`'s tangent orientation at `f x`. -/
def IsOrientationPreservingAt [IsManifold I 1 M] [IsManifold I' 1 M']
    (o : Manifold.Orientation I M ι) (o' : Manifold.Orientation I' M' ι)
    (f : M → M') (x : M) : Prop :=
  ∃ e : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x),
    (e : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x ∧
      _root_.Orientation.map ι e.toLinearEquiv (o.orientationAt x) = o'.orientationAt (f x)

/-- Unfold `IsOrientationPreservingAt` into its derivative witness and orientation equation. -/
theorem isOrientationPreservingAt_iff [IsManifold I 1 M] [IsManifold I' 1 M']
    (o : Manifold.Orientation I M ι) (o' : Manifold.Orientation I' M' ι)
    (f : M → M') (x : M) :
    IsOrientationPreservingAt o o' f x ↔
      ∃ e : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x),
        (e : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x ∧
          _root_.Orientation.map ι e.toLinearEquiv (o.orientationAt x) = o'.orientationAt (f x) :=
  Iff.rfl

/-- Given a continuous linear equivalence representing the derivative, preservation is exactly its
orientation equation. -/
theorem isOrientationPreservingAt_iff_of_coe_eq [IsManifold I 1 M] [IsManifold I' 1 M']
    (o : Manifold.Orientation I M ι) (o' : Manifold.Orientation I' M' ι)
    (f : M → M') (x : M) (e : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x))
    (he : (e : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x) :
    IsOrientationPreservingAt o o' f x ↔
      _root_.Orientation.map ι e.toLinearEquiv (o.orientationAt x) = o'.orientationAt (f x) := by
  constructor
  · rintro ⟨e', he', h⟩
    have heq : e' = e := ContinuousLinearEquiv.coe_injective (he'.trans he.symm)
    simpa [heq] using h
  · intro h
    exact ⟨e, he, h⟩

section RealLine

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace ℝ N] [IsManifold 𝓘(ℝ) 1 N]
  [TopologicalSpace N'] [ChartedSpace ℝ N'] [IsManifold 𝓘(ℝ) 1 N']

end RealLine

section ModelSpace

end ModelSpace

section CongrModel

end CongrModel

end TauCeti.Manifold.Orientation

namespace TauCeti.Manifold.OrientationLift

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N] {k : ℕ}

open Set

end TauCeti.Manifold.OrientationLift

namespace Diffeomorph

open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable {ι : Type*} [Fintype ι] {n : ℕ∞ω}

end Diffeomorph
