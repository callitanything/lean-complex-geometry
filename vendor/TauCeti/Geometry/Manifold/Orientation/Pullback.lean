/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Orientation/Pullback.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Analysis.Normed.Module.Orientation

/-!
# Pulling back orientations

Let `f : M → M'` be a `C¹` map between manifolds with corners whose manifold derivative is
invertible at every point. An orientation `o'` of `M'` pulls back to an orientation of `M`: the
tangent orientation at `x` is the one carried to `o'`'s tangent orientation at `f x` by the
derivative of `f` at `x`. It is the unique orientation of `M` for which `f` preserves orientation
at every point [Lee, Prop. 15.15].

Local diffeomorphisms of class `C^n`, `n ≠ 0`, are the main examples, through
`IsLocalDiffeomorph.isInvertible_mfderiv`. The weaker hypothesis also covers maps that are not
local diffeomorphisms at boundary points, such as the inclusion of a closed ball into its ambient
space, whose image is not open.

The local constancy of the pulled-back tangent orientations holds for any family of orientations
of the tangent spaces of `M'` along `f` that is locally constant in trivializations
(`TauCeti.Manifold.Orientation.eventually_mapOrientation_map_symm_eq`), not only for those of an
orientation of `M'`; this is the form needed for orientations defined fibrewise, such as the
canonical orientation of an orientation double cover.

Conversely, orientations descend along local diffeomorphisms: a family of orientations of the
tangent spaces of `M'` which is carried, near `a`, from an orientation of `M` by the derivative of a
local diffeomorphism `f` at `a` is locally constant near `f a`
(`IsLocalDiffeomorphAt.eventually_mapOrientation_eq`). This is the form needed for orientations of
spaces glued from oriented pieces, such as the connected sum.

## Main definitions

* `TauCeti.Manifold.Orientation.pullback`: the pullback of an orientation along a `C¹` map with
  everywhere invertible derivative.

## Main results

* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback`: `f` preserves orientation
  from the pullback orientation.
* `TauCeti.Manifold.Orientation.eq_pullback_iff`: the pullback is the only orientation from which
  `f` preserves orientation everywhere.
* `TauCeti.Manifold.Orientation.eq_neg_pullback_iff`: its opposite is the only orientation from
  which `f` reverses orientation everywhere.
* `TauCeti.Manifold.Orientation.pullback_id`, `TauCeti.Manifold.Orientation.pullback_comp`:
  functoriality.
* `IsLocalDiffeomorphAt.eventually_mapOrientation_eq`: tangent orientations carried from an
  orientation by a local diffeomorphism are locally constant.
* `TauCeti.Manifold.Orientation.eventually_isOrientationPreservingAt`,
  `TauCeti.Manifold.Orientation.eventually_isOrientationReversingAt`: a `C¹` map that preserves
  (reverses) orientation at a point does so at every nearby point.
* `IsPreconnected.isOrientationPreservingAt_iff`: on a preconnected set where a `C¹` map has
  invertible derivative, it preserves orientation at one point exactly when it does at any other.
* `Diffeomorph.isOrientationPreservingAt_iff_of_isPreconnected`: the same for a diffeomorphism.
* `Diffeomorph.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt`: on a
  preconnected manifold a diffeomorphism preserves the orientations everywhere or reverses them
  everywhere.
* `TauCeti.Manifold.Orientation.exists_eventually_isOrientationPreservingAt`: a map into the model
  space with invertible derivative at a point, such as a chart, preserves orientations near that
  point for one of the orientations of the model space.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Proposition 15.15.
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold Topology

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [FiniteDimensional ℝ E]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] [FiniteDimensional ℝ E']
  {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M'']
  [ChartedSpace H'' M''] [IsManifold I'' 1 M''] [FiniteDimensional ℝ E'']
  {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Let `f` be a map that is `C¹` at `a` and whose derivative at each `x` near `a` is the
equivalence `D x`, and let `ω x` be an orientation of the tangent space of `M'` at `f x`, locally
constant near `a` when read in the preferred trivialization at `f a`. Then the orientations of the
tangent spaces of `M` obtained by transporting `ω x` back along `D x` are locally constant near `a`
when read in the preferred trivialization at `a`. -/
theorem eventually_mapOrientation_map_symm_eq {f : M → M'} {a : M}
    (hf : ContMDiffAt I I' 1 f a)
    (D : ∀ x, TangentSpace I x ≃L[ℝ] TangentSpace I' (f x))
    (hD : ∀ᶠ x in 𝓝 a, (D x : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x)
    (hι : Fintype.card ι = finrank ℝ E)
    (ω : ∀ x, _root_.Orientation ℝ (TangentSpace I' (f x)) ι)
    (hω : ∀ᶠ x in 𝓝 a, ∀ hx : f x ∈ (trivializationAt E' (TangentSpace I') (f a)).baseSet,
      (trivializationAt E' (TangentSpace I') (f a)).mapOrientation ι hx (ω x) =
        (trivializationAt E' (TangentSpace I') (f a)).mapOrientation ι
          (FiberBundle.mem_baseSet_trivializationAt' (f a)) (ω a)) :
    ∀ᶠ x in 𝓝 a, ∀ hx : x ∈ (trivializationAt E (TangentSpace I) a).baseSet,
      (trivializationAt E (TangentSpace I) a).mapOrientation ι hx
          (_root_.Orientation.map ι (D x).symm.toLinearEquiv (ω x)) =
        (trivializationAt E (TangentSpace I) a).mapOrientation ι
          (FiberBundle.mem_baseSet_trivializationAt' a)
          (_root_.Orientation.map ι (D a).symm.toLinearEquiv (ω a)) := by
  set e := trivializationAt E (TangentSpace I) a
  set e' := trivializationAt E' (TangentSpace I') (f a)
  have ha : a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' a
  have hfa : f a ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f a)
  -- The derivative read in the two trivializations.
  let T (x : M) (hx : x ∈ e.baseSet) (hfx : f x ∈ e'.baseSet) : E ≃L[ℝ] E' :=
    ((e.continuousLinearEquivAt ℝ x hx).symm.trans (D x)).trans
      (e'.continuousLinearEquivAt ℝ (f x) hfx)
  -- Reading in the trivializations transports `ω x` back along `T`.
  have hread (x : M) (hx : x ∈ e.baseSet) (hfx : f x ∈ e'.baseSet) :
      e.mapOrientation ι hx (_root_.Orientation.map ι (D x).symm.toLinearEquiv (ω x)) =
        _root_.Orientation.map ι (T x hx hfx).symm.toLinearEquiv
          (e'.mapOrientation ι hfx (ω x)) := by
    rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply,
      ← _root_.Orientation.map_trans, ← _root_.Orientation.map_trans]
    exact congrArg (fun L ↦ _root_.Orientation.map ι L (ω x))
      (LinearEquiv.ext fun v ↦ by simp [T, e'.symm_apply_apply_mk hfx])
  let c := inTangentCoordinates I I' id f (mfderiv I I' f) a
  have hc : ContinuousAt c a := (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have hcT (x : M) (hDx : (D x : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x)
      (hx : x ∈ e.baseSet) (hfx : f x ∈ e'.baseSet) : c x = (T x hx hfx : E →L[ℝ] E') := by
    simp only [c, inTangentCoordinates, id]
    rw [ContinuousLinearMap.inCoordinates_eq hx hfx]
    ext v
    simp [T, ← hDx, e, e']
  -- In the two trivializations the derivative varies continuously, so near `a` its readings
  -- transport orientations as its reading at `a` does.
  set ω' := e'.mapOrientation ι hfa (ω a)
  have hS := _root_.Orientation.eventually_map_eq_map_of_continuousAt hι
    (_root_.Orientation.map ι (T a ha hfa).symm.toLinearEquiv ω') (L := c) (fun _ ↦ hc)
    (hcT a hD.self_of_nhds ha hfa)
  have hbase : ∀ᶠ x in 𝓝 a, x ∈ e.baseSet := e.open_baseSet.mem_nhds ha
  have hfbase : ∀ᶠ x in 𝓝 a, f x ∈ e'.baseSet :=
    hf.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hfa)
  filter_upwards [hω, hS, hbase, hfbase, hD] with x hωx hSx hx hfx hDx _
  rw [hread x hx hfx, hread a ha hfa, hωx hfx]
  -- `T x` carries the right-hand side to `ω'`, as `T a` does.
  rw [ContinuousLinearEquiv.toLinearEquiv_symm (T x hx hfx), ← _root_.Orientation.map_symm,
    Equiv.symm_apply_eq, hSx (T x hx hfx) (hcT x hDx hx hfx).symm,
    ContinuousLinearEquiv.toLinearEquiv_symm, ← _root_.Orientation.map_symm,
    Equiv.apply_symm_apply]

open Classical in
/-- The pullback of an orientation `o'` of `M'` along a `C¹` map `f : M → M'` whose manifold
derivative is invertible at every point: the tangent orientation at `x` is carried to that of `o'`
at `f x` by the derivative of `f` (`map_orientationAt_pullback`). It is the unique orientation
from which `f` preserves orientation everywhere (`eq_pullback_iff`). For a `C^n` local
diffeomorphism, `n ≠ 0`, invertibility of the derivative is
`IsLocalDiffeomorph.isInvertible_mfderiv`.

The hypothesis `hι` says that `ι` indexes orientations of the model of `M`; it follows from the
invertibility of the derivative unless `M` is empty. -/
def pullback (o' : Orientation I' M' ι) {f : M → M'} (hf : ContMDiff I I' 1 f)
    (hdf : ∀ x, (mfderiv I I' f x).IsInvertible) (hι : Fintype.card ι = finrank ℝ E) :
    Orientation I M ι :=
  -- The model orientation only selects a representative lift, which the quotient forgets.
  ofVectorBundleOrientation
    (((finBasisOfFinrankEq ℝ E hι.symm).reindex (Fintype.equivFin ι).symm).orientation) hι
    ⟨fun x ↦ _root_.Orientation.map ι (hdf x).choose.symm.toLinearEquiv (o'.orientationAt (f x)),
      fun a ↦ by
        have h := o'.toVectorBundleOrientation.eventually_mapOrientation_eq o'.card_eq
          (trivializationAt E' (TangentSpace I') (f a))
          (FiberBundle.mem_baseSet_trivializationAt' (f a))
        simp only [toVectorBundleOrientation_apply] at h
        exact eventually_mapOrientation_map_symm_eq (hf a) (fun x ↦ (hdf x).choose)
          (.of_forall fun x ↦ (hdf x).choose_spec) hι _ ((hf.continuous.tendsto a).eventually h)⟩

variable (o' : Orientation I' M' ι) {f : M → M'} (hf : ContMDiff I I' 1 f)
  (hdf : ∀ x, (mfderiv I I' f x).IsInvertible) (hι : Fintype.card ι = finrank ℝ E)

/-- The derivative of `f` carries the tangent orientations of the pullback orientation to those of
the original orientation. -/
theorem map_orientationAt_pullback (x : M) (D : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x))
    (hD : (D : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x) :
    _root_.Orientation.map ι D.toLinearEquiv ((o'.pullback hf hdf hι).orientationAt x) =
      o'.orientationAt (f x) := by
  have hDx : (hdf x).choose = D :=
    ContinuousLinearEquiv.coe_injective ((hdf x).choose_spec.trans hD.symm)
  simp only [pullback, orientationAt_ofVectorBundleOrientation, VectorBundleOrientation.coe_mk,
    hDx, ContinuousLinearEquiv.toLinearEquiv_symm, ← _root_.Orientation.map_symm,
    Equiv.apply_symm_apply]

/-- A map preserves orientation at every point from the pullback orientation. -/
@[simp]
theorem isOrientationPreservingAt_pullback (x : M) :
    IsOrientationPreservingAt (o'.pullback hf hdf hι) o' f x :=
  (isOrientationPreservingAt_iff_of_coe_eq _ o' f x (hdf x).choose (hdf x).choose_spec).mpr
    (map_orientationAt_pullback o' hf hdf hι x _ (hdf x).choose_spec)

end TauCeti.Manifold.Orientation

namespace Diffeomorph

open Set TauCeti.Manifold.Orientation
open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N]
  {ι : Type*} [Fintype ι] {n : ℕ∞ω}

variable [PreconnectedSpace M]

end Diffeomorph
