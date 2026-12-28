/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen, Riccardo Brasca
-/
-- Modified copy of TauCeti/Geometry/Manifold/Riemannian/Geodesic/Exponential.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Flow.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Riemannian exponential map

For a point `p` of a smooth finite-dimensional Riemannian manifold `M`, the exponential map sends
a tangent vector `v ∈ T_p M` to the point reached at time `1` by the maximal geodesic leaving `p`
with velocity `v`.  Its natural domain is the set of `v` whose maximal geodesic interval contains
`1`.

The map is defined as a total function which takes the junk value `p` outside its natural domain;
every theorem about its mathematical value carries the corresponding domain hypothesis.  The
homogeneity of maximal geodesics turns into the two basic facts relating the exponential map to
geodesics: `t` lies in the maximal interval of `v` exactly when `t • v` lies in the domain, and
then `exp_p (t • v)` is the maximal geodesic at time `t`.  In particular the domain is star-shaped
at `0`.  Smooth dependence of the maximal geodesic flow shows that the tangent vectors `z ∈ T_x M`
with `z` in the domain of `exp_x` form an open subset of the tangent bundle, on which
`z ↦ exp_x z` is smooth, being the geodesic flow at time `1` followed by the base projection.
Restricting to the fibre over `p`, the domain of `exp_p` is open and `exp_p` is smooth there.
Its differential at the origin is the identity of `T_p M`, once the tangent space to `T_p M` at
`0` is identified with `T_p M` itself by `NormedSpace.fromTangentSpace`; by the inverse function
theorem the exponential map is therefore a local diffeomorphism at `0`, the input to normal
neighbourhoods.  Finally, the domain is all of `T_p M` exactly when every geodesic leaving `p` is
defined for all time.

## Main definitions and results

* `TauCeti.Manifold.expDomain`: the natural domain of the exponential map at `p`.
* `TauCeti.Manifold.riemannianExp`: the exponential map at `p`.
* `TauCeti.Manifold.IsGeodesicallyCompleteAt`: every geodesic leaving `p` is defined for all time.
* `TauCeti.Manifold.IsGeodesicallyCompleteAt.geodesicInterval_eq_univ`: at such a point every
  maximal geodesic interval is the whole real line.
* `TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain`: the maximal interval of `v` is
  the set of times `t` with `t • v` in the domain.
* `TauCeti.Manifold.riemannianExp_smul`,
  `TauCeti.Manifold.isGeodesicCurveOnFrom_riemannianExp_smul`, and
  `TauCeti.Manifold.isGeodesicCurveOn_riemannianExp_smul_Icc`: `exp_p (t • v)` is the maximal
  geodesic at time `t`, on and off its natural interval (where both sides take the junk value), and
  therefore satisfies the geodesic equation on `geodesicInterval` and its closed subintervals.
* `TauCeti.Manifold.mem_expDomain_of_norm_le_dist`: a vector with `‖v‖ ≤ dist p (exp_p v)` lies
  in the domain, since off it `exp_p v` is the junk value `p`.
* `TauCeti.Manifold.starConvex_expDomain`: the domain is star-shaped at `0`.
* `TauCeti.Manifold.mem_expDomain_of_injective_mfderiv_riemannianExp`: an injective differential
  forces membership in the natural domain.
* `TauCeti.Manifold.isOpen_setOfPred_mem_expDomain` and
  `TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle`: on the tangent bundle, the domain of
  the exponential map is open and the exponential map is smooth there.
* `IsCompact.isCompact_riemannianExp_image_tangentDisc`: closed tangent discs of uniform
  radius over a compact base have compact exponential image when they lie in the domain.
* `TauCeti.Manifold.isOpen_expDomain`: the natural domain is open.
* `TauCeti.Manifold.contMDiffOn_riemannianExp`: the exponential map is smooth on its domain.
* `TauCeti.Manifold.curveVelocity_riemannianExp_add_smul` and
  `TauCeti.Manifold.curveVelocity_riemannianExp_smul`: velocities of affine and radial curves
  through the exponential map.
* `TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero`: the radial curve `s ↦ exp_p (s • v)`
  leaves `p` with velocity `v`.
* `TauCeti.Manifold.mfderiv_riemannianExp_zero`: the differential of the exponential map at `0`
  is the identity.
* `TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_zero`: the exponential map is a local
  diffeomorphism at `0`.
* `TauCeti.Manifold.continuousAt_norm_angular_riemannianExp_zero` and
  `TauCeti.Manifold.contDiffOn_inner_angular_riemannianExp`: regularity of the differential of the
  exponential map applied to a fixed tangent vector.
* `TauCeti.Manifold.radialVariation_eq_maximalGeodesic`,
  `TauCeti.Manifold.contMDiffAt_radialVariation` and
  `TauCeti.Manifold.eventually_acceleration_radialVariation_eq_zero`: the radial variation
  `exp_p (t • (v + u • w))` is a smooth family of geodesics.
* `TauCeti.Manifold.variationField_radialVariation`: the variation field of the radial variation
  is `t ↦ d(exp_p)_{t v}(t w)`.
* `TauCeti.Manifold.neg_mfderiv_riemannianExp_radial_mem_expDomain` and
  `TauCeti.Manifold.riemannianExp_neg_mfderiv_riemannianExp_radial`: reversing a radial geodesic at
  `exp_p v` lands in the domain of `exp_{exp_p v}` and returns to `p`.
* `TauCeti.Manifold.expDomain_eq_univ_iff`: the exponential map at `p` is defined on all of
  `T_p M` exactly when `M` is geodesically complete at `p`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §2, Prop. 2.9.
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Ch. 5, Prop. 5.19.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### The domain and the map -/

variable (I M) in
/-- The natural domain of the Riemannian exponential map at `p`: the tangent vectors `v` whose
maximal geodesic from `p` with initial velocity `v` is defined at time `1`. -/
def expDomain (p : M) : Set (TangentSpace I p) :=
  {v | (1 : ℝ) ∈ geodesicInterval I M p v}

variable (I M) in
/-- The Riemannian exponential map at `p`: the value at time `1` of the maximal geodesic from `p`
with initial velocity `v`.  Outside `expDomain I M p` it takes the junk value `p`. -/
def riemannianExp (p : M) (v : TangentSpace I p) : M :=
  maximalGeodesic I M p v 1

/-- A tangent vector lies in the domain of the exponential map exactly when its maximal geodesic
interval contains `1`. -/
@[simp] theorem mem_expDomain_iff {p : M} {v : TangentSpace I p} :
    v ∈ expDomain I M p ↔ (1 : ℝ) ∈ geodesicInterval I M p v :=
  Iff.rfl

/-- The exponential map is the maximal geodesic evaluated at time `1`. -/
theorem riemannianExp_def (p : M) (v : TangentSpace I p) :
    riemannianExp I M p v = maximalGeodesic I M p v 1 := by
  rfl

/-- The zero vector lies in the domain of the exponential map. -/
theorem zero_mem_expDomain (p : M) : (0 : TangentSpace I p) ∈ expDomain I M p := by
  simp only [mem_expDomain_iff, geodesicInterval_zero, mem_univ]

section Boundaryless

variable [I.Boundaryless]

/-- The exponential map sends the zero vector to the base point. -/
@[simp] theorem riemannianExp_zero [T2Space M] (p : M) :
    riemannianExp I M p 0 = p := by
  simp [riemannianExp_def]

/-- Outside its natural domain, the exponential map takes its junk value `p`. -/
@[simp] theorem riemannianExp_of_notMem_expDomain {p : M} {v : TangentSpace I p}
    (hv : v ∉ expDomain I M p) : riemannianExp I M p v = p :=
  maximalGeodesic_eq_of_not_mem (mt mem_expDomain_iff.2 hv)

section Metric

variable {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

end Metric

/-! ### Homogeneity -/

/-- **The domain of the exponential map along a ray.**  A time `t` lies in the maximal geodesic
interval of `v` exactly when `t • v` lies in the domain of the exponential map. -/
theorem mem_geodesicInterval_iff_smul_mem_expDomain {p : M} {v : TangentSpace I p} {t : ℝ} :
    t ∈ geodesicInterval I M p v ↔ t • v ∈ expDomain I M p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [mem_expDomain_iff, mem_geodesicInterval_smul_iff ht, mul_one]

/-- **The exponential map along a ray.**  For every `t`, the exponential of `t • v` is the maximal
geodesic from `p` with initial velocity `v` at time `t`: on the maximal interval this is the
homogeneity of maximal geodesics, while off it both sides take the junk value `p`. -/
theorem riemannianExp_smul [T2Space M]
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    riemannianExp I M p (t • v) = maximalGeodesic I M p v t := by
  by_cases ht : t ∈ geodesicInterval I M p v
  · have h1 : (1 : ℝ) ∈ geodesicInterval I M p (t • v) :=
      mem_expDomain_iff.1 (mem_geodesicInterval_iff_smul_mem_expDomain.1 ht)
    rw [riemannianExp_def, maximalGeodesic_smul h1, mul_one]
  · rw [riemannianExp_of_notMem_expDomain
        (mt mem_geodesicInterval_iff_smul_mem_expDomain.mpr ht),
      maximalGeodesic_eq_of_not_mem ht]

/-! ### Regularity -/

/-- Each tangent space is a charted space over itself (via the identity chart), so that
smoothness of maps out of a tangent space can be stated in the manifold API. -/
local instance tangentSpaceChartedSpace (p : M) :
    ChartedSpace (TangentSpace I p) (TangentSpace I p) :=
  chartedSpaceSelf (TangentSpace I p)

/-- **The domain of the exponential map in the tangent bundle is open**: the tangent vectors
`z ∈ T_x M` lying in the natural domain of `exp_x` form an open subset of `TM`. -/
theorem isOpen_setOfPred_mem_expDomain [T2Space M] :
    IsOpen {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} := by
  simp only [mem_expDomain_iff]
  exact isOpen_setOfPred_mem_geodesicInterval.preimage (continuous_id.prodMk continuous_const)

/-- **The exponential map is smooth on the tangent bundle.**  The map `z ↦ exp_x z`, for `z` a
tangent vector at `x`, is smooth on the open subset of `TM` where it is naturally defined: it is
the geodesic flow at time `1` followed by the base projection. -/
theorem contMDiffOn_riemannianExp_tangentBundle [T2Space M] :
    ContMDiffOn I.tangent I ∞ (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
      {z | z.snd ∈ expDomain I M z.proj} :=
  (contMDiffOn_maximalGeodesic.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    fun _ hz ↦ mem_expDomain_iff.1 hz).congr fun z _ ↦ riemannianExp_def z.proj z.snd

/-- The natural domain of the Riemannian exponential map is open. -/
theorem isOpen_expDomain [T2Space M] (p : M) :
    IsOpen (expDomain I M p) :=
  isOpen_setOfPred_mem_expDomain.preimage (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) p)

/-- The Riemannian exponential map is smooth on its natural domain. -/
theorem contMDiffOn_riemannianExp [T2Space M] (p : M) :
    ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞
      (riemannianExp I M p) (expDomain I M p) := by
  have hinitial : ContMDiff 𝓘(ℝ, TangentSpace I p) I.tangent ∞
      (fun v : TangentSpace I p ↦ TotalSpace.mk' E p v) :=
    contMDiff_tangentBundle_mk_constBase (I := I) (M := M) (n := ∞)
      ((tangentSpaceCastModel I p).toContinuousLinearMap.contMDiff (n := ∞)) p
  exact contMDiffOn_riemannianExp_tangentBundle.comp hinitial.contMDiffOn fun _ hv ↦ hv

/-- The Riemannian exponential map is smooth at every point of its natural domain. -/
theorem contMDiffAt_riemannianExp [T2Space M] {p : M}
    {v : TangentSpace I p} (hv : v ∈ expDomain I M p) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) v :=
  (contMDiffOn_riemannianExp (I := I) (M := M) p v hv).contMDiffAt
    (isOpen_expDomain (I := I) (M := M) p |>.mem_nhds hv)

/-! ### The derivative at the origin -/

/-- **The differential of the exponential map at the origin** sends every tangent vector to
itself. -/
@[simp] theorem mfderiv_riemannianExp_apply_zero [T2Space M] (p : M)
    (v : TangentSpace I p) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v = v := by
  have hd : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 :=
    (contMDiffAt_riemannianExp (zero_mem_expDomain p)).mdifferentiableAt (by simp)
  have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) (fun t : ℝ ↦ t • v) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).hasFDerivAt
    rw [one_smul] at h
    exact hasMFDerivAt_iff_hasFDerivAt.2 h
  have hexp : HasMFDerivAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) := by
    rw [zero_smul]
    exact hd.hasMFDerivAt
  have hray_eq : (riemannianExp I M p ∘ fun t : ℝ ↦ t • v) =ᶠ[𝓝 0] maximalGeodesic I M p v :=
    Filter.Eventually.of_forall fun t ↦ riemannianExp_smul p v t
  have hgeo := ((isGeodesicCurveOnFrom_maximalGeodesic p v).hasMFDerivAt_zero
    (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).congr_of_eventuallyEq_abuse
    hray_eq
  have hv : ((1 : ℝ →L[ℝ] ℝ).smulRight v) 1 = v := by
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  have hcomp :
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 ∘L
        (1 : ℝ →L[ℝ] ℝ).smulRight v) 1 =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v := by
    rw [ContinuousLinearMap.comp_apply]
    -- the argument of the differential lives in `TangentSpace 𝓘(ℝ, T_p M) 0`, which is the
    -- canonical identification of `T_p M` that `hv` is stated in
    exact congrArg _ hv
  exact hcomp.symm.trans
    ((DFunLike.congr_fun (hasMFDerivAt_unique (hexp.comp 0 hray) hgeo) (1 : ℝ)).trans hv)

/-- **The differential of the exponential map at the origin is the identity**, under the
canonical identification `NormedSpace.fromTangentSpace` of the tangent space to `T_p M` at `0`
with `T_p M`. -/
theorem mfderiv_riemannianExp_zero [T2Space M] (p : M) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 =
      (NormedSpace.fromTangentSpace (0 : TangentSpace I p)).toContinuousLinearMap := by
  ext v
  exact mfderiv_riemannianExp_apply_zero (I := I) p v

/-- The exponential map has the identity of `T_p M` as its derivative at the origin. -/
theorem hasMFDerivAt_riemannianExp_zero [T2Space M] (p : M) :
    HasMFDerivAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0
      (NormedSpace.fromTangentSpace (0 : TangentSpace I p)).toContinuousLinearMap := by
  rw [← mfderiv_riemannianExp_zero]
  exact ((contMDiffAt_riemannianExp (zero_mem_expDomain p)).mdifferentiableAt
    (by simp)).hasMFDerivAt

/-! ### Radial variations

The radial variation `F (u, t) = exp_p (t • (v + u • w))` of the geodesic `t ↦ exp_p (t • v)`
is the family of maximal geodesics leaving `p` with initial velocities `v + u • w`.  Its variation
field computes the differential of the exponential map, which is how the Gauss lemma and the
identification of that differential with Jacobi fields are proved.

Each statement takes the variation as a function `F` together with its defining equation, rather
than as the explicit two-parameter formula.  The fibre in which a velocity vector lives is indexed
by the point of the curve, so rewriting a radial curve into the maximal geodesic it equals has to
reach the index as well; that is possible for `F u` and not for the formula, whose index appears
already evaluated. -/

section RadialVariation

open CovariantDerivative

variable [T2Space M] {p : M} {v w : TangentSpace I p} {F : ℝ → ℝ → M}

end RadialVariation

/-! ### Regularity of the differential along a fixed direction -/

/-! ### Restarting and reversing a radial geodesic -/

end Boundaryless

/-! ### Completeness at a point -/

end TauCeti.Manifold

end
