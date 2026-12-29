/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/DifferentialForm/Stokes.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.CylinderHomotopy
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
public import TauCeti.MeasureTheory.Integral.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.Calculus.DifferentialForm.Const

/-!
# Stokes' formula for one-forms on rectangles and annuli

The integral of the exterior derivative of a vector-valued real one-form over a rectangle or
closed annulus is its positively oriented boundary integral. Zero inner radius gives the disc
formula. Only C¹ regularity near the region of integration is required; in the annular
case no regularity on the missing inner disc is needed. On a rectangle it suffices that the form
be continuous on the closed rectangle and differentiable inside, with integrable exterior
derivative (`TauCeti.integral_prod_Icc_eq_of_extDeriv_eq`). This gives the formula on a
closed upper half-annulus for forms that are only regular up to its diameter, such as forms built
from one-sided derivatives of maps on a half-plane, in terms of a continuous extension of the
exterior derivative to the closed half-annulus
(`TauCeti.integral_upperHalfAnnulus_eq_of_extDeriv_eq`); its boundary consists of two half-circles
and two segments of the diameter. On a rectangle the formula is stated both
for the set integral over `Icc a b` (`TauCeti.integral_extDeriv_prod_Icc`) and for the iterated
integral over oriented intervals (`TauCeti.integral2_extDeriv`). For a scalar one-form
`f_s ds + f_t dt` it is Green's theorem `TauCeti.integral_fderiv_sub_fderiv_Icc`, written in
terms of the partial derivatives `∂_s f_t - ∂_t f_s`.

One dimension up, the integral of a closed two-form over the boundary of a cube vanishes: its
integrals over the top and bottom faces differ by the signed integrals over the four side faces
(`TauCeti.integral2_slice_sub_eq_sides`). This follows from the rectangle formula applied to the
cylinder homotopy operator `TauCeti.cylinderHomotopy`, a primitive of the difference of the top
and bottom slices of a closed form. Pulled back along a homotopy of maps into a manifold, it gives
the homotopy invariance of integrals of closed two-forms over cylinders.

Unlike the bilinear-pairing version of Green's formula, these results apply to arbitrary
one-forms, including pullbacks of Liouville forms from exact symplectic manifolds. They
provide the area calculation used to exclude holomorphic discs with exact Lagrangian boundary.

The proofs use Mathlib's rectangular divergence theorem, naturality of the exterior
derivative, and the polar change of variables. Applying the rectangle formula to the polar
pullback gives the annulus formula: the seam edges cancel, and the radial Jacobian is given by
`extDeriv_pullback_polarCoord_symm_apply`. On an open disc, a one-form which is `C¹` inside and
only continuous up to the boundary circle still satisfies Stokes' formula when its exterior
derivative is integrable (`TauCeti.integral_extDeriv_ball`): apply the closed-disc formula on the
concentric discs of radius `s < r` and let `s` tend to `r`. The bilinear Green formulas in
`TauCeti.MeasureTheory.Integral.DivergenceTheorem` are special cases.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 16 (Stokes' theorem).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Section 4.1 (symplectic area and exactness).
-/

public section

open MeasureTheory Set Complex
open scoped Real

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Stokes' formula on a rectangle for a one-form `ω` that is continuous on the closed rectangle
and differentiable in its interior, where its exterior derivative on `((1, 0), (0, 1))` agrees with
a function `dω` integrable on the closed rectangle. The right and bottom edges have positive signs;
the left and top edges have negative signs. -/
theorem integral_prod_Icc_eq_of_extDeriv_eq
    {ω : (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] F} {dω : ℝ × ℝ → F} {a b : ℝ × ℝ} (hab : a ≤ b)
    (hc : ContinuousOn ω (Icc a b))
    (hd : ∀ z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2,
      DifferentiableAt ℝ ω z ∧ extDeriv ω z ![(1, 0), (0, 1)] = dω z)
    (hi : IntegrableOn dω (Icc a b)) :
    (∫ z in Icc a b, dω z) =
      ((∫ t in a.2..b.2, ω (b.1, t) (fun _ ↦ (0, 1))) -
        ∫ t in a.2..b.2, ω (a.1, t) (fun _ ↦ (0, 1))) -
      ((∫ s in a.1..b.1, ω (s, b.2) (fun _ ↦ (1, 0))) -
        ∫ s in a.1..b.1, ω (s, a.2) (fun _ ↦ (1, 0))) := by
  let f := fun z ↦ ω z (fun _ ↦ (0, 1))
  let g := fun z ↦ -ω z (fun _ ↦ (1, 0))
  set U : Set (ℝ × ℝ) := Ioo a.1 b.1 ×ˢ Ioo a.2 b.2
  have hU : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  have hf z (hz : z ∈ U) := (hd z hz).1.hasFDerivAt.continuousAlternatingMap_apply_const
    (fun _ ↦ ((0, 1) : ℝ × ℝ))
  have hg z (hz : z ∈ U) : HasFDerivAt g
      (-(fderiv ℝ ω z).flipAlternating fun _ ↦ ((1, 0) : ℝ × ℝ)) z :=
    ((hd z hz).1.hasFDerivAt.continuousAlternatingMap_apply_const
      (fun _ ↦ ((1, 0) : ℝ × ℝ))).neg
  have hcurl z (hz : z ∈ U) :
      fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1) = dω z := by
    rw [← (hd z hz).2]
    simp [f, g, extDeriv_apply_pair_of_differentiableAt (hd z hz).1, sub_eq_add_neg]
  -- The boundary of the rectangle is null, so only the interior matters.
  have hIoo : U =ᵐ[volume] Icc a b := by
    rw [Icc_prod_eq, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hi' : IntegrableOn (fun z ↦ fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1)) (Icc a b) :=
    (((hi.congr_set_ae hIoo).congr_fun (fun z hz ↦ (hcurl z hz).symm) hU)).congr_set_ae
      hIoo.symm
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g (fderiv ℝ f) (fderiv ℝ g) a b
    hab ((ContinuousAlternatingMap.apply ℝ _ F _).continuous.comp_continuousOn hc)
    ((ContinuousAlternatingMap.apply ℝ _ F _).continuous.comp_continuousOn hc).neg
    (fun z hz ↦ (hf z hz).differentiableAt.hasFDerivAt)
    (fun z hz ↦ (hg z hz).differentiableAt.hasFDerivAt) hi'
  rw [setIntegral_congr_set hIoo.symm, setIntegral_congr_fun hU hcurl,
    setIntegral_congr_set hIoo] at h
  simp only [f, g, intervalIntegral.integral_neg] at h
  rw [h]
  abel

/-- Stokes' formula on a rectangle for a one-form that is C¹ near the closed rectangle.
The right and bottom edges have positive signs; the left and top edges have negative signs. -/
theorem integral_extDeriv_prod_Icc
    {ω : (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] F} {a b : ℝ × ℝ}
    (hab : a ≤ b) (hω : ∀ z ∈ Icc a b, ContDiffAt ℝ 1 ω z) :
    (∫ z in Icc a b, extDeriv ω z ![(1, 0), (0, 1)]) =
      ((∫ t in a.2..b.2, ω (b.1, t) (fun _ ↦ (0, 1))) -
        ∫ t in a.2..b.2, ω (a.1, t) (fun _ ↦ (0, 1))) -
      ((∫ s in a.1..b.1, ω (s, b.2) (fun _ ↦ (1, 0))) -
        ∫ s in a.1..b.1, ω (s, a.2) (fun _ ↦ (1, 0))) := by
  have hsub : Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 ⊆ Icc a b := by
    rw [Icc_prod_eq]
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  exact integral_prod_Icc_eq_of_extDeriv_eq hab
    (fun z hz ↦ (hω z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ ⟨(hω z (hsub hz)).differentiableAt one_ne_zero, rfl⟩)
    ((continuousOn_of_forall_continuousAt fun z hz ↦
      continuousAt_extDeriv_apply (hω z hz) _).integrableOn_compact isCompact_Icc)

section Green

variable {U : Set (ℝ × ℝ)} {fs ft : ℝ × ℝ → ℝ} {a b : ℝ × ℝ}

end Green

/-- The exterior derivative of a one-form pulled back by the translated polar map,
evaluated on the standard pair, includes exactly the radial Jacobian. -/
theorem extDeriv_pullback_polarCoord_symm_apply
    {ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F} (z₀ : ℂ) (p : ℝ × ℝ)
    (hω : DifferentiableAt ℝ ω (z₀ + Complex.polarCoord.symm p)) :
    extDeriv (fun q ↦ (ω (z₀ + Complex.polarCoord.symm q)).compContinuousLinearMap
      (fderiv ℝ (fun q ↦ z₀ + Complex.polarCoord.symm q) q)) p ![(1, 0), (0, 1)] =
      p.1 • extDeriv ω (z₀ + Complex.polarCoord.symm p) ![1, I] := by
  rw [extDeriv_pullback (f := fun q ↦ z₀ + Complex.polarCoord.symm q) hω
    (contDiff_add_polarCoord_symm z₀ (n := 2)).contDiffAt (by norm_num),
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hvec : (fun i ↦ fderiv ℝ (fun q ↦ z₀ + Complex.polarCoord.symm q) p
      (![(1, 0), (0, 1)] i)) = ![exp (p.2 * I), circleMap 0 p.1 p.2 * I] := by
    funext i
    rw [(hasFDerivAt_add_polarCoord_symm p z₀).fderiv]
    -- At each Fin index, both length-two vectors reduce definitionally to their entries.
    fin_cases i
    · exact fderivComplexPolarCoordSymm_apply_one_zero p
    · exact fderivComplexPolarCoordSymm_apply_zero_one p
  simp only [Function.comp_def, hvec]
  -- Convert the derivative of the one-form to a bilinear map for the polar Jacobian identity.
  let C : (ℂ [⋀^Fin 1]→L[ℝ] F) →L[ℝ] ℂ →L[ℝ] F :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  let B := C.comp (fderiv ℝ ω (z₀ + Complex.polarCoord.symm p))
  have hB v w : B v w = (fderiv ℝ ω (z₀ + Complex.polarCoord.symm p) v) (fun _ ↦ w) := by
    simp [B, C, ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply]
  simpa only [extDeriv_apply_pair, ContinuousLinearMap.toLinearMap₁₂_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coeLMₛₗ_apply,
    ContinuousLinearMap.coe_coe, LinearMap.id_apply, hB] using
    B.toLinearMap₁₂.apply_exp_circleMap_sub_swap (LinearMap.id) p.1 p.2

/-- The pullback of a one-form on `ℂ` along the translated inverse polar map
`p ↦ z₀ + p.1 e^{i p.2}`. -/
private noncomputable def polarPullback (ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F) (z₀ : ℂ) :
    ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] F :=
  fun p ↦ (ω (z₀ + Complex.polarCoord.symm p)).compContinuousLinearMap
    (fderiv ℝ (fun q ↦ z₀ + Complex.polarCoord.symm q) p)

/-- The polar pullback on the radial vector is the form on the unit radial vector `e^{iθ}`. -/
private theorem polarPullback_apply_radial (ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F) (z₀ : ℂ) (r θ : ℝ) :
    polarPullback ω z₀ (r, θ) (fun _ ↦ (1, 0)) = ω (circleMap z₀ r θ) (fun _ ↦ exp (θ * I)) := by
  have hd : fderiv ℝ (fun q ↦ z₀ + Complex.polarCoord.symm q) (r, θ) (1, 0) = exp (θ * I) := by
    simp only [(hasFDerivAt_add_polarCoord_symm (r, θ) z₀).fderiv,
      fderivComplexPolarCoordSymm_apply_one_zero]
  simp only [polarPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, hd]
  rw [add_polarCoord_symm_eq_circleMap]

/-- The polar pullback on the angular vector is the form on the circle velocity. -/
private theorem polarPullback_apply_angular (ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F) (z₀ : ℂ) (r θ : ℝ) :
    polarPullback ω z₀ (r, θ) (fun _ ↦ (0, 1)) =
      ω (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * I) := by
  have hd : fderiv ℝ (fun q ↦ z₀ + Complex.polarCoord.symm q) (r, θ) (0, 1) =
      circleMap 0 r θ * I := by
    simp only [(hasFDerivAt_add_polarCoord_symm (r, θ) z₀).fderiv,
      fderivComplexPolarCoordSymm_apply_zero_one]
  simp only [polarPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, hd]
  rw [add_polarCoord_symm_eq_circleMap]

/-- Stokes' formula for a real one-form near a closed annulus. Both circles are traversed
counterclockwise; the inner circle is subtracted. The inner radius may be zero. -/
theorem integral_extDeriv_annulus
    {ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F} (z₀ : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hω : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 ω z) :
    (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, extDeriv ω z ![1, I]) =
      (∫ θ in -π..π, ω (circleMap z₀ b θ) (fun _ ↦ circleMap 0 b θ * I)) -
        ∫ θ in -π..π, ω (circleMap z₀ a θ) (fun _ ↦ circleMap 0 a θ * I) := by
  -- Pull back to a polar rectangle. The pullback is C¹ even at radius zero.
  have hmem (p : ℝ × ℝ) (hp : p ∈ Icc (a, -π) (b, π)) :
      z₀ + Complex.polarCoord.symm p ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} :=
    add_polarCoord_symm_mem_annulus z₀ ha ⟨hp.1.1, hp.2.1⟩
  have hη p (hp : p ∈ Icc (a, -π) (b, π)) : ContDiffAt ℝ 1 (polarPullback ω z₀) p :=
    (contDiff_add_polarCoord_symm z₀).contDiffAt.differentialForm_pullback (hω _ (hmem p hp))
  have hgreen := integral_extDeriv_prod_Icc
    (a := (a, -π)) (b := (b, π)) ⟨hab, by linarith [Real.pi_pos]⟩ hη
  -- Naturality and the polar Jacobian convert the interior integral back to the annulus.
  have harea : (∫ p in Icc (a, -π) (b, π), extDeriv (polarPullback ω z₀) p ![(1, 0), (0, 1)]) =
      ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, extDeriv ω z ![1, I] := by
    rw [← Complex.integral_comp_polarCoord_symm_Icc _ z₀ ha]
    exact setIntegral_congr_fun measurableSet_Icc fun p hp ↦
      extDeriv_pullback_polarCoord_symm_apply z₀ p
        ((hω _ (hmem p hp)).differentiableAt one_ne_zero)
  -- The radial edges give the two circles; the angular seam edges cancel.
  have hseam : (∫ r in a..b, polarPullback ω z₀ (r, π) (fun _ ↦ (1, 0))) =
      ∫ r in a..b, polarPullback ω z₀ (r, -π) (fun _ ↦ (1, 0)) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp [polarPullback_apply_radial, circleMap, Complex.exp_mul_I]
  simp only [polarPullback_apply_angular] at hgreen
  rw [harea, hseam, sub_self, sub_zero] at hgreen
  exact hgreen

/-- Stokes' formula on a closed disc. The tangent vector in the boundary integral is the
derivative of the counterclockwise circle parametrization. -/
theorem integral_extDeriv_closedBall
    {ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F} {z₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hω : ∀ z ∈ Metric.closedBall z₀ r, ContDiffAt ℝ 1 ω z) :
    (∫ z in Metric.closedBall z₀ r, extDeriv ω z ![1, I]) =
      ∫ θ in -π..π, ω (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * I) := by
  have hset : {z : ℂ | 0 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r} = Metric.closedBall z₀ r := by
    ext z
    simp [Metric.mem_closedBall, dist_eq_norm]
  have h := integral_extDeriv_annulus z₀ le_rfl hr (hset.symm ▸ hω)
  rw [hset] at h
  have hz : (fun θ : ℝ ↦ ω (circleMap z₀ 0 θ)
      (fun _ ↦ circleMap 0 0 θ * I)) = fun _ ↦ (0 : F) := by
    funext θ
    simp only [circleMap_zero_radius, Function.const_apply, zero_mul]
    exact (ω z₀).map_coord_zero 0 rfl
  rw [hz, intervalIntegral.integral_zero, sub_zero] at h
  exact h

end TauCeti
