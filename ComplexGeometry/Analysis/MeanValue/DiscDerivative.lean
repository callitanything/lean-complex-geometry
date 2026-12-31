module

public import ComplexGeometry.Analysis.MeanValue.CauchyRiemann
public import ComplexGeometry.Analysis.MeanValue.DiscKernel
public import ComplexGeometry.Analysis.MeanValue.MeanDerivative
public import ComplexGeometry.Analysis.MeanValue.RadialMean

/-!
# The Cauchy-Riemann operator and local averaging
-/

public section

open Function Complex MeasureTheory Filter Metric
open scoped Topology ContDiff

namespace ComplexGeometry.DiscKernel

variable {r : ℝ} (K : DiscKernel r)

theorem average_holomorphic {f : ℂ → ℂ} (hf : Continuous f) {z : ℂ}
    (hd : DifferentiableOn ℂ f (ball z r)) : K.average f z = f z := by
  rw [average, integral_radial_holomorphic K.weight K.continuous K.supp.subset K.radial f hf z hd,
    K.mass, one_smul]

theorem cauchyRiemann_average {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (z : ℂ) :
    cauchyRiemann (K.average f) z = K.average (cauchyRiemann f) z := by
  have h (v : ℂ) : fderiv ℝ (K.average f) z v =
      K.average (fun w ↦ fderiv ℝ f w v) z :=
    fderiv_weighted_mean K.weight K.continuous K.compactSupport f hf z v
  have hcont (v : ℂ) : Continuous (fun w ↦ fderiv ℝ f w v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hm : Continuous (fun w ↦ I * fderiv ℝ f w 1) := continuous_const.mul (hcont 1)
  rw [cauchyRiemann, h, h]
  conv_rhs => unfold cauchyRiemann
  rw [K.average_sub (hcont I) hm z]
  congr 1
  rw [average, average, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  exact mul_smul_comm _ _ _

/-- If a local continuous potential differs from its average by a constant,
it is real differentiable at the center. -/
theorem differentiableAt_of_difference {f : ℂ → ℂ} (hf : Continuous f) {z c : ℂ}
    (he : ∀ᶠ w in 𝓝 z, f w - K.average f w = c) : DifferentiableAt ℝ f z := by
  have h : f =ᶠ[𝓝 z] fun w ↦ K.average f w + c :=
    he.mono fun w hw ↦ (sub_eq_iff_eq_add'.mp hw)
  exact (((K.smooth_average hf).differentiable (by simp) z).add_const c).congr_of_eventuallyEq h

end ComplexGeometry.DiscKernel
