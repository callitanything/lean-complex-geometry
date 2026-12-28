module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# A smooth radial probability kernel on a complex disc
-/

@[expose] public noncomputable section

open Function Metric MeasureTheory Filter
open scoped ContDiff Topology Convolution

namespace ComplexGeometry

/-- A nonnegative smooth radial weight with prescribed open support and mass one. -/
structure DiscKernel (r : ℝ) where
  weight : ℂ → ℝ
  positive : 0 < r
  smooth : ContDiff ℝ ∞ weight
  nonneg : ∀ t, 0 ≤ weight t
  supp : support weight = ball 0 r
  radial : ∀ x y, ‖x‖ = ‖y‖ → weight x = weight y
  mass : (∫ t : ℂ, weight t) = 1

namespace DiscKernel

variable {r : ℝ}

/-- Normalization of a smooth function of squared radius. -/
def of_pos (hr : 0 < r) : DiscKernel r := by
  let b := fun t : ℂ ↦ Real.smoothTransition (r ^ 2 - ‖t‖ ^ 2)
  have hb : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hs : support b = ball 0 r := by
    ext t
    rw [mem_support, mem_ball_zero_iff]
    simp only [b, ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le, sub_pos]
    exact sq_lt_sq₀ (norm_nonneg t) hr.le
  have hk : HasCompactSupport b :=
    .of_support_subset_isCompact (isCompact_closedBall 0 r) (hs ▸ ball_subset_closedBall)
  have hn : 0 ≤ b := fun _ ↦ Real.smoothTransition.nonneg _
  have hp : 0 < ∫ t : ℂ, b t :=
    hb.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk hn
      (show (0 : ℂ) ∈ support b by rw [hs]; exact mem_ball_self hr)
  refine ⟨fun t ↦ b t / ∫ w : ℂ, b w, hr, hb.div_const _, fun t ↦ div_nonneg (hn t) hp.le,
    ?_, ?_, ?_⟩
  · rw [← hs]
    ext t
    simp only [mem_support, ne_eq, div_eq_zero_iff, hp.ne', or_false]
  · intro x y h
    simp only [b, h]
  · rw [integral_div, div_self hp.ne']

variable (K : DiscKernel r)

theorem continuous : Continuous K.weight := K.smooth.continuous

theorem compactSupport : HasCompactSupport K.weight :=
  .of_support_subset_isCompact (isCompact_closedBall 0 r) (K.supp ▸ ball_subset_closedBall)

/-- Convolution acts on functions of arbitrary growth on the plane. -/
def average (f : ℂ → ℂ) (z : ℂ) := ∫ t : ℂ, K.weight t • f (z - t)

theorem smooth_average {f : ℂ → ℂ} (hf : Continuous f) :
    ContDiff ℝ ∞ (K.average f) :=
  K.compactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    K.smooth hf.locallyIntegrable

theorem integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Continuous f) (z : ℂ) :
    Integrable (fun t ↦ K.weight t • f (z - t)) :=
  (K.continuous.smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (K.compactSupport.smul_right)

theorem average_sub {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (z : ℂ) :
    K.average (fun w ↦ f w - g w) z = K.average f z - K.average g z := by
  simp only [average, smul_sub]
  rw [integral_sub (K.integrable hf z) (K.integrable hg z)]

theorem average_const (c z : ℂ) : K.average (fun _ ↦ c) z = c := by
  rw [average, integral_smul_const, K.mass, one_smul]

theorem average_shift (f : ℂ → ℂ) (z u : ℂ) :
    K.average (fun w ↦ f (w + u)) z = K.average f (z + u) := by
  simp only [average, sub_add_eq_add_sub]

theorem average_congr {f g : ℂ → ℂ} {z : ℂ}
    (h : Set.EqOn f g (ball z r)) : K.average f z = K.average g z := by
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : K.weight t = 0
  · simp [ht]
  have hm : t ∈ support K.weight := ht
  rw [K.supp, mem_ball_zero_iff] at hm
  rw [h (show z - t ∈ ball z r by simpa [mem_ball, dist_eq_norm] using hm)]

end DiscKernel

end ComplexGeometry
