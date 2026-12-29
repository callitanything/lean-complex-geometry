/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/SpecialFunctions/JapaneseBracket/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Module.Ball
public import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The integral and the moments of the Japanese bracket

Mathlib proves that `x ↦ (1 + ‖x‖ ^ 2) ^ (-r / 2)` is integrable on a finite-dimensional real
normed space `V` of dimension `d` as soon as `d < r`
(`integrable_rpow_neg_one_add_norm_sq`). When `V` is moreover a real inner product space, this
file computes the integral against its canonical Lebesgue measure `volume`:

`∫ x : V, (1 + ‖x‖ ^ 2) ^ (-r / 2) = π ^ (d / 2) Γ((r - d) / 2) / Γ(r / 2)`.

Integrating in polar coordinates and substituting `u = ‖x‖ ^ 2` turns the integral into Euler's
second beta integral `∫₀^∞ u ^ (a - 1) (1 + u) ^ (-(a + b)) du = Β(a, b)` with `a = d / 2` and
`b = (r - d) / 2` (`TauCeti.integral_rpow_mul_one_add_rpow`, in the radial form
`TauCeti.integral_rpow_mul_one_add_sq_rpow`). For `r = d + 1` this is the
normalization of the multivariate Cauchy distribution and of the Poisson kernel of a half-space.

More generally, for every additive Haar measure `μ` and every real `p ≥ 0` with `d + p < r`, the
radial moment `∫ x, ‖x‖ ^ p (1 + ‖x‖ ^ 2) ^ (-r / 2) ∂μ` is the beta integral
`d μ(B(0, 1)) Β((d + p) / 2, (r - d - p) / 2) / 2`. The condition `d + p < r` records the decay
needed at infinity, and `p ≥ 0` excludes a singularity at the origin. The value of the integral
above is the case `p = 0`. These formulas are useful for rescaled Euclidean profiles, including
the moments of the Yamabe bubbles.

At the endpoint `p + d = r` the radial moment diverges logarithmically when `d > 0`. For the
rescaled profile `y ↦ 2 t / (t² + ‖y - b‖²)` raised to a natural power `m` with `p + d = 2 m`, the
file computes the moment truncated to a ball `B(b, R)` exactly, as an explicit logarithm minus a
partial logarithmic series, and bounds its distance to the logarithm by a harmonic number.

## Main declarations

* `TauCeti.integrable_rpow_neg_sq_add_norm_sq`: the rescaled bracket
  `x ↦ (c ^ 2 + ‖x‖ ^ 2) ^ (-r / 2)`, `c ≠ 0`, is integrable for every additive Haar measure.
* `TauCeti.integrable_one_add_norm_sq_rpow_sub`: the weight `x ↦ (1 + ‖x‖ ^ 2) ^ ((m - N) / 2)`
  is integrable when `m + d < N`, for every additive Haar measure.
* `TauCeti.integrable_add_norm_rpow_neg`, `TauCeti.integral_add_norm_rpow_neg`: integrability
  and rescaling of the shifted power `x ↦ (T + ‖x‖) ^ (-q)`, for every additive Haar measure.
* `TauCeti.norm_integral_le_max_mul_rpow_sub_mul_integral`: on a space of dimension `d < q`, an
  integral whose integrand is bounded by `T ^ (-q)` where `c ‖x‖ ≤ T` and by `‖x‖ ^ (-q)`
  elsewhere is `O(T ^ (d - q))`.
* `TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq`: for `r ≤ d` the bracket
  `x ↦ (1 + ‖x‖ ^ 2) ^ (-r / 2)` is not integrable over any open cone containing a nonzero vector.
* `TauCeti.integrable_rpow_neg_one_add_norm_sq_iff`: on a nontrivial space the bracket
  `x ↦ (1 + ‖x‖ ^ 2) ^ (-r / 2)` is integrable exactly when `d < r`.
* `TauCeti.memLp_two_one_add_norm_rpow_neg`: the power `x ↦ (1 + ‖x‖) ^ (-r)` is square
  integrable for `d < 2 r`, for every additive Haar measure.
* `TauCeti.integrable_one_add_norm_sq_rpow_neg_succ_div_two`: on `ℝⁿ` the weight
  `x ↦ (1 + ‖x‖ ^ 2) ^ (-(n + 1) / 2)` is integrable.
* `TauCeti.integrable_one_add_mul_norm_pow_mul_rpow_neg_one_add_norm_sq`: the weight
  `(1 + c ‖x‖) ^ i` times `(1 + ‖x‖ ^ 2) ^ (-r / 2)` is integrable when `dim V + i < r`.
* `TauCeti.integrable_one_add_norm_rpow_neg_add_one`: the weight `(1 + ‖x‖) ^ (-(n + 1))` is
  integrable on `ℝⁿ`.
* `TauCeti.integrable_norm_rpow_mul_rpow_neg_one_add_norm_sq`,
  `TauCeti.integral_norm_rpow_mul_rpow_neg_one_add_norm_sq`: integrability and value of the
  radial moments of the Japanese bracket, for every additive Haar measure.
* `TauCeti.integrableOn_pow_mul_div_sq_add_sq_pow`,
  `TauCeti.integrableOn_pow_mul_div_one_add_sq_pow`: integrability on `(0, ∞)` of the radial
  moments of the rescaled bracket.
* `TauCeti.sub_two_mul_integral_radial`,
  `TauCeti.sub_two_mul_integral_pow_mul_div_sq_add_sq_pow`: an identity between two radial
  moments of the rescaled bracket.
* `TauCeti.integral_pow_mul_div_add_sq_pow`: the radial integral of the truncated logarithmic
  moments.
* `TauCeti.setIntegral_ball_norm_sub_rpow_mul_div_add_norm_sub_sq_pow`,
  `TauCeti.abs_setIntegral_ball_norm_sub_rpow_mul_div_add_norm_sub_sq_pow_sub_mul_log_le`: the
  truncated logarithmic moments of the powers of the rescaled profile, exactly and up to a
  bounded error.
* `TauCeti.integral_rpow_neg_one_add_norm_sq`: the value of the integral on a real inner
  product space, for its canonical Lebesgue measure.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Module ProbabilityTheory Real Set Topology

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]

section Integrability

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

section Cone

open scoped Pointwise

end Cone

/-- The power `x ↦ (1 + ‖x‖) ^ (-r)` is square integrable for every additive Haar measure on a
finite-dimensional real normed space of dimension `d < 2 r`. -/
theorem memLp_two_one_add_norm_rpow_neg (μ : Measure V) [μ.IsAddHaarMeasure] {r : ℝ}
    (hr : (finrank ℝ V : ℝ) < 2 * r) : MemLp (fun x : V ↦ (1 + ‖x‖) ^ (-r)) 2 μ := by
  have hcont : Continuous fun x : V ↦ (1 + ‖x‖) ^ (-r) :=
    (continuous_const.add continuous_norm).rpow_const fun _ ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne'
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
    ((integrable_one_add_norm (μ := μ) hr).congr (.of_forall fun x ↦ ?_))
  beta_reduce
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- On `ℝⁿ` the Japanese bracket weight `⟨x⟩ ^ (-(n + 1))` is integrable for every additive Haar
measure, its decay exponent exceeding the dimension by one. -/
theorem integrable_one_add_norm_sq_rpow_neg_succ_div_two {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure] :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)) μ :=
  integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; linarith)

/-- A polynomial weight `(1 + c ‖x‖) ^ i`, `c ≥ 0`, times the Japanese bracket
`(1 + ‖x‖ ^ 2) ^ (-r / 2)` is integrable for every additive Haar measure when the decay exponent
exceeds `dim V + i`. -/
theorem integrable_one_add_mul_norm_pow_mul_rpow_neg_one_add_norm_sq (μ : Measure V)
    [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 ≤ c) (i : ℕ) {r : ℝ}
    (hr : (finrank ℝ V : ℝ) + i < r) :
    Integrable (fun x : V ↦ (1 + c * ‖x‖) ^ i * (1 + ‖x‖ ^ 2) ^ (-r / 2)) μ := by
  have hmajorant := (integrable_rpow_neg_one_add_norm_sq (E := V) (μ := μ)
    (show (finrank ℝ V : ℝ) < r - i by linarith)).const_mul ((1 + c) ^ i)
  refine hmajorant.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  have hA : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    (1 + c * ‖x‖) ^ i * (1 + ‖x‖ ^ 2) ^ (-r / 2)
        ≤ (1 + c) ^ i * (1 + ‖x‖ ^ 2) ^ ((i : ℝ) / 2) * (1 + ‖x‖ ^ 2) ^ (-r / 2) := by
          gcongr
          simpa only [abs_norm, Real.rpow_natCast] using
            Real.one_add_mul_abs_rpow_le ‖x‖ hc i.cast_nonneg
    _ = (1 + c) ^ i * (1 + ‖x‖ ^ 2) ^ (-(r - i) / 2) := by
          rw [mul_assoc, ← Real.rpow_add hA]
          ring_nf

/-- The decay weight `x ↦ (1 + ‖x‖) ^ (-(n + 1))` is integrable on `ℝⁿ`: Mathlib's
`integrable_one_add_norm` with the exponent one more than the dimension. -/
theorem integrable_one_add_norm_rpow_neg_add_one {n : ℕ} :
    Integrable fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ (-((n : ℝ) + 1)) :=
  integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)

end Integrability

section Moment

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

end Moment

section TruncatedMoment

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Truncated moments at the logarithmic endpoint

For `p + d = 2 m` with `m > 0` and `t ≠ 0`, the moment `∫ ‖x‖ ^ p (2 t / (t² + ‖x‖²)) ^ m` of the
`m`-th power of the rescaled bracket profile diverges logarithmically when `d > 0`, and the moments
truncated to a ball are computed instead. At `t = 0` the profile vanishes identically, so every
moment is zero and both sides of the truncated-moment formulas below are zero. In polar coordinates
about the centre, the integrand is `r ^ (2 m - 1) (2 t / (t² + r²)) ^ m`. For `t ≠ 0` and
`w = r² / (t² + r²)`, its antiderivative is
`(2 t) ^ m / 2 (log (t² + r²) - ∑_{k < m - 1} w ^ (k + 1) / (k + 1))`: the derivative of the
partial logarithmic series is a geometric sum in `w`. -/

end TruncatedMoment

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

end TauCeti
