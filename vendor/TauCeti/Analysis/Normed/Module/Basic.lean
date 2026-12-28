/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Module
import Mathlib.Data.Nat.Dist

/-!
# Basic lemmas on normed scalar actions and modules

This file collects elementary facts about scalar actions on seminormed additive groups and real
normed spaces:

* `LinearMap.eq_zero_of_norm_apply_le`: a linear map with globally bounded values over a
  nontrivially normed field is zero.
* `TauCeti.isOpen_exists_mem_norm_sum_lt`: existence of a small finite linear combination
  with coefficients in a fixed set is an open condition on a family of vectors.
* `RingHomIsometric.intCastRingHom`: in a seminormed ring in which `ℤ` acts isometrically and
  `‖1‖ = 1`, such as `ℝ` or `ℂ`, `Int.castRingHom R` preserves norms, making lemmas stated for a
  `RingHomIsometric` ring homomorphism (such as `Polynomial.supNorm_map`) apply to integer
  polynomials.
* `TauCeti.norm_sum_smul_le_sum_div_mul`: when scalar coefficients satisfy `‖a i‖ * r i ≤ b`
  against positive weights `r i`, the combination `∑ i ∈ s, a i • u i` has norm at most
  `(∑ i ∈ s, ‖u i‖ / r i) * b`; in particular, strict-generator representations yield uniformly
  norm-bounded preimages along linear maps.
* `TauCeti.norm_sum_smul_le_sum_norm_mul` and `TauCeti.norm_sum_smul_sub_smul_le`: when vectors
  satisfy `‖u i‖ ≤ C` (or perturbations satisfy `‖u i - v i‖ ≤ δ`) on `s`, the scalar-weighted sum
  `∑ i ∈ s, a i • u i` (or difference `∑ i ∈ s, a i • u i - ∑ i ∈ s, a i • v i`) has norm at most
  `(∑ i ∈ s, ‖a i‖) * C` (respectively `(∑ i ∈ s, ‖a i‖) * δ`).
* `TauCeti.norm_sum_range_smul_le_of_bounded_prefix` bounds a weighted sum by the prefix bound
  times the sum of the last weight's norm and the variation, using `Finset.sum_range_by_parts`.
  The nonnegative decreasing case gives `TauCeti.norm_sum_range_smul_le_of_antitoneOn` and
  the interval bound `TauCeti.norm_sum_Ioc_smul_le`.
* `TauCeti.norm_sqrt_smul_sq`: scaling a vector by `√a`, `a ≥ 0`, multiplies its squared norm by
  `a`.
* `TauCeti.norm_inv_sqrt_smul_sq`: scaling a vector by `(√a)⁻¹`, `a ≥ 0`, divides its squared
  norm by `a`.
* `TauCeti.norm_inv_smul_le_of_le_mul_norm_smul`: for `t ≠ 0`, a bound
  `‖v‖ ≤ C * ‖t • e‖` implies `‖t⁻¹ • v‖ ≤ C * ‖e‖`.
* `TauCeti.norm_sum_choose_smul_le`: a binomially weighted sum `∑ j ≤ r, (r choose j) • w j` of
  vectors of norm at most `c` has norm at most `2 ^ r * c`.
* `TauCeti.norm_neg_one_pow_smul`: the sign `(-1) ^ n` does not change norms.
* `TauCeti.eNorm_smul_sub_self_le`: `‖c • x - x‖ₑ ≤ (‖c‖ₑ + 1) ‖x‖ₑ`, the domination of the
  error of a scalar multiplier by `x` itself.
* `TauCeti.norm_smul_sq_div_add_norm_smul_sq`: the ratio `‖u‖² / (‖u‖² + ‖v‖²)` is unchanged when
  `u` and `v` are scaled by the same nonzero scalar.
* `TauCeti.norm_sq_add_norm_sq_ne_zero`: a nonzero pair `p` has `‖p.1‖² + ‖p.2‖² ≠ 0`.
* `TauCeti.norm_smul_add_smul_sq_le`: the Cauchy–Schwarz bound
  `‖a • v + b • w‖² ≤ (a² + b²) (‖v‖² + ‖w‖²)` for real scalars.
* `TauCeti.norm_one_sub_smul_add_smul_le`: closed balls are convex, so `‖(1 - s) • x + s • y‖ ≤ C`
  when `‖x‖ ≤ C`, `‖y‖ ≤ C` and `s ∈ [0, 1]`.
* `TauCeti.mul_norm_le_two_mul_norm_of_norm_sub_smul_le`: a vector within `K * a ^ 2` of the real
  multiple `a • v`, with `|a| * (2 * K) ≤ ‖v‖`, still has norm at least half of `|a| * ‖v‖`.
* `TauCeti.norm_smul_le_mul_norm_of_support_subset`: a multiplier bounded by `K` on a set
  containing the support of `f` gives `‖g • f‖ ≤ K ‖f‖` everywhere.
* `TauCeti.norm_smul_add_smul_sq_add_norm_neg_smul_add_smul_sq_le` and
  `TauCeti.le_two_mul_norm_smul_add_smul_sq_add_norm_neg_smul_add_smul_sq`: for the conformal
  linear map `(1, 0) ↦ (a, b)`, `(0, 1) ↦ (-b, a)` of the plane, the sum `‖X‖² + ‖Y‖²` of the
  squared norms of the values of a linear map on the coordinate vectors and the same sum
  `‖a • X + b • Y‖² + ‖(-b) • X + a • Y‖²` after composing with the conformal map agree up to the
  conformal factor `a² + b²` and a factor `2`. These compare `W^{1,2}` densities under a
  holomorphic change of coordinates.
* `TauCeti.edist_map_smul`: evaluating two linear maps at `r • a` scales their extended
  distance by `‖r‖ₑ`.
* `TauCeti.norm_div_norm_smul_le`: for a bounded real scalar action, rescaling a vector `y` by
  `τ / ‖y‖` gives a vector of norm at most `‖τ‖`, for any real `τ` (exactly `‖τ‖` when `‖y‖ ≠ 0`
  and the action preserves norms; `0` when `‖y‖ = 0`). In particular
  `TauCeti.norm_inv_norm_smul_le_one`: normalizing `y` by its norm gives a vector of norm at
  most `1`.
* `Continuous.div_norm_smul`: for a continuous real scalar action and continuous `τ` and `y`, the
  radial rescaling `p ↦ (τ p / ‖y p‖) • y p` is continuous as long as `τ` vanishes on the frontier
  of the locus where `‖y‖` vanishes.
* `TauCeti.norm_le_norm_inv_two_smul_add_add_norm_inv_two_smul_sub`: splitting `x` into the
  midpoint `2⁻¹ • (x + y)` and the half difference `2⁻¹ • (x - y)` bounds `‖x‖` by the sum of
  their norms, for instance `‖F‖ ≤ ‖F⁺‖ + ‖F⁻‖` for the self-dual and anti-self-dual parts.
* `TauCeti.enorm_le_max_enorm_sub_enorm_neg_sub`: on a real seminormed space, a point `c` is at
  extended distance at least `‖x‖ₑ` from `x` or from `-x`.
* `TauCeti.exists_nsmul_eq_and_norm_eq_div`: on a real normed space every `x` is `n • y` with
  `‖y‖ = ‖x‖ / n`, for `n ≠ 0`.
* `TauCeti.nonneg_of_forall_norm_eq_abs_le`: a bound on the absolute values of a real function on
  a sphere of nonnegative radius in a nontrivial real normed space is nonnegative.
* `IsOpen.diam_pos`: a nonempty bounded open set in a nontrivial real normed space has positive
  diameter.
* `Metric.norm_inv_diam_smul_sub_le_one`: the difference of two points of a set, rescaled by its
  diameter, has norm at most one.
* `Units.norm_coe_zpow_smul`, `Units.exists_zpow_smul_mem_annulus`: on the nonzero vectors of a
  normed space, the dilation by `cᵏ` for a unit `c` of the scalar field multiplies norms by
  `‖c‖ ^ k`, so for `1 < ‖c‖` every orbit meets the annulus `1 ≤ ‖v‖ < ‖c‖`.
* `Units.coe_zpow_smul_of_eq_algebraMap`: a unit that is the image of a real `r` acts on nonzero
  vectors by powers of `r`.
* `LipschitzWith.smul_const`: if a scalar function `f` is `K`-Lipschitz, then `y ↦ f y • c` is
  `K ‖c‖`-Lipschitz.
* `LinearMap.norm_apply_le_sum_norm_mul`: for a semilinear map `L : (ι → R) →ₛₗ[σ] F` on a
  finite product over a semiring, into a seminormed group with a bounded scalar action of a
  seminormed ring `S`, the values at the coordinate vectors bound every value:
  `‖L v‖ ≤ ∑ j, ‖σ (v j)‖ * ‖L (Pi.single j 1)‖`. For the sup norm, `‖σ r‖ ≤ ‖r‖` and a bound `M`
  on the values at the coordinate vectors this gives `‖L v‖ ≤ #ι * ‖v‖ * M`.
* `LinearMap.norm_inv_smul_sub_apply`: for a semilinear map `L : E →ₛₗ[σ] F` from any module `E`
  over a semiring, neither of which needs a norm, into a seminormed group with a bounded scalar
  action of a normed division ring, and `σ t ≠ 0`, rescaling by `(σ t)⁻¹` turns the error at
  `t • v` into the error at `v`: `‖(σ t)⁻¹ • w - L v‖ = ‖σ t‖⁻¹ * ‖w - L (t • v)‖`. No continuity
  of `L` is needed.
* `NormedSpace.Core.induced`: pulling back a `NormedSpace.Core` along an injective
  norm-preserving linear map.
* `NormedAddCommGroup.ofCore_toPseudoMetricSpace`,
  `NormedAddCommGroup.ofCore_toTopologicalSpace`, and
  `NormedAddCommGroup.completeSpace_ofCore`: constructing a `NormedAddCommGroup` via `ofCore`
  on a type already carrying a `SeminormedAddCommGroup` recovers the same pseudometric,
  topological, and completeness structures.

The coordinate bound is adapted from [KLS](https://github.com/human-ai-mathematics/kls-lean),
commit `65810c73f9dd7945fc646ab484cb19d673f5291d`,
`formalization/FunctionalInequalities/Analysis/Sard/Disk.lean`.
-/

public section

namespace TauCeti

/-- If each vector `u i` on `s` has norm at most `C`, then
`‖∑ i ∈ s, a i • u i‖ ≤ (∑ i ∈ s, ‖a i‖) * C`. -/
theorem norm_sum_smul_le_sum_norm_mul {ι A E : Type*} [SeminormedAddGroup A]
    [SeminormedAddCommGroup E] [SMulZeroClass A E] [IsBoundedSMul A E] {s : Finset ι}
    {a : ι → A} {u : ι → E} {C : ℝ} (hu : ∀ i ∈ s, ‖u i‖ ≤ C) :
    ‖∑ i ∈ s, a i • u i‖ ≤ (∑ i ∈ s, ‖a i‖) * C := by
  rw [Finset.sum_mul]
  exact norm_sum_le_of_le s fun i hi ↦
    (norm_smul_le (a i) (u i)).trans (mul_le_mul_of_nonneg_left (hu i hi) (norm_nonneg (a i)))

section SummationByParts

open Finset

end SummationByParts

end TauCeti

namespace Units

section Norm

/-! ### Norms of dilated nonzero vectors -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The dilation by `cᵏ` multiplies the norm of a nonzero vector by `‖c‖ ^ k`. -/
theorem norm_coe_zpow_smul (c : 𝕜ˣ) (k : ℤ) (v : {v : E // v ≠ 0}) :
    ‖((c ^ k • v : {v : E // v ≠ 0}) : E)‖ = ‖(c : 𝕜)‖ ^ k * ‖(v : E)‖ := by
  rw [Units.smul_coe, Units.smul_def, norm_smul, Units.val_zpow_eq_zpow_val, norm_zpow]

/-- For `1 < ‖c‖` every nonzero vector has a multiple by a power of `c` in the annulus
`1 ≤ ‖v‖ < ‖c‖`. -/
theorem exists_zpow_smul_mem_annulus {c : 𝕜ˣ} (hc : 1 < ‖(c : 𝕜)‖) (v : {v : E // v ≠ 0}) :
    ∃ k : ℤ, 1 ≤ ‖((c ^ k • v : {v : E // v ≠ 0}) : E)‖ ∧
      ‖((c ^ k • v : {v : E // v ≠ 0}) : E)‖ < ‖(c : 𝕜)‖ := by
  obtain ⟨k, -, hk₂, hk₁, -⟩ := rescale_to_shell_zpow hc (one_pos.trans hc) v.property
  rw [div_self (one_pos.trans hc).ne'] at hk₁
  refine ⟨k, ?_, ?_⟩ <;>
    rwa [Units.smul_coe, Units.smul_def, Units.val_zpow_eq_zpow_val]

end Norm

end Units

namespace LinearMap

/-- The value of a semilinear map `L : (ι → R) →ₛₗ[σ] F` on a finite product at a vector `v` is
bounded by `∑ j, ‖σ (v j)‖ * ‖L (Pi.single j 1)‖`, its values at the coordinate vectors weighted
by the coordinates of `v`, when `S` acts on `F` with bounded scalar action. -/
theorem norm_apply_le_sum_norm_mul {ι R S F : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    [SeminormedRing S] [SeminormedAddCommGroup F] [Module S F] [IsBoundedSMul S F] {σ : R →+* S}
    (L : (ι → R) →ₛₗ[σ] F) (v : ι → R) :
    ‖L v‖ ≤ ∑ j, ‖σ (v j)‖ * ‖L (Pi.single j 1)‖ := by
  -- Expand `v` in the coordinate vectors.
  have hv : L v = ∑ j, σ (v j) • L (Pi.single j 1) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    simp only [map_sum, ← map_smulₛₗ, ← Pi.single_smul', smul_eq_mul, mul_one]
  exact hv ▸ norm_sum_le_of_le _ fun j _ ↦ norm_smul_le _ _

section Rescale

variable {𝕜 𝕜₂ E F : Type*} [Semiring 𝕜] [NormedDivisionRing 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
  [AddCommMonoid E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜₂ F] [IsBoundedSMul 𝕜₂ F]

end Rescale

end LinearMap

end
