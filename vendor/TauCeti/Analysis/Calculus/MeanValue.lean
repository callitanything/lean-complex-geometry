/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/MeanValue.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.Ball
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Mean value estimates

## Exact increments along continuous real paths

`ContinuousOn.exists_deriv_comp_mul_sub_eq` realizes the mean value derivative at a time
on a continuous real path. This supplies the exact per-cell increments used in the
finite-variation chain rule, without requiring the path itself to be differentiable.

## A directional mean value inequality

The mean value inequality only needs control of the derivative in the direction of the
chord being estimated, not an operator norm bound. This is useful on lower-dimensional
simplices, where derivatives are determined only on tangent directions, and when estimating
a parametrized map in terms of the size of its geometric chord.

The argument follows Mathlib's `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`,
using its one-variable mean value inequality along the same line segment.

## Escaping a superlevel set at bounded speed

Let `w` be a differentiable real function on a real normed space whose derivative has norm at
most `L` on the band `{a ≤ w ≤ b}`. Starting from a point where `w ≥ b`, the function cannot reach
the level `a` within distance `(b - a) / L` (`TauCeti.lt_apply_add_of_norm_fderiv_le`).
Consequently the outer shell of the `r`-thickening of `{w ≥ 0}` lies in `{-(L r) < w < 0}` when
`‖Dw‖ ≤ L` on `{-(L r) ≤ w ≤ 0}`
(`Differentiable.thickening_sdiff_subset_preimage_Ioo_of_norm_fderiv_le`).

Mathlib's `Convex.norm_image_sub_le_of_norm_fderiv_le` needs the derivative bound along the
whole segment; here it is only assumed on the band, which is what is available near a level set
of a function whose gradient is controlled only there. The proof applies the one-variable mean
value theorem on the part of the segment where the function crosses the band.

The file also records the one-variable form of Mathlib's
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`, bounding the increment of a function
against a fixed derivative `φ` (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le'`).

For a map whose derivative is `α`-Hölder with constant `H` on the closed ball of radius `R` about
`x`, the linearization error at `x` of an increment between two points of that ball is at most
`H R^α` times the increment (`TauCeti.norm_sub_sub_le_of_holderOnWith`).

A map with derivative `f' x` at every point and `‖f' x‖ ≤ K` is `K`-Lipschitz
(`TauCeti.lipschitzWith_of_norm_hasFDerivAt_le`), the `HasFDerivAt` form of Mathlib's
`lipschitzWith_of_nnNorm_fderiv_le`.

## Integrating a little-o derivative bound

If `f` is differentiable near `a` and `Df(x) = o(‖x - a‖ ^ r)` as `x → a`, where `r ≥ 0`, then
`f(x) - f(a) = o(‖x - a‖ ^ (r + 1))`, by the mean value inequality on balls about `a`
(`TauCeti.sub_isLittleO_norm_rpow_add_one_of_fderiv`). This is the little-o counterpart of
Mathlib's `sub_isBigO_norm_rpow_add_one_of_fderiv`.

## Along a polygonal path

On a set that is not convex, the mean value inequality still bounds the increment of a function
along any polygonal path inside the set by the derivative bound times the length of the path
(`TauCeti.norm_image_sub_le_of_norm_fderiv_le_of_segment_subset`, for three segments).

## Constancy on a relatively open part of a convex set

A function whose derivative within `Ω ∩ s` vanishes, for `Ω` open and `s` convex, is constant on
`Ω ∩ s` when that set is preconnected (`Convex.is_const_of_fderivWithin_inter_eq_zero`), since
near each of its points `Ω ∩ s` is the convex set `ball ∩ s`. For `s` a closed half-space this is
constancy up to the boundary of a half-disc.

## Space-time functions vanishing outside a time interval

A function of time and space with derivative bounded by `C` that vanishes outside the time
interval `(a, b)` is bounded by `C (b - a)`, by the mean value inequality from its value at the
time `a` (`TauCeti.norm_le_mul_sub_of_forall_notMem_Ioo_eq_zero`).

## A uniform first-order remainder estimate

If `G` is differentiable on `s` with a derivative `G'` uniformly continuous there, one radius
`η` serves at every centre: on each ball of radius at most `η` inside `s`, the first-order
remainder of `G` against its derivative at the centre is at most `c` times the increment
(`UniformContinuousOn.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt`). This is the pointwise
estimate behind the differentiability of superposition operators. It is the one-member case of the
same estimate for a family of maps `G i` whose derivatives are uniformly equicontinuous, with one
radius serving every member
(`UniformEquicontinuousOn.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt`); such families arise as
the maps `x ↦ V t x` of a time-dependent vector field `V`.

## Comparing maps with nearby derivatives

If two maps on a convex set have derivatives within `ε` of a common linear map and agree at a
point `y`, then by the mean value inequality applied to their difference they stay within
`2 ε ‖x - y‖` of each other (`Convex.norm_sub_le_of_norm_hasFDerivWithin_sub_le`).
This compares a map to a model agreeing with it to first order before splicing them together
(`TauCeti.Analysis.Calculus.Splice`).

For a family of operators `Φ : E → Λ →L[𝕜] F` whose pointwise derivatives stay within `C` of a
fixed `L` in operator norm, the mean value inequality applied to each `w ↦ Φ w f` bounds the
operator norm of `Φ z - Φ y - L.flip (z - y)` by `C ‖z - y‖`
(`Convex.norm_sub_sub_flip_le_of_norm_hasFDerivWithin_sub_le`).

A map `h` whose derivative stays within `κ` of the identity on a convex set and which fixes a
point `p₀` of the set moves each point `p` of the set by at most `κ ‖p - p₀‖`
(`Convex.norm_sub_le_of_norm_fderiv_sub_id_le`).

For an antilipschitz parametrization with bounded derivative, an image chord controls the
parametric chord and its intervening points. A scalar mean value estimate permits bounds on
individual coordinate derivatives. These estimates are adapted from
[KLS](https://github.com/human-ai-mathematics/kls-lean), commit
`65810c73f9dd7945fc646ab484cb19d673f5291d`,
`formalization/FunctionalInequalities/Analysis/Sard/Disk.lean`.

## Invariance along a direction

Over `ℝ` or `ℂ`, a map whose derivative kills a vector `v` at every point `z + t • v` of the
segment from `z` to `z + v` (`t` real, `0 ≤ t ≤ 1`) takes the same value at `z` and `z + v`
(`TauCeti.apply_add_eq_of_fderiv_apply_eq_zero`). Unlike Mathlib's
`Convex.is_const_of_fderivWithin_eq_zero`, only the derivative in the direction `v` is assumed to
vanish, so the map need not be constant near the segment. Consequently, if `π` is a continuous
projection and the derivative of a map kills `ker π` on a ball about `0`, then near `0` the map
only depends on the `π` component (`TauCeti.apply_proj_eq_of_fderiv_apply_eq_zero`), and a
compactly supported differentiable map whose derivative kills a nonzero `v` everywhere is zero
(`HasCompactSupport.eq_zero_of_fderiv_apply_eq_zero`).
Over `ℝ`, if the derivative of a function in a direction `e` is a constant `c` along the
segment from `x + a • e` to `x + b • e`, the function grows by `(b - a) • c` along it
(`TauCeti.sub_eq_smul_of_fderiv_apply_eq`).

## Constancy from a vanishing derivative

A function on a preconnected subset of `ℝ` whose derivative within the set vanishes is constant
there (`IsPreconnected.eq_of_hasDerivWithinAt_zero`). A function `𝕜 → G`, `𝕜 = ℝ` or `𝕜 = ℂ`,
with zero derivative at every point is constant (`TauCeti.is_const_of_hasDerivAt_zero`).

## Derivatives bounded away from zero

A function on a convex subset of `ℝ` whose derivative is at least `C > 0` in absolute value
increases with slope at least `C` throughout, or decreases with slope at least `C` throughout
(`Convex.mul_sub_le_image_sub_or_of_le_abs_deriv`); by Darboux's theorem no continuity of the
derivative is needed. A continuous function on `[a, b]` with slope at least `μ` is at least
`μ |x - c|` in absolute value for some `c ∈ [a, b]` (`ContinuousOn.exists_mul_abs_sub_le_abs`).

## Open-intersected convex sets

Intersecting a convex set `C` with a non-convex open set `U` destroys global convexity while
preserving local convexity on open balls inside `U`. A `C¹` map on `U ∩ C` is therefore still
locally Lipschitz on `U ∩ C` (`Convex.locallyLipschitzOn_inter_of_contDiffOn`), and along any
compact subset `K ⊆ U ∩ C` a map with a continuous family of within-derivatives on `U ∩ C`
satisfies a uniform first-order Taylor remainder bound for nearby points in `C`
(`Convex.exists_pos_norm_image_sub_sub_le_of_hasFDerivWithinAt_of_isCompact`, specialized to
`fderivWithin` when `U ∩ C` has unique derivatives in
`Convex.exists_pos_norm_image_sub_sub_fderivWithin_le_of_isCompact`).

## Signs from monotonicity on the real line

A real function continuous on `[x, ∞)`, with nonpositive (negative) derivative on `(x, ∞)` and
limit `L` at `+∞`, satisfies `L ≤ f x` (`L < f x`)
(`TauCeti.le_of_tendsto_atTop_of_hasDerivAt_nonpos`,
`TauCeti.lt_of_tendsto_atTop_of_hasDerivAt_neg`). A real function continuous on `[a, x]` with
positive (negative) derivative on `(a, x)` satisfies `f a < f x` (`f x < f a`)
(`TauCeti.lt_of_hasDerivAt_pos`, `TauCeti.lt_of_hasDerivAt_neg`). If a real function continuous on
`[a, ∞)` with limit `L` at `+∞` satisfies `L ≤ f a`, and its derivative, once nonpositive at a
point of `(a, ∞)`, stays nonpositive (negative) afterwards, then `L ≤ f x` on `[a, ∞)` (`L < f x`
on `(a, ∞)`) (`TauCeti.le_of_tendsto_atTop_of_hasDerivAt_nonpos_imp_nonpos`,
`TauCeti.lt_of_tendsto_atTop_of_hasDerivAt_nonpos_imp_neg`).
A real function with a derivative monotone on `[a, ∞)` and bounded above at `+∞` has a
nonpositive derivative on `[a, ∞)` (`TauCeti.nonpos_of_monotoneOn_of_isBoundedUnder`).
`TauCeti.pos_of_hasDerivAt_mul_secant` propagates the sign of a function whose derivative is a
positive weight times a function with the strict secant property `φ t < (t / s) φ s`.

The first two statements are adapted from `tail_nonneg` and `tail_pos` of the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ErrorFunctions/BoundsAsymptotics/ContinuedFractions.lean`; the sign-change and secant
lemmas are factored out of the proofs in that file.

## Second differences of maps with Lipschitz derivative

Let `f` be differentiable on a convex set `s`, with derivative of norm at most `C` and
`L`-Lipschitz on `s`. Then the second difference of `f` satisfies

`‖(f (a + b) - f a) - (f (a' + b') - f a')‖ ≤ C ‖b - b'‖ + L ‖b'‖ ‖a - a'‖`

whenever `a`, `a'`, `a + b`, `a + b'` and `a' + b'` lie in `s`
(`Convex.norm_image_sub_sub_sub_le_of_norm_fderiv_le`). The first term changes the increment `b`
into `b'` at the base point `a`; the second moves the base point of `y ↦ f (y + b') - f y`, whose
derivative `Df(y + b') - Df(y)` is at most `L ‖b'‖`, from `a'` to `a`. Both steps are Mathlib's
mean value inequality `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`. This is the estimate
that makes a nonlinear coefficient `x ↦ J(u(x))` Lipschitz in the map `u` for Hölder norms.

The Hölder counterpart for a common increment is
`Convex.norm_image_sub_sub_sub_le_of_holderOnWith`: the bound is
`K * dist x y ^ α * ‖v‖` on a convex set.

## The descent lemma

Let `f` be a real function with derivative `D y` within the segment from `x` to `x + h` at each
point `y` of that segment, and suppose `‖D y - D x‖ ≤ L * ‖y - x‖` there. Then `f` lies below
its first-order expansion at `x` plus a quadratic term,

`f (x + h) ≤ f x + D x h + L / 2 * ‖h‖ ^ 2`

(`TauCeti.le_add_apply_add_of_norm_sub_le`, and `TauCeti.le_add_fderiv_add_of_lipschitz` for
`D = fderiv ℝ f`). The hypothesis compares the derivative only with its value at the base point,
and only along the segment, so no global Lipschitz bound and no continuity of the derivative are
assumed, and `L` is an arbitrary real number. Applied to `f` and to `-f`, the lemma bounds the
first-order Taylor remainder of a function with `L`-Lipschitz derivative by `L / 2 * ‖h‖ ^ 2`
(`TauCeti.abs_sub_sub_apply_le_of_norm_sub_le`), the inequality behind the convergence analysis
of gradient methods (Y. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018,
Lemma 1.2.3).

## A polynomial majorant for the derivative

If `f : ℝ → E` has derivative `f' r` within `[t, u]` and `‖f' r‖ ≤ C (r - t) ^ n` on `[t, u)`, then
`‖f u - f t‖ ≤ C (u - t) ^ (n + 1) / (n + 1)`
(`TauCeti.norm_image_sub_le_of_norm_deriv_le_mul_pow_sub_left`); the same holds with the bound
`C (u - r) ^ n` (`TauCeti.norm_image_sub_le_of_norm_deriv_le_mul_pow_sub_right`). Together they
give the two-sided form: if `‖f' r‖ ≤ C |r - s| ^ n` on `[a, b]`, then
`‖f u - f s‖ ≤ C |u - s| ^ (n + 1) / (n + 1)` for `s`, `u` in `[a, b]`
(`TauCeti.norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow`). These integrate the bounds on the
derivatives of Taylor residuals.

## Coordinate increments on a product

On a convex subset of `U × S`, a derivative bound `δ` bounds the increment between `x` and `y` by
`δ (‖x.1 - y.1‖ + ‖x.2 - y.2‖)` (`Convex.norm_image_sub_le_of_norm_fderivWithin_le_prod`). This
is the form of the nonlinear increment bounds in the Hadamard–Perron cone estimates.

## Linear growth of the derivative from a critical point

A `C²` function `g : ℝ → E` with `g'(0) = 0` satisfies `‖g'(t)‖ ≤ M t` on every interval `[0, R]`
(`ContDiff.exists_norm_deriv_le_mul`), by the mean value inequality for `g'`.
-/

public section

open Set

namespace Convex

end Convex

namespace UniformEquicontinuousOn

open Metric

end UniformEquicontinuousOn

namespace UniformContinuousOn

open Metric

end UniformContinuousOn

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Displacement near fixed points.** On a convex set on which the derivative of `h` is within
`κ` of the identity, `h` moves each point `p` by at most `κ ‖p - p₀‖`, for a point `p₀` of the set
fixed by `h`. -/
theorem _root_.Convex.norm_sub_le_of_norm_fderiv_sub_id_le {S : Set E} (hS : Convex ℝ S)
    {h : E → E} {κ : ℝ} (hd : ∀ q ∈ S, DifferentiableAt ℝ h q)
    (hκ : ∀ q ∈ S, ‖fderiv ℝ h q - ContinuousLinearMap.id ℝ E‖ ≤ κ) {p₀ p : E} (hp₀ : p₀ ∈ S)
    (hp : p ∈ S) (hfix : h p₀ = p₀) : ‖h p - p‖ ≤ κ * ‖p - p₀‖ := by
  have hd' : ∀ q ∈ S, HasFDerivAt (fun q ↦ h q - q)
      (fderiv ℝ h q - ContinuousLinearMap.id ℝ E) q :=
    fun q hq ↦ (hd q hq).hasFDerivAt.sub (hasFDerivAt_id q)
  have := hS.norm_image_sub_le_of_norm_fderiv_le (C := κ) (fun q hq ↦ (hd' q hq).differentiableAt)
    (fun q hq ↦ by rw [(hd' q hq).fderiv]; exact hκ q hq) hp₀ hp
  simpa [hfix] using this

open Metric in
/-- The mean value inequality: if `h` fixes `c` and `h - id` has derivative of norm at most `δ` on
the closed ball of radius `2 r` about `c`, then `h - id` moves points of this ball by at most
`δ * (2 * r)`. -/
theorem norm_sub_le_of_norm_fderiv_sub_id_le {c : E} {h : E → E} {r δ : ℝ}
    (hhc : h c = c)
    (hhd : ∀ x ∈ closedBall c (2 * r),
      HasFDerivAt (fun y ↦ h y - y) (fderiv ℝ h x - ContinuousLinearMap.id ℝ E) x)
    (hδ : ∀ x ∈ closedBall c (2 * r), ‖fderiv ℝ h x - ContinuousLinearMap.id ℝ E‖ ≤ δ)
    {x : E} (hx : x ∈ closedBall c (2 * r)) : ‖h x - x‖ ≤ δ * (2 * r) := by
  have hd : ∀ y ∈ closedBall c (2 * r), DifferentiableAt ℝ h y := fun y hy ↦ by
    simpa using (hhd y hy).differentiableAt.add differentiableAt_id
  exact ((convex_closedBall c (2 * r)).norm_sub_le_of_norm_fderiv_sub_id_le hd hδ
    (mem_closedBall_self (dist_nonneg.trans (mem_closedBall.1 hx))) hx hhc).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) ((norm_nonneg _).trans (hδ x hx)))

section Direction

variable {𝕂 : Type*} [RCLike 𝕂] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕂 G]

end Direction

end TauCeti

namespace Convex

variable {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f f' : 𝕜 → G} {s : Set 𝕜} {x y : 𝕜}

end Convex

/-- A chord in a closed unit ball remains uniformly close in the image to its initial point,
relative to the image distance to a prescribed intermediate point, if the parametrization
has bounded derivative and is antilipschitz on the ball. -/
theorem Differentiable.norm_sub_le_mul_of_segment {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {φ : P → Q} (hφd : Differentiable ℝ φ) {C κ : ℝ}
    (hbound : ∀ x ∈ Metric.closedBall (0 : P) 1, ‖fderiv ℝ φ x‖ ≤ C)
    (hanti : ∀ a ∈ Metric.closedBall (0 : P) 1, ∀ b ∈ Metric.closedBall (0 : P) 1,
      ‖a - b‖ ≤ κ * ‖φ a - φ b‖)
    {a b : P} (ha : a ∈ Metric.closedBall (0 : P) 1)
    (hb : b ∈ Metric.closedBall (0 : P) 1) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) s) :
    ‖φ a - φ (a + t • (b - a))‖ ≤ C * κ * ‖φ a - φ (a + s • (b - a))‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound 0 (by simp))
  have hsnorm : s * ‖b - a‖ ≤ κ * ‖φ a - φ (a + s • (b - a))‖ := by
    have h1 := hanti a ha _ ((convex_closedBall (0 : P) 1).add_smul_sub_mem ha hb hs)
    have heq : a - (a + s • (b - a)) = -(s • (b - a)) := by module
    simpa only [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] using h1
  have hconv := convex_closedBall (0 : P) 1
  have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ ↦ (hφd x).hasFDerivAt.hasFDerivWithinAt) hbound ha
      ((convex_closedBall (0 : P) 1).add_smul_sub_mem ha hb ⟨ht.1, ht.2.trans hs.2⟩)
  have heq : (a + t • (b - a)) - a = t • (b - a) := by module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
  rw [norm_sub_rev]
  refine hmv.trans ?_
  have htnorm : t * ‖b - a‖ ≤ κ * ‖φ a - φ (a + s • (b - a))‖ :=
    (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans hsnorm
  calc C * (t * ‖b - a‖) ≤ C * (κ * ‖φ a - φ (a + s • (b - a))‖) :=
        mul_le_mul_of_nonneg_left htnorm hC
    _ = C * κ * ‖φ a - φ (a + s • (b - a))‖ := by ring

/-- The mean value estimate along a parametrized chord, with bounds on the coordinate
derivatives of a real-valued function and the derivative of the parametrization. -/
theorem Differentiable.abs_sub_le_of_basis_bound {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    {φ : P → (Fin n → ℝ)} (hφd : Differentiable ℝ φ)
    {f : (Fin n → ℝ) → ℝ} (hf : Differentiable ℝ f) {C D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ x ∈ Metric.closedBall (0 : P) 1, ‖fderiv ℝ φ x‖ ≤ C)
    {a b : P} (ha : a ∈ Metric.closedBall (0 : P) 1)
    (hb : b ∈ Metric.closedBall (0 : P) 1) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hcoord : ∀ t ∈ Set.Ico (0 : ℝ) s, ∀ j : Fin n,
      |fderiv ℝ f (φ (a + t • (b - a))) (Pi.single j (1 : ℝ))| ≤ D) :
    |f (φ (a + s • (b - a))) - f (φ a)| ≤ n * (C * ‖b - a‖) * D * s := by
  let g : ℝ → ℝ := fun t ↦ f (φ (a + t • (b - a)))
  let g' : ℝ → ℝ := fun t ↦
    fderiv ℝ f (φ (a + t • (b - a))) (fderiv ℝ φ (a + t • (b - a)) (b - a))
  have hcurve (t : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t • (b - a)) (b - a) t := by
    simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a
  have hgd (t : ℝ) : HasDerivAt g (g' t) t :=
    (hf _).hasFDerivAt.comp_hasDerivAt t
      ((hφd _).hasFDerivAt.comp_hasDerivAt t (hcurve t))
  have hderiv : ∀ t ∈ Ico (0 : ℝ) s, ‖g' t‖ ≤ n * (C * ‖b - a‖) * D := by
    intro t ht
    have hball := (convex_closedBall (0 : P) 1).add_smul_sub_mem ha hb
      ⟨ht.1, ht.2.le.trans hs.2⟩
    have hvnorm : ‖fderiv ℝ φ (a + t • (b - a)) (b - a)‖ ≤ C * ‖b - a‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbound _ hball) (norm_nonneg _))
    have hcoord_bound := ((LinearMap.norm_apply_le_sum_norm_mul
      (fderiv ℝ f (φ (a + t • (b - a)))).toLinearMap (fderiv ℝ φ (a + t • (b - a)) (b - a))).trans
      ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs _).trans_le (hcoord t ht j)) (norm_nonneg _)).trans_eq
        (Finset.sum_mul _ _ _).symm)).trans <|
      mul_le_mul_of_nonneg_right ((Pi.sum_norm_apply_le_norm
        (fderiv ℝ φ (a + t • (b - a)) (b - a))).trans_eq (nsmul_eq_mul _ _)) hD
    have hscalar : |g' t| ≤ n * ‖fderiv ℝ φ (a + t • (b - a)) (b - a)‖ * D := by
      simpa only [g', Fintype.card_fin, Real.norm_eq_abs, ContinuousLinearMap.coe_coe]
        using hcoord_bound
    exact hscalar.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvnorm (Nat.cast_nonneg n)) hD)
  have hmain := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ ↦ (hgd t).hasDerivWithinAt) hderiv s (right_mem_Icc.mpr hs.1)
  simpa only [g, zero_smul, add_zero, sub_zero, Real.norm_eq_abs] using hmain

namespace ContDiff

open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end ContDiff

namespace IsPreconnected

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G} {s : Set ℝ}

end IsPreconnected

section SlopeBound

end SlopeBound

namespace Convex

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {f : E → G} {Ω s : Set E} {x y : E}

end Convex

section OpenInterConvex

open Filter Metric Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end OpenInterConvex

namespace TauCeti

open Filter Set
open scoped Topology

variable {f f' : ℝ → ℝ} {a x L : ℝ}

end TauCeti

section SecondDifference

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : E → G} {s : Set E} {C L : ℝ}

end SecondDifference

namespace TauCeti

section Descent

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x h : E} {L : ℝ}

end Descent

section PolynomialMajorant

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end PolynomialMajorant

end TauCeti

namespace Convex

end Convex
