/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Ball/Retraction.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# The radial retraction onto a closed ball

In a real normed space, `TauCeti.radialRetraction r` scales a vector `x` by
`min 1 (r / ‖x‖)`. When `0 ≤ r`, it fixes the closed ball of radius `r` and pushes everything
outside it to the sphere of radius `r` along the ray through the origin. It is the standard device
for turning a map that is only Lipschitz near the origin into a globally Lipschitz map agreeing with
it near the origin, and it is used that way to cut off the nonlinearity of a differential equation
outside a small ball around an equilibrium.

Translating gives `TauCeti.centeredRadialRetraction x₀ r`, the retraction onto the closed ball of
radius `r` centred at an arbitrary point `x₀`, with the same API. Precomposing with it also
globalizes Hölder maps: a map that is `α`-Hölder with constant `c` on the closed ball becomes
globally `α`-Hölder with the same exponent and constant `c * 2 ^ α`. This is how variable
coefficients that are only Hölder near a point are extended to the whole space.

For a nonnegative radius, the same formula on a seminormed space retains its norm formula,
distance bounds, Lipschitz estimates and joint continuity. A vector of norm zero is sent to zero,
so the fixed-ball and local identity equalities require a normed space.

For `0 ≤ r`, the map is `2`-Lipschitz in any seminormed space, and `2` is the constant carried
by `TauCeti.lipschitzWith_radialRetraction`; it is not optimal in every space (in a Hilbert space
the retraction is the metric projection onto a convex set, hence `1`-Lipschitz) but the exact
constant never matters for cutting off, where one is free to shrink the radius instead.

## Main declarations

* `TauCeti.radialRetraction`: scaling by `min 1 (r / ‖x‖)`; when `0 ≤ r`, this is the retraction
  onto the closed ball of radius `r` centred at the origin.
* `TauCeti.centeredRadialRetraction`: the corresponding retraction onto a closed ball with an
  arbitrary centre.
* `TauCeti.radialRetractionToClosedBall`: for `0 ≤ r`, the radial retraction as a map into the
  closed ball of radius `r`.
* `TauCeti.norm_radialRetraction`: for `0 ≤ r`, its norm is `min ‖x‖ r`.
* `TauCeti.norm_sub_radialRetraction`: for `0 ≤ r`, it moves `x` by `max (‖x‖ - r) 0`.
* `TauCeti.enorm_radialRetraction`, `TauCeti.enorm_sub_radialRetraction`: the same two facts for
  the extended norm, `min ‖x‖ₑ r` and `‖x‖ₑ - r`.
* `TauCeti.max_norm_smul_radialRetraction`: scaling the retraction of `x` by `max ‖x‖ r` gives
  `r • x`, so `x` is recovered from its retraction and its norm.
* `TauCeti.radialRetraction_eventuallyEq_id`: inside the open ball, it agrees locally with the
  identity.
* `TauCeti.lipschitzWith_radialRetraction`: for `0 ≤ r`, it is `2`-Lipschitz.
* `TauCeti.norm_radialRetraction_eq_abs_min`, `TauCeti.norm_radialRetraction_le_abs_min`: for
  any radius, its norm is at most `|min ‖x‖ r|`, with equality unless `‖x‖ = 0` and `r < 0`.
* `Filter.Tendsto.radialRetraction`, `ContinuousWithinAt.radialRetraction`,
  `ContinuousAt.radialRetraction`, `ContinuousOn.radialRetraction`,
  `Continuous.radialRetraction`: it depends jointly continuously on the radius and the point,
  provided the radius is nonnegative wherever the point has norm zero.
* `Filter.Tendsto.centeredRadialRetraction`, `ContinuousWithinAt.centeredRadialRetraction`,
  `ContinuousAt.centeredRadialRetraction`, `ContinuousOn.centeredRadialRetraction`,
  `Continuous.centeredRadialRetraction`: the centred retraction depends jointly continuously on
  the centre, the radius and the point, provided the radius is nonnegative wherever the point lies
  at distance zero from the centre.
* `TauCeti.dist_centeredRadialRetraction`: for `0 ≤ r`, the distance from the centre is
  `min (dist x x₀) r`.
* `TauCeti.le_norm_add_smul_centeredRadialRetraction_sub`: the segment from a point outside the
  open ball to its centred retraction stays outside the open ball.
* `TauCeti.dist_centeredRadialRetraction_eq_abs_min`,
  `TauCeti.dist_centeredRadialRetraction_le_abs_min`: for any radius, the distance from the centre
  is at most `|min (dist x x₀) r|`, with equality unless `dist x x₀ = 0` and `r < 0`.
* `TauCeti.lipschitzWith_centeredRadialRetraction`: for `0 ≤ r`, the centred retraction is
  `2`-Lipschitz.
* `TauCeti.mapsTo_centeredRadialRetraction_of_convex`: for `0 ≤ r`, the centred retraction maps a
  convex set containing the centre into its intersection with the closed ball.
* `LipschitzOnWith.comp_centeredRadialRetraction`: precomposing with the centred retraction makes a
  map that is Lipschitz on the closed ball globally Lipschitz, with twice the constant.
* `LipschitzOnWith.dist_comp_centeredRadialRetraction_le`: it keeps the Lipschitz bound at the
  centre with the same constant.
* `LipschitzOnWith.comp_radialRetraction`: precomposing with it makes a map that is Lipschitz on
  the closed ball of radius `r` globally Lipschitz, with twice the constant.
* `HolderOnWith.comp_centeredRadialRetraction`: precomposing with the centred retraction makes a
  map that is `α`-Hölder on the closed ball globally `α`-Hölder, with constant multiplied by
  `2 ^ α`.

## References

* D. G. de Figueiredo, L. A. Karlovitz, *On the radial projection in normed spaces*,
  Bull. Amer. Math. Soc. 73 (1967), 364–368.
-/

public section

open Filter Metric Set Topology

open scoped NNReal

namespace TauCeti

variable {E : Type*} {r : ℝ} {x : E}

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scale `x` by `min 1 (r / ‖x‖)`. In a normed space and for `0 ≤ r`, this is the
**radial retraction** onto the closed ball of radius `r` centred at the origin. In a seminormed
space it sends every vector of norm zero to zero. For `0 ≤ r`, vectors of positive norm at most
`r` are fixed, and vectors outside the ball are pulled back along their ray to the sphere of
radius `r`. -/
noncomputable def radialRetraction (r : ℝ) (x : E) : E := min 1 (r / ‖x‖) • x

/-- The defining formula of the radial retraction. -/
theorem radialRetraction_def (r : ℝ) (x : E) : radialRetraction r x = min 1 (r / ‖x‖) • x :=
  (rfl)

/-- Translate `radialRetraction r` to centre `x₀`: `x ↦ x₀ + radialRetraction r (x - x₀)`.
In a normed space and for `0 ≤ r`, this is the radial retraction onto the closed ball of radius
`r` centred at `x₀`. -/
noncomputable def centeredRadialRetraction (x₀ : E) (r : ℝ) (x : E) : E :=
  x₀ + radialRetraction r (x - x₀)

/-- The defining formula of the centred radial retraction, as a translate of the radial
retraction about the origin. -/
theorem centeredRadialRetraction_def (x₀ : E) (r : ℝ) (x : E) :
    centeredRadialRetraction x₀ r x = x₀ + radialRetraction r (x - x₀) := (rfl)

/-- The radial retraction sends every vector of norm zero to zero. -/
@[simp]
theorem radialRetraction_of_norm_eq_zero (hx : ‖x‖ = 0) : radialRetraction r x = 0 := by
  simp [radialRetraction_def, hx]

/-- The centred radial retraction sends every point at distance zero from its centre to the
centre. -/
@[simp]
theorem centeredRadialRetraction_of_dist_eq_zero {x₀ : E} (h : dist x x₀ = 0) :
    centeredRadialRetraction x₀ r x = x₀ := by
  rw [dist_eq_norm] at h
  simp [centeredRadialRetraction_def, h]

/-- A vector of positive norm at most `r` is fixed by the radial retraction. -/
@[simp]
theorem radialRetraction_of_norm_pos_of_norm_le (hx : 0 < ‖x‖) (h : ‖x‖ ≤ r) :
    radialRetraction r x = x := by
  rw [radialRetraction_def, min_eq_left ((le_div_iff₀ hx).2 (by simpa using h)), one_smul]

/-- A point of positive distance at most `r` from the centre is fixed by the centred radial
retraction. -/
@[simp]
theorem centeredRadialRetraction_of_dist_pos_of_dist_le {x₀ : E}
    (hx : 0 < dist x x₀) (h : dist x x₀ ≤ r) : centeredRadialRetraction x₀ r x = x := by
  rw [dist_eq_norm] at hx h
  rw [centeredRadialRetraction_def, radialRetraction_of_norm_pos_of_norm_le hx h]
  abel

end Seminormed

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction fixes the closed ball of radius `r`. -/
@[simp]
theorem radialRetraction_of_norm_le (h : ‖x‖ ≤ r) : radialRetraction r x = x := by
  by_cases hx : x = 0
  · simp [hx]
  exact radialRetraction_of_norm_pos_of_norm_le (norm_pos_iff.2 hx) h

/-- The centred radial retraction fixes its closed ball. -/
@[simp]
theorem centeredRadialRetraction_of_mem_closedBall {x₀ : E} (hx : x ∈ closedBall x₀ r) :
    centeredRadialRetraction x₀ r x = x := by
  rw [centeredRadialRetraction, radialRetraction_of_norm_le]
  · abel
  · simpa only [mem_closedBall, dist_eq_norm] using hx

end Normed

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Outside the closed ball of radius `r` the radial retraction scales by `r / ‖x‖`. -/
theorem radialRetraction_of_le_norm (h : r ≤ ‖x‖) :
    radialRetraction r x = (r / ‖x‖) • x := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · rw [radialRetraction, ← hx, div_zero, min_eq_right zero_le_one]
  · rw [radialRetraction, min_eq_right ((div_le_one hx).2 h)]

/-- Outside the closed ball of radius `r` about `x₀`, the centred radial retraction moves `x`
towards `x₀` by the factor `r / dist x x₀`. -/
theorem centeredRadialRetraction_of_le_dist {x₀ : E} (h : r ≤ dist x x₀) :
    centeredRadialRetraction x₀ r x = x₀ + (r / dist x x₀) • (x - x₀) := by
  rw [dist_eq_norm] at h ⊢
  rw [centeredRadialRetraction_def, radialRetraction_of_le_norm h]

/-- On the segment from a point `x` outside the open ball of radius `r` about `x₀` to its centred
radial retraction, every point stays at distance at least `r` from `x₀`. -/
theorem le_norm_add_smul_centeredRadialRetraction_sub {x₀ : E} {t : ℝ} (hx : r ≤ ‖x - x₀‖)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    r ≤ ‖x + t • (centeredRadialRetraction x₀ r x - x) - x₀‖ := by
  rcases le_or_gt r 0 with hr | hr
  · exact hr.trans (norm_nonneg _)
  have hw : 0 < ‖x - x₀‖ := hr.trans_le hx
  have hc : 0 ≤ 1 - t + t * (r / ‖x - x₀‖) :=
    add_nonneg (sub_nonneg.2 ht₁) (mul_nonneg ht₀ (div_nonneg hr.le hw.le))
  have hseg : x + t • (x₀ + (r / ‖x - x₀‖) • (x - x₀) - x) - x₀ =
      (1 - t + t * (r / ‖x - x₀‖)) • (x - x₀) := by
    module
  rw [centeredRadialRetraction_of_le_dist (by rwa [dist_eq_norm]), dist_eq_norm, hseg,
    norm_smul, Real.norm_of_nonneg hc, add_mul, mul_assoc, div_mul_cancel₀ _ hw.ne']
  nlinarith

/-- The radial retraction has norm `|min ‖x‖ r|`, provided `x` has nonzero norm or the radius is
nonnegative. In the remaining case, `‖x‖ = 0` with `r < 0`, the vector is sent to zero. -/
theorem norm_radialRetraction_eq_abs_min (h : ‖x‖ ≠ 0 ∨ 0 ≤ r) :
    ‖radialRetraction r x‖ = |min ‖x‖ r| := by
  by_cases hx : ‖x‖ = 0
  · simp [hx, min_eq_left (h.resolve_left (not_not.2 hx))]
  have hmin : min ‖x‖ r = min 1 (r / ‖x‖) * ‖x‖ := by
    simp [min_mul_of_nonneg _ _ (norm_nonneg x), hx]
  simp [hmin, radialRetraction_def, norm_smul, abs_mul]

/-- For nonnegative radius, the radial retraction has norm `min ‖x‖ r`. -/
@[simp]
theorem norm_radialRetraction (hr : 0 ≤ r) (x : E) : ‖radialRetraction r x‖ = min ‖x‖ r := by
  rw [norm_radialRetraction_eq_abs_min (.inr hr), abs_of_nonneg (le_min (norm_nonneg x) hr)]

/-- For any radius, the radial retraction has norm at most `|min ‖x‖ r|`, with equality except
at a vector of norm zero with a negative radius (`TauCeti.norm_radialRetraction_eq_abs_min`). -/
theorem norm_radialRetraction_le_abs_min (r : ℝ) (x : E) :
    ‖radialRetraction r x‖ ≤ |min ‖x‖ r| := by
  by_cases h : ‖x‖ ≠ 0 ∨ 0 ≤ r
  · exact (norm_radialRetraction_eq_abs_min h).le
  · rw [radialRetraction_of_norm_eq_zero (not_not.1 (not_or.1 h).1), norm_zero]
    exact abs_nonneg _

/-- The centred radial retraction is at distance `|min (dist x x₀) r|` from its centre, provided
`x` is at nonzero distance from the centre or the radius is nonnegative. In the remaining case,
`dist x x₀ = 0` with `r < 0`, the point is sent to the centre. -/
theorem dist_centeredRadialRetraction_eq_abs_min {x₀ : E} (h : dist x x₀ ≠ 0 ∨ 0 ≤ r) :
    dist (centeredRadialRetraction x₀ r x) x₀ = |min (dist x x₀) r| := by
  rw [dist_eq_norm] at h
  simpa [centeredRadialRetraction_def, dist_eq_norm] using norm_radialRetraction_eq_abs_min h

/-- For nonnegative radius, the centred radial retraction is at distance `min (dist x x₀) r`
from its centre. -/
@[simp]
theorem dist_centeredRadialRetraction {x₀ : E} (hr : 0 ≤ r) (x : E) :
    dist (centeredRadialRetraction x₀ r x) x₀ = min (dist x x₀) r := by
  rw [dist_centeredRadialRetraction_eq_abs_min (.inr hr), abs_of_nonneg (le_min dist_nonneg hr)]

/-- For nonnegative radius, the radial retraction takes values in the closed ball of radius `r`. -/
theorem radialRetraction_mem_closedBall (hr : 0 ≤ r) (x : E) :
    radialRetraction r x ∈ closedBall (0 : E) r := by
  rw [mem_closedBall_zero_iff, norm_radialRetraction hr]
  exact min_le_right _ _

/-- The centred radial retraction takes values in its closed ball. -/
theorem centeredRadialRetraction_mem_closedBall {x₀ : E} (hr : 0 ≤ r) (x : E) :
    centeredRadialRetraction x₀ r x ∈ closedBall x₀ r := by
  rw [mem_closedBall, dist_centeredRadialRetraction hr]
  exact min_le_right _ _

/-- The centred radial retraction maps the whole space into its closed ball. -/
theorem mapsTo_centeredRadialRetraction {x₀ : E} (hr : 0 ≤ r) :
    MapsTo (centeredRadialRetraction x₀ r) univ (closedBall x₀ r) :=
  fun x _ ↦ centeredRadialRetraction_mem_closedBall hr x

/-- **The radial retraction onto a closed ball is `2`-Lipschitz.** -/
theorem lipschitzWith_radialRetraction (hr : 0 ≤ r) :
    LipschitzWith 2 (radialRetraction (E := E) r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  -- Both sides are symmetric in `x` and `y`, so let `x` be the point of larger norm.
  wlog hyx : ‖y‖ ≤ ‖x‖ generalizing x y
  · simpa only [norm_sub_rev] using this y x (le_of_not_ge hyx)
  by_cases hy0 : ‖y‖ = 0
  · -- A vector of norm zero is sent to zero, even if it is not the zero vector.
    rw [radialRetraction_of_norm_eq_zero hy0, sub_zero, norm_radialRetraction hr]
    exact (min_le_left _ _).trans (by linarith [norm_sub_norm_le x y, norm_nonneg (x - y)])
  have hy0 : 0 < ‖y‖ := (norm_nonneg y).lt_of_ne' hy0
  -- The retracted norms `min ‖y‖ r ≤ min ‖x‖ r` keep the order of the norms.
  have hnorm := min_le_min_right r hyx
  rw [← norm_radialRetraction hr y, ← norm_radialRetraction hr x] at hnorm
  simp only [radialRetraction_def, norm_smul] at hnorm ⊢
  -- The farther point is scaled by the smaller factor: `s ≤ t`.
  set s := min 1 (r / ‖x‖)
  set t := min 1 (r / ‖y‖)
  have hs0 : 0 ≤ s := le_min zero_le_one (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hst : s ≤ t := min_le_min_left _ (div_le_div_of_nonneg_left hr hy0 hyx)
  rw [Real.norm_of_nonneg hs0, Real.norm_of_nonneg (hs0.trans hst)] at hnorm
  -- Split `s • x - t • y` into a scaled difference and a radial correction along `y`.
  calc ‖s • x - t • y‖ = ‖s • (x - y) - (t - s) • y‖ := by
        rw [smul_sub, sub_smul, sub_sub_sub_cancel_right]
    _ ≤ ‖s • (x - y)‖ + ‖(t - s) • y‖ := norm_sub_le _ _
    _ = s * ‖x - y‖ + (t - s) * ‖y‖ := by
        simp only [norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg (sub_nonneg.2 hst)]
    _ ≤ ‖x - y‖ + (‖x‖ - ‖y‖) := by
        linear_combination mul_le_of_le_one_left (norm_nonneg (x - y)) hs1 + hnorm +
          mul_le_of_le_one_left (sub_nonneg.2 hyx) hs1
    _ ≤ 2 * ‖x - y‖ := by linarith [norm_sub_norm_le x y]

/-- Radial retraction onto a ball with an arbitrary centre is `2`-Lipschitz. -/
theorem lipschitzWith_centeredRadialRetraction {x₀ : E} (hr : 0 ≤ r) :
    LipschitzWith 2 (centeredRadialRetraction x₀ r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [centeredRadialRetraction, dist_eq_norm, add_sub_add_left_eq_sub, NNReal.coe_ofNat,
    sub_sub_sub_cancel_right] using
    (lipschitzWith_radialRetraction hr).dist_le_mul (x - x₀) (y - x₀)

end Seminormed

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

end Normed

end TauCeti

/-- **The radial retraction depends continuously on the radius and the point**: if `r` tends to
`r₀` and `f` tends to `y`, then the radial retraction of `f` by `r` tends to that of `y` by `r₀`,
provided `y` has nonzero norm or `r₀` is nonnegative. This can fail when `‖y‖ = 0` and `r₀ < 0`:
for `r₀ < 0`, `TauCeti.radialRetraction r₀` sends `0` to `0` but every vector of positive norm to
the sphere of radius `-r₀`. -/
theorem Filter.Tendsto.radialRetraction {E α : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter α} {r : α → ℝ} {f : α → E} {r₀ : ℝ} {y : E}
    (hr : Tendsto r l (𝓝 r₀)) (h : ‖y‖ ≠ 0 ∨ 0 ≤ r₀) (hf : Tendsto f l (𝓝 y)) :
    Tendsto (fun a ↦ TauCeti.radialRetraction (r a) (f a)) l
      (𝓝 (TauCeti.radialRetraction r₀ y)) := by
  by_cases hy : ‖y‖ = 0
  · -- Near a point of norm zero, the retraction is bounded in norm by `|min ‖f‖ r|`, which
    -- tends to `|min 0 r₀| = 0`.
    rw [TauCeti.radialRetraction_of_norm_eq_zero hy]
    refine squeeze_zero_norm (fun a ↦ TauCeti.norm_radialRetraction_le_abs_min (r a) (f a)) ?_
    simpa [hy, min_eq_left (h.resolve_left (not_not.2 hy))] using (hf.norm.min hr).abs
  · simp only [TauCeti.radialRetraction_def]
    exact (tendsto_const_nhds.min (hr.div hf.norm hy)).smul hf

/-- The radial retraction is jointly continuous in the radius and the point at every point where
the point has nonzero norm or the radius is nonnegative. -/
theorem ContinuousAt.radialRetraction {E X : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {r : X → ℝ} {f : X → E} {x : X} (hr : ContinuousAt r x)
    (h : ‖f x‖ ≠ 0 ∨ 0 ≤ r x) (hf : ContinuousAt f x) :
    ContinuousAt (fun x ↦ TauCeti.radialRetraction (r x) (f x)) x :=
  Filter.Tendsto.radialRetraction hr h hf

/-- **The radial retraction depends continuously on the radius and the point**, as long as the
radius is nonnegative wherever the point has norm zero. -/
theorem Continuous.radialRetraction {E X : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {r : X → ℝ} {f : X → E} (hr : Continuous r)
    (h : ∀ x, ‖f x‖ ≠ 0 ∨ 0 ≤ r x) (hf : Continuous f) :
    Continuous fun x ↦ TauCeti.radialRetraction (r x) (f x) :=
  continuous_iff_continuousAt.2 fun x ↦ hr.continuousAt.radialRetraction (h x) hf.continuousAt

/-- Precomposing with the centred radial retraction turns a map that is Lipschitz on a closed ball
into a globally Lipschitz map, at the cost of doubling the constant. -/
theorem LipschitzOnWith.comp_centeredRadialRetraction {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [PseudoEMetricSpace F] {f : E → F} {c : ℝ≥0} {x₀ : E} {r : ℝ}
    (hf : LipschitzOnWith c f (closedBall x₀ r)) (hr : 0 ≤ r) :
    LipschitzWith (c * 2) (f ∘ TauCeti.centeredRadialRetraction x₀ r) :=
  lipschitzOnWith_univ.1 <| hf.comp
    (lipschitzOnWith_univ.2 (TauCeti.lipschitzWith_centeredRadialRetraction hr))
    (TauCeti.mapsTo_centeredRadialRetraction hr)
