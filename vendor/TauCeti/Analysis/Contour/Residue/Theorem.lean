/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
-- Modified copy of TauCeti/Analysis/Contour/Residue/Theorem.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Cauchy.Goursat
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Integral.Circle.Integral
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Meromorphic.Basic

/-!
# The classical residue theorem on a circle

For `f` meromorphic on a closed disc `C(c, R)` (`R > 0`) whose poles are contained in a finite set
`S` inside the open disc, the contour integral of `f` around the boundary circle is `2πi` times the
sum of the residues over `S`:
`∮_{C(c,R)} f = 2πi · ∑_{s ∈ S} residue f s`.

The hypothesis on `S` asks only that every pole — every point of *negative* meromorphic order — lie
in `S`. `S` may list further points (zeros, or removable/regular points), whose residues are `0` and
so do not affect the sum. No pointwise regularity of the raw function `f` is required — `f` may take
isolated "wrong values" where it disagrees with its meromorphic normal form — since both sides are
stated up to that normal form.

## Main results

* `TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg` — the sharp support
  form: only the poles (points of negative meromorphic order) need lie in `S`.
* `TauCeti.Contour.classicalResidueTheorem_circle` — the form asking every point of nonzero
  meromorphic order to lie in `S`; a direct corollary since residues at non-poles vanish.
* `TauCeti.Contour.circleIntegral_eq_residue_of_meromorphicOrderAt_nonneg` — a single pole `z₀`
  inside the circle: `∮_{C(c,R)} f = 2πi · residue f z₀`;
  `TauCeti.Contour.circleIntegral_eq_residue` is the form asking only that `f`, with values in any
  complex normed space, be holomorphic at the other points of the closed disc, `z₀` being an
  isolated singularity of any kind.

This is the special case of the Hungerbühler–Wasem generalized residue theorem (HW Thm 3.3) for a
round circle.

## Provenance

Adapted from the AINTLIB `LeanModularForms` project (the residue theorem of
`ForMathlib/GeneralizedResidueTheory/Residue/GeneralizedTheoremBase.lean`), specialised to a circle
and to raw functions, which are compared through their meromorphic normal form.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
-/

public section

open Filter Topology Metric Complex
open scoped Real

namespace TauCeti.Contour

/-- **The residue theorem for a single singularity on a circle**, holomorphic form. If `f : ℂ → E`
is holomorphic at every point of the closed disc of radius `R` about `c` other than a point `z₀` of
the open disc, then `∮_{|z - c| = R} f dz = 2πi • Res_{z₀} f`. The singularity at `z₀` may be of any
kind: removable, a pole or essential. -/
theorem circleIntegral_eq_residue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}
    {c z₀ : ℂ} {R : ℝ} (hz₀ : z₀ ∈ ball c R)
    (hfa : ∀ z ∈ closedBall c R, z ≠ z₀ → AnalyticAt ℂ f z) :
    circleIntegral f c R = (2 * π * I : ℂ) • residue f z₀ := by
  -- For an incomplete `E` both sides are `0`.
  by_cases hE : CompleteSpace E
  swap
  · rw [circleIntegral.integral_of_not_completeSpace hE, residue_of_not_completeSpace hE, smul_zero]
  have hR : 0 < R := pos_of_mem_ball hz₀
  -- Off `z₀`, `f` is holomorphic on the open set of points of the open disc or of analyticity.
  have hU : IsOpen (ball c R ∪ {z | AnalyticAt ℂ f z}) := isOpen_ball.union (isOpen_analyticAt ℂ f)
  have hsph : ∀ θ, circleMap c R θ ∈ closedBall c R ∧ circleMap c R θ ≠ z₀ := fun θ ↦
    ⟨sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ), circleMap_ne_mem_ball hz₀ θ⟩
  have hres := classicalResidueTheorem_nullHomologous (S := {z₀}) hU
    (fun z hz ↦ hz.1.elim (fun hzb ↦ (hfa z (ball_subset_closedBall hzb)
      (by simpa using hz.2)).differentiableAt.differentiableWithinAt)
        fun hza ↦ hza.differentiableAt.differentiableWithinAt)
    (absolutelyContinuousOnInterval_circleMap c R 0 (2 * π))
    (fun θ _ ↦ Or.inr (hfa _ (hsph θ).1 (hsph θ).2)) (periodic_circleMap c R).eq.symm
    (fun θ _ h ↦ (hsph θ).2 (by simpa using h))
    (isNullHomologous_iff.mpr fun w hw ↦ windingNumber_circleMap_eq_zero_of_lt_dist hR.le <|
      lt_of_le_of_ne (not_lt.1 fun h ↦ hw (Or.inl h)) fun h ↦ hw (Or.inr (hfa w
        (mem_closedBall.2 h.ge) fun hw₀ ↦ (mem_ball.1 hz₀).ne (hw₀ ▸ h.symm))))
  rw [Finset.sum_singleton, windingNumber_circleMap_eq_one_of_dist_lt hz₀, one_smul] at hres
  exact hres

end TauCeti.Contour
