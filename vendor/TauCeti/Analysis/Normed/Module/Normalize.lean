/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Normalize.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Radial projection to the unit sphere

This file proves that normalization is continuous away from the origin, in the form
`Filter.Tendsto.normalize`, and packages pointwise normalization of a continuous nowhere-zero
map as a continuous map to the unit sphere. It also defines the direction map
`sphereDirection e`, which sends a nonzero vector `x` to `‖x‖⁻¹ • x` and the origin to an assigned
point `e` of the unit sphere. Normalization at most doubles distances to points of the unit
sphere, which moves nets built from arbitrary approximants onto the sphere.

## Main results

* `Filter.Tendsto.normalize`: normalization preserves limits with a nonzero limit.
* `NormedSpace.isClosed_setOf_eq_zero_or_normalize_mem`: the cone `{0} ∪ {x ≠ 0 | x / ‖x‖ ∈ S}`
  over a closed set `S` of directions is closed.
* `NormedSpace.normalize_apply_normalize`: a map commuting with nonnegative dilations commutes
  with normalization up to normalization.
* `NormedSpace.eq_normalize_iff_of_apply_pos`: a positive functional selects the unique unit
  vector in an oriented line.
* `NormedSpace.normalize_eq_div_norm`: in a normed field over `ℝ`, such as `ℂ`, normalization is
  division by the norm.
* `NormedSpace.dist_normalize_le_two_mul_dist`: `dist x (normalize y) ≤ 2 * dist x y` for a unit
  vector `x`.
* `TauCeti.continuousAt_sphereDirection`: the direction map is continuous away from the origin.
* `TauCeti.norm_mul_dist_sphereDirection_le`: `‖y‖ dist (x / ‖x‖, y / ‖y‖) ≤ 2 ‖x - y‖`.
* `NormedSpace.tendsto_normalize_sub_normalize_sub_cobounded`: far out, translating by a fixed
  vector barely changes the direction.

## Main definitions

* `TauCeti.normalizeToSphere`: radial projection of a continuous nowhere-zero map.
* `TauCeti.sphereDirection`: the direction of a vector, with an assigned value at the origin.
-/

public section

noncomputable section

open Filter Metric NormedSpace Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` tends to a nonzero vector `x`, then the normalization of `f` tends to the normalization
of `x`. -/
theorem _root_.Filter.Tendsto.normalize {α : Type*} {l : Filter α} {f : α → E} {x : E}
    (hf : Tendsto f l (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun a => NormedSpace.normalize (f a)) l (𝓝 (NormedSpace.normalize x)) := by
  simp only [NormedSpace.normalize]
  exact (hf.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul hf

/-- Radial projection sends a continuous nowhere-zero map into a real normed space continuously
to its unit sphere. -/
noncomputable def normalizeToSphere {Y : Type*} [TopologicalSpace Y] (f : Y → E)
    (hf : Continuous f) (h0 : ∀ y, f y ≠ 0) : C(Y, sphere (0 : E) 1) where
  toFun y := ⟨normalize (f y), mem_sphere_zero_iff_norm.mpr (norm_normalize (h0 y))⟩
  continuous_toFun :=
    (continuous_iff_continuousAt.2 fun y => (hf.tendsto y).normalize (h0 y)).subtype_mk _

/-- The underlying vector of `normalizeToSphere f hf h0 y` is the normalization of `f y`. -/
@[simp]
theorem coe_normalizeToSphere_apply {Y : Type*} [TopologicalSpace Y] (f : Y → E)
    (hf : Continuous f) (h0 : ∀ y, f y ≠ 0) (y : Y) :
    ((normalizeToSphere f hf h0 y : sphere (0 : E) 1) : E) = normalize (f y) :=
  (rfl)

section Direction

open Classical in
/-- The direction of a vector on the unit sphere: `‖x‖⁻¹ • x` for a nonzero vector `x`, and the
assigned point `e` of the sphere at the origin. -/
def sphereDirection (e : sphere (0 : E) 1) (x : E) : sphere (0 : E) 1 :=
  ⟨if x = 0 then e else normalize x, by
    split_ifs with hx
    exacts [e.property, mem_sphere_zero_iff_norm.2 (norm_normalize hx)]⟩

variable (e : sphere (0 : E) 1) {x : E}

/-- The direction of the origin is the assigned point. -/
@[simp]
theorem sphereDirection_zero : sphereDirection e 0 = e := by
  simp [sphereDirection]

/-- The direction of a nonzero vector is its normalization. -/
theorem coe_sphereDirection_of_ne_zero (hx : x ≠ 0) :
    (sphereDirection e x : E) = normalize x := by
  simp [sphereDirection, hx]

/-- A vector is its norm times its direction. -/
@[simp]
theorem norm_smul_sphereDirection (x : E) : ‖x‖ • (sphereDirection e x : E) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [coe_sphereDirection_of_ne_zero e hx, norm_smul_normalize]

end Direction

end TauCeti

end
