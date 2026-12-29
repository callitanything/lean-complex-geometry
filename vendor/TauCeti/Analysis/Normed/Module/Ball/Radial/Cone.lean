/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Ball/Radial/Cone.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import TauCeti.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Analysis.Normed.MulAction

/-!
# Cones and radial extensions over maps on the unit sphere

A map `f` defined on the unit sphere of a real normed space `E` extends radially to all of `E` in
two canonical ways:

* its **`0`-homogeneous radial extension** `TauCeti.sphereExtend f`, sending `x ≠ 0` to
  `f (‖x‖⁻¹ • x)` and `0` to `0`;
* its **cone** (`1`-homogeneous extension) `TauCeti.sphereCone f`, sending `x ≠ 0` to
  `‖x‖ • f (‖x‖⁻¹ • x)` (read off `homeomorphUnitSphereProd`) and `0` to `0`, so
  `sphereCone f x = ‖x‖ • sphereExtend f x` (`TauCeti.sphereCone_eq_norm_smul_sphereExtend`).

On the ray through a unit vector `u`, `sphereExtend f` is constant for `r > 0`
(`TauCeti.sphereExtend_smul_of_pos`) while `sphereCone f` is `r • u ↦ r • f u`
(`TauCeti.sphereCone_smul_coe`). The cone is continuous when `f` is continuous and bounded
(`TauCeti.continuous_sphereCone`), since near the origin it is bounded by a multiple of the norm,
and Lipschitz when `f` is Lipschitz and bounded (`LipschitzWith.sphereCone`).

When `f` maps the unit sphere of `E` to the unit sphere of `F`, the cone preserves norms, and taking
cones is compatible with composition (`TauCeti.sphereCone_sphereCone`). So a homeomorphism `σ`
between the unit spheres has as cone a norm-preserving, positively homogeneous homeomorphism
`Homeomorph.sphereCone σ : E ≃ₜ F`, whose inverse is the cone of `σ.symm`; this is the radial
extension used in the Alexander trick.
The cone over a continuous map `u` of unit spheres is likewise bundled as a continuous map
`ContinuousMap.sphereCone u : C(E, F)`.

## Main definitions

* `TauCeti.sphereExtend f`: the `0`-homogeneous extension `x ↦ f (‖x‖⁻¹ • x)` (`0 ↦ 0`) of `f`.
* `TauCeti.sphereCone f`: the cone `x ↦ ‖x‖ • f (‖x‖⁻¹ • x)` over a map `f` on the unit sphere.
* `ContinuousMap.sphereCone u`: the cone over a continuous map of unit spheres, a continuous map
  of the ambient spaces.
* `Homeomorph.sphereCone σ`: the cone over a homeomorphism of unit spheres, a homeomorphism of
  the ambient spaces.

## Main results

* `TauCeti.sphereExtend_coe`, `TauCeti.sphereExtend_smul_of_pos`,
  `TauCeti.continuousAt_sphereExtend`, `TauCeti.continuousOn_sphereExtend`,
  `TauCeti.sphereCone_eq_norm_smul_sphereExtend`: restriction, `0`-homogeneity, continuity away from
  the origin, and relation to `TauCeti.sphereCone`.
* `TauCeti.sphereCone_smul_coe`: the cone sends `r • u` to `r • f u` for `r ≥ 0`.
* `TauCeti.sphereCone_smul`: the cone is positively homogeneous.
* `TauCeti.mapsTo_sphereCone_closedBall`: the cone over a sphere map into an open ball of positive
  radius about zero sends the closed unit ball into that ball.
* `TauCeti.continuous_sphereCone`: the cone over a continuous bounded map is continuous.
* `Homeomorph.lipschitzWith_sphereCone`: the cone over an `L`-Lipschitz sphere homeomorphism
  is `(1 + 2 * L)`-Lipschitz.
* `TauCeti.sphereCone_eq_norm_smul_sphereDirection`: the cone in terms of the direction map
  `TauCeti.sphereDirection`.
* `LipschitzWith.sphereCone`: the cone over an `L`-Lipschitz map bounded by `M` is
  `(M + 2L)`-Lipschitz.
* `TauCeti.lipschitzWith_sphereCone`: the cone over a bounded Lipschitz map is Lipschitz.
* `TauCeti.norm_sphereCone`, `TauCeti.sphereCone_eq_zero_iff`,
  `ContinuousMap.norm_sphereCone_apply`, `ContinuousMap.sphereCone_apply_eq_zero_iff`: the cone
  over a map into the unit sphere preserves norms, so it vanishes only at the origin.
* `TauCeti.sphereCone_sphereCone`, `Homeomorph.sphereCone_trans`: the cone over a composite is the
  composite of the cones.
* `Homeomorph.bijOn_sphereCone_closedBall`, `Homeomorph.image_sphereCone_closedBall`,
  `Homeomorph.image_sphereCone_ball`, `Homeomorph.image_sphereCone_sphere`,
  `Homeomorph.tendsto_sphereCone_cobounded`: the cone over a homeomorphism of unit spheres maps
  each closed ball, open ball, and sphere about the origin onto itself and tends to infinity at
  infinity.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped NNReal

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The **cone** over a map `f` on the unit sphere of `E`: the positively homogeneous extension
`x ↦ ‖x‖ • f (‖x‖⁻¹ • x)` of `f` to `E`, sending the origin to the origin. -/
def sphereCone (f : sphere (0 : E) 1 → F) (x : E) : F :=
  open scoped Classical in
  if hx : x = 0 then 0 else ‖x‖ • f (homeomorphUnitSphereProd E ⟨x, mem_compl_singleton_iff.2 hx⟩).1

variable {f : sphere (0 : E) 1 → F}

@[simp]
theorem sphereCone_zero (f : sphere (0 : E) 1 → F) : sphereCone f 0 = 0 := by
  simp [sphereCone]

theorem sphereCone_of_ne_zero {x : E} (hx : x ≠ 0) :
    sphereCone f x = ‖x‖ • f (homeomorphUnitSphereProd E ⟨x, mem_compl_singleton_iff.2 hx⟩).1 :=
  by simp [sphereCone, hx]

/-- On the ray through a unit vector `u`, the cone over `f` is `r • u ↦ r • f u`. -/
theorem sphereCone_smul_coe {r : ℝ} (hr : 0 ≤ r) (u : sphere (0 : E) 1) :
    sphereCone f (r • (u : E)) = r • f u := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hn : ‖r • (u : E)‖ = r := norm_smul_of_mem_sphere hr.le u
  have hne : r • (u : E) ≠ 0 := norm_ne_zero_iff.1 (hn.trans_ne hr.ne')
  rw [sphereCone_of_ne_zero hne, hn]
  congr 2
  ext
  rw [homeomorphUnitSphereProd_apply_fst_coe, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Every vector is a nonnegative multiple of a unit vector, unless the sphere is empty, in which
case it is zero. This is the case split by which statements about cones reduce to rays. -/
theorem eq_zero_or_exists_eq_smul_coe_sphere (x : E) :
    x = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ u : sphere (0 : E) 1, x = r • (u : E) := by
  rcases eq_or_ne x 0 with hx | hx
  · exact .inl hx
  refine .inr ⟨‖x‖, norm_pos_iff.2 hx,
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hx)⟩, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

/-- The cone over a map into the unit sphere preserves norms. -/
theorem norm_sphereCone (hf : ∀ u, ‖f u‖ = 1) (x : E) : ‖sphereCone f x‖ = ‖x‖ := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, u, rfl⟩
  · simp
  rw [sphereCone_smul_coe hr.le, norm_smul, norm_smul, hf, norm_eq_of_mem_sphere u]

/-- The cone over a map into the unit sphere vanishes only at the origin. -/
@[simp]
theorem sphereCone_eq_zero_iff (hf : ∀ u, ‖f u‖ = 1) {x : E} : sphereCone f x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_sphereCone hf, norm_eq_zero]

/-- If the values of `f` are bounded in norm by `c`, the cone over `f` grows at most like `c`
times the norm. -/
theorem norm_sphereCone_le {c : ℝ} (hc : ∀ u, ‖f u‖ ≤ c) (x : E) :
    ‖sphereCone f x‖ ≤ c * ‖x‖ := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, u, rfl⟩
  · simp
  rw [sphereCone_smul_coe hr.le, norm_smul, norm_smul, norm_eq_of_mem_sphere u, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc u) (norm_nonneg _)

/-- The cone over a continuous map whose values are bounded in norm is continuous. -/
theorem continuous_sphereCone (hf : Continuous f) {c : ℝ} (hc : ∀ u, ‖f u‖ ≤ c) :
    Continuous (sphereCone f) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, sphereCone_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ y : E, ‖sphereCone f y‖ ≤ c * ‖y‖ := norm_sphereCone_le hc
    have h0 : Tendsto (fun y : E => c * ‖y‖) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)
    exact squeeze_zero (fun y => norm_nonneg _) hle h0
  · -- Away from the origin the cone is `(u, r) ↦ r • f u` in polar coordinates.
    have hcont : ContinuousOn (sphereCone f) {0}ᶜ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : ({0}ᶜ : Set E).domRestrict (sphereCone f) =
          (fun p => (p.2 : ℝ) • f p.1) ∘ homeomorphUnitSphereProd E := by
        funext y
        rw [domRestrict_apply, sphereCone_of_ne_zero y.property, Function.comp_apply,
          homeomorphUnitSphereProd_apply_snd_coe]
      rw [heq]
      exact ((continuous_subtypeVal.comp continuous_snd).smul (hf.comp continuous_fst)).comp
        (homeomorphUnitSphereProd E).continuous
    exact hcont.continuousAt (isOpen_compl_singleton.mem_nhds hx)

/-- The cone over `f` at `x` is `‖x‖ • f` of the direction of `x`, whatever direction `e` the
direction map assigns to the origin. -/
theorem sphereCone_eq_norm_smul_sphereDirection (e : sphere (0 : E) 1) (x : E) :
    sphereCone f x = ‖x‖ • f (sphereDirection e x) := by
  conv_lhs => rw [← norm_smul_sphereDirection e x]
  exact sphereCone_smul_coe (norm_nonneg x) _

end TauCeti

namespace ContinuousMap

open TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The **cone over a continuous map of unit spheres**: the continuous, norm-preserving, positively
homogeneous map `x ↦ ‖x‖ • u (‖x‖⁻¹ • x)` of the ambient spaces, sending the origin to the
origin. -/
def sphereCone (u : C(sphere (0 : E) 1, sphere (0 : F) 1)) : C(E, F) :=
  ⟨TauCeti.sphereCone ((↑) ∘ u), continuous_sphereCone (by fun_prop)
    fun v => (norm_eq_of_mem_sphere (u v)).le⟩

variable (u : C(sphere (0 : E) 1, sphere (0 : F) 1))

/-- The bundled cone is the cone `TauCeti.sphereCone` over `u`, read as a map into `F`. -/
theorem coe_sphereCone : ⇑u.sphereCone = TauCeti.sphereCone ((↑) ∘ u) :=
  (rfl)

/-- The cone over a continuous map of unit spheres vanishes only at the origin. -/
@[simp]
theorem sphereCone_apply_eq_zero_iff {x : E} : u.sphereCone x = 0 ↔ x = 0 :=
  sphereCone_eq_zero_iff fun v => norm_eq_of_mem_sphere (u v)

end ContinuousMap

namespace Homeomorph

open TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable (σ : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)

end Homeomorph
