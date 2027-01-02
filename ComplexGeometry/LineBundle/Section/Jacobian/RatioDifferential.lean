module

import ComplexGeometry.LineBundle.Section.Differential.PowerFrame
import ComplexGeometry.LineBundle.Section.Differential.BracketRatio
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.LineBundle.Section.Operations
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Covectors calculated in the frame of a nonvanishing section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M} {n : ℕ}
variable (s t : H.sections) (u : (H.power n).sections) (hs : s.val x ≠ 0)
include hs

theorem sectionDifferential_ratio_frame :
    sectionDifferential t x + t.val x • (-(s.val x)⁻¹ • sectionDifferential s x) =
      s.val x • modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x := by
  apply LinearMap.ext
  intro v
  have hd := sectionBracket_ratio s t hs v
  change s.val x * sectionDifferential t x v - t.val x * sectionDifferential s x v =
    s.val x ^ 2 * modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x v at hd
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  field_simp
  linear_combination hd

theorem sectionDifferential_power_ratio_frame :
    sectionDifferential u x + (n * u.val x) • (-(s.val x)⁻¹ • sectionDifferential s x) =
      s.val x ^ n • modelDifferential E ℂ (fun y ↦ u.val y / s.val y ^ n) x := by
  apply LinearMap.ext
  intro v
  have h₁ := sectionDifferential_ratio_frame (H.powSection s n) u
    (x := x) (pow_ne_zero n hs)
  have hd : sectionDifferential u x v +
      u.val x * (-(s.val x ^ n)⁻¹ * sectionDifferential (H.powSection s n) x v) =
      s.val x ^ n * modelDifferential E ℂ (fun y ↦ u.val y / s.val y ^ n) x v := DFunLike.congr_fun h₁ v
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [← hd]
  have he := sectionDifferential_powSection_scaled s n x v
  congr 1
  field_simp
  linear_combination u.val x * he

end ComplexGeometry.LineCocycle
