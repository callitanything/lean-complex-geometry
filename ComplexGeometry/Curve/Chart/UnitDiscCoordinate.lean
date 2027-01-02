module

import ComplexGeometry.Curve.Chart.CurveParameterChart
import ComplexGeometry.Fibration.Curve.OpenCurveParameter
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Centered holomorphic coordinates onto the unit disc
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Topology Metric

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

private theorem dilate_mem_iff (z : ℂ) {r : ℝ} (hr : 0 < r) :
    z * (r : ℂ)⁻¹ ∈ ball (0 : ℂ) 1 ↔ ‖z‖ < r := by
  rw [mem_ball,dist_zero_right,← div_eq_mul_inv,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr,div_lt_iff₀ hr,one_mul]

theorem exists_unit_disc_coordinate {b : B} {D : Set B} (hD : D ∈ 𝓝 b) :
    ∃ V : Opens B, b ∈ V ∧ (V : Set B) ⊆ D ∧ ConnectedSpace V ∧
      ∃ t : B → ℂ, t b = 0 ∧ (∀ y ∈ V, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ t y) ∧
      IsOpenEmbedding (fun y : V ↦ t y.val) ∧
      range (fun y : V ↦ t y.val) = ball (0 : ℂ) 1 := by
  let e := chartAt ℂ b
  have hb : b ∈ e.source := mem_chart_source ℂ b
  obtain ⟨U,hU,ho,hbU⟩ := mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds hb) hD)
  let W : Opens B := ⟨U,ho⟩
  let u : W → ℂ := fun y ↦ curveParameter b y.val
  have hu : IsOpenEmbedding u := isOpenEmbedding_curveParameter (hU.trans inter_subset_left)
  have h0 : (0 : ℂ) ∈ range u := ⟨⟨b,hbU⟩,curveParameter_self b⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hu.isOpen_range.mem_nhds h0)
  have hr' : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hr.ne')
  let d : ℂ ≃ₘ[ℂ] ℂ :=
    { toEquiv := (Homeomorph.mulRight₀ (r : ℂ)⁻¹ hr').toEquiv
      contMDiff_toFun := (contDiff_id.mul contDiff_const : ContDiff ℂ ∞
        (fun z : ℂ ↦ z * (r : ℂ)⁻¹)).contMDiff
      contMDiff_invFun := (contDiff_id.mul contDiff_const : ContDiff ℂ ∞
        (fun z : ℂ ↦ z * ((r : ℂ)⁻¹)⁻¹)).contMDiff }
  let t : B → ℂ := fun y ↦ curveParameter b y * (r : ℂ)⁻¹
  have ht : ContinuousOn t U :=
    (continuousOn_iff_continuous_domRestrict).mpr (d.contMDiff.continuous.comp hu.continuous)
  let V : Opens B := ⟨U ∩ t ⁻¹' ball 0 1,ht.isOpen_inter_preimage ho isOpen_ball⟩
  have hV : (V : Set B) ⊆ e.source := inter_subset_left.trans (hU.trans inter_subset_left)
  have ht0 : t b = 0 := by simp [t]
  have hv : b ∈ V := ⟨hbU,by simp [ht0]⟩
  have he : IsOpenEmbedding (fun y : V ↦ t y.val) :=
    d.toHomeomorph.isOpenEmbedding.comp (isOpenEmbedding_curveParameter hV)
  have him : range (fun y : V ↦ t y.val) = ball (0 : ℂ) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      exact y.property.2
    · intro w hw
      have hwr : w * (r : ℂ) * (r : ℂ)⁻¹ = w := mul_inv_cancel_right₀
        (by exact_mod_cast hr.ne') _
      obtain ⟨y,hy⟩ := hball (show w * (r : ℂ) ∈ ball (0 : ℂ) r by
        rw [mem_ball,dist_zero_right,← dilate_mem_iff _ hr,hwr]; exact hw)
      have hw' : t y.val = w := (congrArg (fun z ↦ z * (r : ℂ)⁻¹) hy).trans hwr
      exact ⟨⟨y.val,y.property,show t y.val ∈ ball (0 : ℂ) 1 by rwa [hw']⟩,hw'⟩
  refine ⟨V,hv,inter_subset_left.trans (hU.trans inter_subset_right),?_,t,ht0,
    fun y hy ↦ ?_,he,him⟩
  · have hconn := (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected
    rw [← him,← image_univ,he.isInducing.isPreconnected_image] at hconn
    let : PreconnectedSpace V := preconnectedSpace_iff_univ.mpr hconn
    exact ⟨⟨⟨b,hv⟩⟩⟩
  · exact (isLocalDiffeomorphAt_curveParameter (hV hy)).comp _ _ (d.isLocalDiffeomorph _)

end ComplexGeometry
