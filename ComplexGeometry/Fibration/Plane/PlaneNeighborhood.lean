module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Algebra.Order.Algebra

/-!
# A basis of topological disc neighborhoods in a complex curve
-/

public section

open Filter Function Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

open Metric

theorem nonempty_ball_homeomorph_complex (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Nonempty (↥(ball z r) ≃ₜ ℂ) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.unitBallBall z r hr
  have h : Nonempty (↥(ball (0 : ℂ) 1) ≃ₜ ↥(ball z r)) := by
    exact ⟨e.toHomeomorphSourceTarget⟩
  exact ⟨((Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1).trans h.some).symm⟩

theorem exists_plane_neighborhood {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
    {b : B} {U : Set B} (hU : U ∈ 𝓝 b) :
    ∃ V : Opens B, b ∈ V ∧ (V : Set B) ⊆ U ∧ Nonempty (↥V ≃ₜ ℂ) := by
  let e := chartAt ℂ b
  have hb : b ∈ e.source := mem_chart_source ℂ b
  have ht : e.symm ⁻¹' U ∈ 𝓝 (e b) :=
    (e.symm.continuousAt (e.map_source hb)).preimage_mem_nhds (by rwa [e.left_inv hb])
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source hb)) ht)
  let W := e.symm '' ball (e b) r
  have hW := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball (hu.trans inter_subset_left)
  let V : Opens B := ⟨W, hW⟩
  have hbase : b ∈ V := ⟨e b, mem_ball_self hr, e.left_inv hb⟩
  have hsub : (V : Set B) ⊆ U := image_subset_iff.mpr (hu.trans inter_subset_right)
  let H : ball (e b) r ≃ₜ V :=
    e.symm.homeomorphOfImageSubsetSource (hu.trans inter_subset_left) rfl
  obtain ⟨K⟩ := nonempty_ball_homeomorph_complex (e b) hr
  exact ⟨V, hbase, hsub, ⟨H.symm.trans K⟩⟩

end ComplexGeometry
