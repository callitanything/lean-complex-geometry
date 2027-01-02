module

import ComplexGeometry.AnalyticSet.Equation.ReducedSimpleEquation
public import Mathlib.Analysis.Convex.Topology
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.AnalyticSet.Arc.ArcCoordinates

/-!
# Small connected neighborhoods in the regular locus of a hypersurface
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ}

theorem exists_connected_slice_of_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : OpenPartialHomeomorph M (ℂ × F)) (hx : x ∈ e.source) (hz : (e x).1 = 0)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ (e y).1 = 0) {U : Set M} (hu : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsConnected (W ∩ Z) := by
  have hlocal : (U ∩ {y | y ∈ Z ↔ (e y).1 = 0}) ∈ 𝓝 x := inter_mem hu hs
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.mp hlocal
  let T : Set (ℂ × F) := e.target ∩ e.symm ⁻¹' O
  have hTo : IsOpen T := e.isOpen_inter_preimage_symm hOo
  have hxT : e x ∈ T := ⟨e.map_source hx, by simpa [e.left_inv hx] using hxO⟩
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp hTo (e x) hxT
  let S : Set (ℂ × F) := ({0} : Set ℂ) ×ˢ Metric.ball (e x).2 r
  have hS : S ⊆ Metric.ball (e x) r := by
    intro q hq
    have hq0 : q.1 = 0 := hq.1
    have hqb : q.1 ∈ Metric.ball (e x).1 r := by
      rw [hq0, hz]
      exact Metric.mem_ball_self hr
    have hh : q ∈ Metric.ball (e x).1 r ×ˢ Metric.ball (e x).2 r := ⟨hqb, hq.2⟩
    simpa only [ball_prod_same] using hh
  let W : Set M := e.source ∩ e ⁻¹' Metric.ball (e x) r
  have hWo : IsOpen W := e.isOpen_inter_preimage Metric.isOpen_ball
  have hxW : x ∈ W := ⟨hx, Metric.mem_ball_self hr⟩
  have hWO : W ⊆ O := by
    intro y hy
    have hh := (hrT hy.2).2
    change e.symm (e y) ∈ O at hh
    rw [e.left_inv hy.1] at hh
    exact hh
  have hWU : W ⊆ U := fun y hy ↦ (hO (hWO hy)).1
  have heq : W ∩ Z = e.symm '' S := by
    ext y
    constructor
    · rintro ⟨hy, hyZ⟩
      have hy0 : (e y).1 = 0 := ((hO (hWO hy)).2).mp hyZ
      refine ⟨e y, ?_, e.left_inv hy.1⟩
      have hb : e y ∈ Metric.ball (e x).1 r ×ˢ Metric.ball (e x).2 r := by
        have hh : e y ∈ Metric.ball (e x) r := hy.2
        rw [← ball_prod_same] at hh
        exact hh
      exact ⟨hy0, hb.2⟩
    · rintro ⟨q, hq, rfl⟩
      have hqt : q ∈ e.target := (hrT (hS hq)).1
      have hys : e.symm q ∈ e.source := e.map_target hqt
      have hyW : e.symm q ∈ W := ⟨hys, by
        change e (e.symm q) ∈ Metric.ball (e x) r
        rw [e.right_inv hqt]
        exact hS hq⟩
      refine ⟨hyW, ?_⟩
      apply ((hO (hWO hyW)).2).mpr
      rw [e.right_inv hqt]
      exact hq.1
  have hconn : IsConnected S := isConnected_singleton.prod
    ((convex_ball _ _).isConnected ⟨(e x).2, Metric.mem_ball_self hr⟩)
  refine ⟨W, hWo.mem_nhds hxW, hWU, ?_⟩
  rw [heq]
  exact hconn.image e.symm (e.continuousOn_symm.mono (fun q hq ↦ (hrT (hS hq)).1))

theorem eventually_mem_regular_component (hx : x ∈ hypersurfaceRegularLocus E Z) :
    ∀ᶠ y in 𝓝 x, y ∈ hypersurfaceRegularLocus E Z →
      connectedComponentIn (hypersurfaceRegularLocus E Z) y =
        connectedComponentIn (hypersurfaceRegularLocus E Z) x := by
  have hxR := hx
  obtain ⟨hxZ, f, hf, he, d, hd0, hd, hord⟩ := hx
  obtain ⟨P, e, hxs, hx0, heq, hreg⟩ := exists_chart_of_transverse_arc hf hd hd0 hord
  have he' : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ (e y).1 = 0 := by
    filter_upwards [he, heq] with y hy hy'
    simpa only [hy'] using hy
  let U : Set M := {y | y ∈ Z → y ∈ hypersurfaceRegularLocus E Z}
  have hU : U ∈ 𝓝 x := eventually_mem_hypersurfaceRegularLocus hxR
  obtain ⟨W, hW, hWU, hconn⟩ := exists_connected_slice_of_chart e hxs hx0 he' hU
  have hxW : x ∈ W ∩ Z := ⟨mem_of_mem_nhds hW, hxZ⟩
  have hsub : W ∩ Z ⊆ hypersurfaceRegularLocus E Z := fun y hy ↦ hWU hy.1 hy.2
  filter_upwards [hW] with y hy hyR
  have hyZ : y ∈ Z := hyR.1
  have hycomp := hconn.isPreconnected.subset_connectedComponentIn hxW hsub ⟨hy, hyZ⟩
  exact (connectedComponentIn_eq hycomp).symm

end ComplexGeometry
