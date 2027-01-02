module

import ComplexGeometry.Analysis.Removable.BoundedExtension
import ComplexGeometry.Manifold.Chart.ChartFunctions
import ComplexGeometry.Manifold.Covering.Lift.DenseUniqueLift
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Extending bounded holomorphic functions on a complex manifold across a hypersurface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {g f : X → ℂ} {C : ℝ}

/-- Local extension, allowing the defining equation to be a zero germ. -/
theorem exists_local_extension_of_bounded {x : X}
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hf : ∀ᶠ y in 𝓝 x, g y ≠ 0 → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y ∧ ‖f y‖ ≤ C) :
    ∃ F : X → ℂ, ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ F y ∧ (g y ≠ 0 → F y = f y) := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have ht : e x ∈ e.target := e.map_source hx
  have hi : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm ht).tendsto
  have hh : ∀ᶠ z in 𝓝 (e x), (g ∘ e.symm) z ≠ 0 →
      AnalyticAt ℂ (f ∘ e.symm) z ∧ ‖(f ∘ e.symm) z‖ ≤ C := by
    filter_upwards [hi.eventually hf,e.open_target.mem_nhds ht] with z hz hzt hn
    have ha := (analyticAt_symm_chart_iff x (e.map_target hzt)).mpr (hz hn).1
    rw [show chartAt E x (e.symm z) = z from e.right_inv hzt] at ha
    exact ⟨ha,(hz hn).2⟩
  obtain ⟨H,hH,he⟩ := exists_analyticAt_extension_of_bounded
    ((analyticAt_symm_chart_iff x hx).mpr hg) hh
  have hc := (e.continuousAt hx).tendsto
  refine ⟨H ∘ e,?_⟩
  filter_upwards [hc.eventually hH.eventually_analyticAt, hc.eventually he,
    e.open_source.mem_nhds hx] with y hy hfy hys
  have hsm : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ e y :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hys
  refine ⟨hy.contDiffAt.contMDiffAt.comp y hsm,?_⟩
  change g (e.symm (e y)) ≠ 0 → H (e y) = f (e.symm (e y)) at hfy
  rw [e.left_inv hys] at hfy
  exact hfy

theorem existsUnique_extension_of_bounded_dense (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ g)
    (hd : Dense {y | g y ≠ 0})
    (hf : ∀ y, g y ≠ 0 → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y ∧ ‖f y‖ ≤ C) :
    ∃! F : X → ℂ, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F ∧ ∀ y, g y ≠ 0 → F y = f y := by
  refine existsUnique_contMDiff_of_dense_unique (R := fun y u ↦ g y ≠ 0 → u = f y) hd
    (fun y hy _ _ ha hb ↦ (ha hy).trans (hb hy).symm) ?_
  exact fun x ↦ exists_local_extension_of_bounded (hg x) (Eventually.of_forall hf)

end ComplexGeometry
