module

import ComplexGeometry.Analysis.Hypersurface.Prime.PrimeAlternative
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedSupport
import ComplexGeometry.AnalyticSet.Regular.SimpleEquationCriterion
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Analytic continuation at regular points of a hypersurface
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ} {A : Set M}

/-- An analytic subset either contains the hypersurface germ at a regular
point or misses a relatively dense part of every sufficiently small piece. -/
theorem IsAnalyticSubset.regular_alternative (ha : IsAnalyticSubset E A)
    (hx : x ∈ hypersurfaceRegularLocus E Z) :
    (∀ᶠ y in 𝓝 x, y ∈ Z → y ∈ A) ∨
    (∀ᶠ y in 𝓝 x, y ∈ Z → ∃ᶠ z in 𝓝 y, z ∈ Z ∧ z ∉ A) := by
  obtain ⟨hxZ, f, hf, hs, d, hd, hdreg, ho⟩ := hx
  let e := chartAt E x
  let F : E → ℂ := f ∘ e.symm
  have hsource : x ∈ e.source := mem_chart_source E x
  have htarget : e x ∈ e.target := e.map_source hsource
  have hsymm : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hsource] using (e.continuousAt_symm htarget).tendsto
  have hchart : Tendsto e (𝓝 x) (𝓝 (e x)) := (e.continuousAt hsource).tendsto
  have hF : AnalyticAt ℂ F (e x) := (analyticAt_symm_chart_iff x hsource).mpr hf
  have hfzero : f x = 0 := hs.self_of_nhds.mp hxZ
  have hFzero : F (e x) = 0 := by simpa [F, e.left_inv hsource] using hfzero
  have hder : fderiv ℂ F (e x) ≠ 0 :=
    (exists_transverse_arc_iff_chart hsource hf hfzero).mp ⟨d, hd, hdreg, ho⟩
  have hp := prime_germ_of_fderiv_ne_zero hF hFzero hder
  obtain ⟨n, u, hu, he⟩ := ha.chart_equations x
  have he' : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ A ↔ ∀ i, u i z = 0 := by
    filter_upwards [hsymm.eventually he, e.open_target.mem_nhds htarget] with z hz hzt
    change e.symm z ∈ A ↔ ∀ i, u i (e (e.symm z)) = 0 at hz
    simpa only [e.right_inv hzt] using hz
  rcases prime_germ_alternative (A := e.symm ⁻¹' A) hF hp hu he' with hinside | houtside
  · left
    filter_upwards [hchart.eventually hinside, hs, e.open_source.mem_nhds hsource] with y hy hys hyS hyZ
    have hzero : F (e y) = 0 := by
      simpa only [F, Function.comp_apply, e.left_inv hyS] using hys.mp hyZ
    have hmem : e.symm (e y) ∈ A := hy hzero
    simpa only [e.left_inv hyS] using hmem
  · right
    filter_upwards [hchart.eventually houtside, hs.eventually_nhds,
      e.open_source.mem_nhds hsource] with y hy hys hyS hyZ
    have hyzero : F (e y) = 0 := by
      simpa only [F, Function.comp_apply, e.left_inv hyS] using hys.self_of_nhds.mp hyZ
    have hyt : e y ∈ e.target := e.map_source hyS
    have hsy : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      simpa only [e.left_inv hyS] using (e.continuousAt_symm hyt).tendsto
    apply hsy.frequently
    apply ((hy hyzero).and_eventually (hsy.eventually hys)).mono
    rintro z ⟨⟨hzf, hza⟩, hzs⟩
    exact ⟨hzs.mpr hzf, hza⟩

end ComplexGeometry
