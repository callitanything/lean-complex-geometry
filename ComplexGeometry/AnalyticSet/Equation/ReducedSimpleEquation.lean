module

public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation
import ComplexGeometry.AnalyticSet.Regular.SimpleEquationCriterion
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedSupport
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# A simple local equation generates the vanishing ideal
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ}

theorem IsReducedEquationAt.of_chart (hc : x ∈ (chartAt E c).source)
    {F : E → ℂ} (hF : AnalyticAt ℂ F (chartAt E c x))
    (hr : Squarefree (ofAnalyticAt F hF))
    (hs : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ F (chartAt E c y) = 0) :
    IsReducedEquationAt E Z (F ∘ chartAt E c) x := by
  let e := chartAt E c
  have ht : e x ∈ e.target := e.map_source hc
  have he : ((F ∘ e) ∘ e.symm) =ᶠ[𝓝 (e x)] F := by
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    change F (e (e.symm z)) = F z
    rw [e.right_inv hz]
  have hF' : AnalyticAt ℂ ((F ∘ e) ∘ e.symm) (e x) := hF.congr he.symm
  have heq : ofAnalyticAt _ hF' = ofAnalyticAt F hF := (ofAnalyticAt_eq_iff).mpr he
  apply IsReducedEquationAt.of_squarefree_chart hc hF' ?_ hs
  rwa [heq]

theorem IsReducedEquationAt.of_transverse_arc
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x) (hz : f x = 0)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ f y = 0)
    {d : ℂ → M} (hd : d 0 = x) (ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0)
    (ho : analyticOrderAt (f ∘ d) 0 = 1) :
    IsReducedEquationAt E Z f x := by
  let e := chartAt E x
  have hc : x ∈ e.source := mem_chart_source E x
  have hF : AnalyticAt ℂ (f ∘ e.symm) (e x) := (analyticAt_symm_chart_iff x hc).mpr hf
  have hF0 : (f ∘ e.symm) (e x) = 0 := by simpa [e.left_inv hc] using hz
  have hder : fderiv ℂ (f ∘ e.symm) (e x) ≠ 0 :=
    (exists_transverse_arc_iff_chart hc hf hz).mp ⟨d, hd, ha, ho⟩
  have hp := prime_germ_of_fderiv_ne_zero hF hF0 hder
  exact IsReducedEquationAt.of_squarefree_chart hc hF hp.squarefree hs

theorem eventually_mem_hypersurfaceRegularLocus (hx : x ∈ hypersurfaceRegularLocus E Z) :
    ∀ᶠ y in 𝓝 x, y ∈ Z → y ∈ hypersurfaceRegularLocus E Z := by
  obtain ⟨hxZ, f, hf, hs, d, hd, ha, ho⟩ := hx
  let e := chartAt E x
  let F : E → ℂ := f ∘ e.symm
  have hxsource : x ∈ e.source := mem_chart_source E x
  have hF : AnalyticAt ℂ F (e x) := (analyticAt_symm_chart_iff x hxsource).mpr hf
  have hfzero : f x = 0 := hs.self_of_nhds.mp hxZ
  have hder : fderiv ℂ F (e x) ≠ 0 :=
    (exists_transverse_arc_iff_chart hxsource hf hfzero).mp ⟨d, hd, ha, ho⟩
  have hne : ∀ᶠ z in 𝓝 (e x), fderiv ℂ F z ≠ 0 := hF.fderiv.continuousAt.eventually_ne hder
  have hchart := (e.continuousAt hxsource).tendsto
  filter_upwards [e.open_source.mem_nhds hxsource, hchart.eventually hF.eventually_analyticAt,
    hchart.eventually hne, hs.eventually_nhds] with y hys hyF hyne hysupp hyZ
  have hsupport : ∀ᶠ z in 𝓝 y, z ∈ Z ↔ F (e z) = 0 := by
    filter_upwards [hysupp, e.open_source.mem_nhds hys] with z hz hzs
    simpa only [F, Function.comp_apply, e.left_inv hzs] using hz
  exact mem_hypersurfaceRegularLocus_of_chart hys hyF (hsupport.self_of_nhds.mp hyZ) hyne hsupport

end ComplexGeometry
