module

import ComplexGeometry.Analysis.ZeroSet.DirectionGerm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Detecting holomorphic germs on a single arc

Two nonzero germs stay nonzero along a common complex line in local
coordinates. Neither germ has to be nonvanishing at the center.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] {x : M} {f g : M → ℂ}

theorem exists_detecting_arc (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g x)
    (hnf : ¬ f =ᶠ[𝓝 x] 0) (hng : ¬ g =ᶠ[𝓝 x] 0) :
    ∃ c : ℂ → M, c 0 = x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0 ∧
      (¬ (f ∘ c) =ᶠ[𝓝 0] 0) ∧ ¬ (g ∘ c) =ᶠ[𝓝 0] 0 := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have htarget : e x ∈ e.target := e.map_source hx
  have hchart : Tendsto e (𝓝 x) (𝓝 (e x)) := (e.continuousAt hx).tendsto
  let F : E → ℂ := f ∘ e.symm
  let G : E → ℂ := g ∘ e.symm
  have hF : AnalyticAt ℂ F (e x) := (analyticAt_symm_chart_iff x hx).mpr hf
  have hG : AnalyticAt ℂ G (e x) := (analyticAt_symm_chart_iff x hx).mpr hg
  have hFne : ¬ F =ᶠ[𝓝 (e x)] 0 := by
    intro he
    apply hnf
    filter_upwards [hchart.eventually he, e.open_source.mem_nhds hx] with y hy hys
    change f (e.symm (e y)) = 0 at hy
    change f y = 0
    simpa only [e.left_inv hys] using hy
  have hGne : ¬ G =ᶠ[𝓝 (e x)] 0 := by
    intro he
    apply hng
    filter_upwards [hchart.eventually he, e.open_source.mem_nhds hx] with y hy hys
    change g (e.symm (e y)) = 0 at hy
    change g y = 0
    simpa only [e.left_inv hys] using hy
  have hprod : SeveralComplexVariables.AnalyticGerm.ofAnalyticAt (F * G) (hF.mul hG) ≠ 0 := by
    rw [SeveralComplexVariables.AnalyticGerm.ofAnalyticAt_mul F G hF hG]
    exact mul_ne_zero ((SeveralComplexVariables.AnalyticGerm.ofAnalyticAt_ne_zero_iff hF).mpr hFne)
      ((SeveralComplexVariables.AnalyticGerm.ofAnalyticAt_ne_zero_iff hG).mpr hGne)
  obtain ⟨v, hv⟩ := exists_line_ne_zero_of_germ (hF.mul hG) hprod
  let line : ℂ → E := fun z ↦ e x + z • v
  let c : ℂ → M := e.symm ∘ line
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hline : AnalyticAt ℂ line 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hline0 : line 0 = e x := by simp [line]
  have he : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e.symm (e x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) htarget
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0 := by
    have he' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e.symm (line 0) := by
      simpa only [hline0] using he
    exact he'.comp 0 hline.contDiffAt.contMDiffAt
  refine ⟨c, ?_, hc, ?_, ?_⟩
  · simpa [c, line] using e.left_inv hx
  · intro hz
    apply hv
    filter_upwards [hz] with z hz
    change f (c z) = 0 at hz
    change f (e.symm (line z)) * g (e.symm (line z)) = 0
    rw [← show c z = e.symm (line z) from rfl, hz, zero_mul]
  · intro hz
    apply hv
    filter_upwards [hz] with z hz
    change g (c z) = 0 at hz
    change f (e.symm (line z)) * g (e.symm (line z)) = 0
    rw [← show c z = e.symm (line z) from rfl, hz, mul_zero]

end ComplexGeometry
