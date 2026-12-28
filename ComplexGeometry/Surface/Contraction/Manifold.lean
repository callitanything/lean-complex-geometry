module

public import ComplexGeometry.Surface.Contraction.Atlas

/-!
# The contraction is a holomorphic map of complex surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

namespace Contraction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ}
variable (D : Contraction e i)

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]


theorem contDiffOn_transition (j k : Option X) :
    ContDiffOn ℂ ∞ ((D.patch j).symm.trans (D.patch k))
      ((D.patch j).symm.trans (D.patch k)).source := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  rw [← contMDiffAt_iff_contDiffAt]
  cases j with
  | none =>
    cases k with
    | none =>
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [D.centreChart.open_target.mem_nhds hz.1] with v hv
      exact D.coordinate_param hv
    | some x =>
      have ht : D.param z ≠ D.centre := hz.2.1
      have hs : (D.rep ∘ D.param) z ∈ (chartAt E x).source := hz.2.2
      exact (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hs).comp
        (f := D.rep ∘ D.param) z (D.contMDiffAt_rep_param hz.1 ht)
  | some x =>
    have h₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E x).symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz.1.1
    cases k with
    | none =>
      have hs : (chartAt E x).symm z ∈ D.localMap.target := D.project_mem.mp hz.2
      exact (D.contMDiffAt_coordinate_project hs).comp (f := (chartAt E x).symm) z h₁
    | some y =>
      have hs : (chartAt E x).symm z ∉ range i := hz.1.2
      have ht : (D.rep ∘ D.project ∘ (chartAt E x).symm) z ∈ (chartAt E y).source := hz.2.2
      have hc := (D.contMDiffAt_rep_project hs).comp z h₁
      exact (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas y) ht).comp
        (f := (D.rep ∘ D.project) ∘ (chartAt E x).symm) z hc

instance : IsManifold 𝓘(ℂ,E) ∞ D.Space := by
  apply isManifold_of_contDiffOn 𝓘(ℂ,E) ∞ D.Space
  intro u v hu hv
  obtain ⟨j,rfl⟩ := hu
  obtain ⟨k,rfl⟩ := hv
  simpa using D.contDiffOn_transition j k

theorem holomorphic : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.project := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨D.continuous.continuousAt,?_⟩
  change ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E (D.project x) ∘ D.project) x
  by_cases hx : D.project x = D.centre
  · rw [hx,D.chartAt_centre]
    exact D.contMDiffAt_coordinate_project (D.project_mem.mp (hx.symm ▸ D.centre_mem))
  · rw [D.chartAt_outside hx]
    have hs : x ∉ range i := mt D.project_eq_centre.mpr hx
    have ht : (D.rep ∘ D.project) x ∈ (chartAt E (D.rep (D.project x))).source :=
      mem_chart_source E _
    exact (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) ht).comp
      (f := D.rep ∘ D.project) x (D.contMDiffAt_rep_project hs)

end Contraction

end ComplexGeometry
