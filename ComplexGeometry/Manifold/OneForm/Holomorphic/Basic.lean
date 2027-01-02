module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Analysis.Complex.Basic
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# Holomorphic one-forms in cotangent coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x a b : X}

/-- A covector at each point is stored in the preferred tangent coordinates.
To get its coefficients in chart `a`, transport the argument from `a`. -/
def chartCovector (α : X → E →L[ℂ] ℂ) (a x : X) : E →L[ℂ] ℂ :=
  (α x).comp (tangentCoordChange 𝓘(ℂ,E) a x x)

@[simp] theorem chartCovector_self (α : X → E →L[ℂ] ℂ) (x : X) :
    chartCovector α x x = α x := by
  ext v
  change α x (tangentCoordChange 𝓘(ℂ,E) x x x v) = α x v
  rw [tangentCoordChange_self (by simp)]

theorem chartCovector_change (α : X → E →L[ℂ] ℂ)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) :
    chartCovector α a x = (chartCovector α b x).comp (tangentCoordChange 𝓘(ℂ,E) a b x) := by
  ext v
  unfold chartCovector
  simp only [ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp (by
    simp only [extChartAt_source]
    exact ⟨⟨ha,hb⟩,mem_chart_source E x⟩)]

theorem chartCovector_eq_zero_iff (α : X → E →L[ℂ] ℂ) (ha : x ∈ (chartAt E a).source) :
    chartCovector α a x = 0 ↔ α x = 0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ by simp [chartCovector,h]⟩
  rw [← chartCovector_self α x,chartCovector_change α (mem_chart_source E x) ha,h]
  rfl

variable (E X) in
/-- Global holomorphic one-forms. Regularity is tested in a fixed frame
near each center. No closedness condition is imposed. -/
def holomorphicOneForms : Submodule ℂ (X → E →L[ℂ] ℂ) where
  carrier := {α | ∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (chartCovector α x) x}
  zero_mem' := by
    intro x
    have hz : chartCovector (0 : X → E →L[ℂ] ℂ) x = fun _ ↦ 0 := by
      ext
      simp [chartCovector]
    rw [hz]
    exact contMDiffAt_const
  add_mem' := by
    intro α β h k x
    exact (h x).add (k x)
  smul_mem' := by
    intro c α h x
    have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun _ : X ↦ c) x := contMDiffAt_const
    exact hc.smul (h x)

theorem mem_holomorphicOneForms_iff {α : X → E →L[ℂ] ℂ} :
    α ∈ holomorphicOneForms E X ↔
      ∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (chartCovector α x) x := Iff.rfl

end ComplexGeometry
