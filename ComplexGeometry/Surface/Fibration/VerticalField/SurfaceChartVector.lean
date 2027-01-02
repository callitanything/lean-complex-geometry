module

import ComplexGeometry.Algebra.AlternatingForm.SurfaceVectorChange
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Manifold.Product.ProductDifferential

/-!
# A tangent vector from a scalar function in holomorphic surface coordinates
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

variable {x y : X} {t : X → ℂ}

theorem chartDifferential_scalar_self (t : X → ℂ) (x : X) :
    chartDifferential E ℂ t x x = modelDifferential E ℂ t x := by
  ext z
  rw [chartDifferential_scalar (mem_chart_source E x)]
  change modelDifferential E ℂ t x (tangentCoordChange 𝓘(ℂ,E) x x x z) = _
  rw [tangentCoordChange_self (by simp)]

theorem surfaceVector_scalar_change (hy : y ∈ (chartAt E x).source) (t : X → ℂ) :
    preferredToChart hy (surfaceVector e (modelDifferential E ℂ t y)) =
      transition E x y y • surfaceVector e (chartDifferential E ℂ t x y) := by
  rw [surfaceVector_change,det_preferredToChart]
  congr 2
  ext w
  exact (chartDifferential_scalar hy w).symm

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem contMDiffAt_surfaceVector {q : X → E →ₗ[ℂ] ℂ}
    (h : ∀ w, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ q y w) x) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun y ↦ surfaceVector e (q y)) x := by
  simp only [surfaceVector_apply]
  have hf := (h (e.symm (0,1))).prodMk_space (h (e.symm (1,0))).neg
  exact (e.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt).comp x hf

theorem contMDiffAt_chartVector (ht : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ t x) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ surfaceVector e (chartDifferential E ℂ t x y)) x :=
  contMDiffAt_surfaceVector e (fun w ↦ contMDiffAt_chartDifferential ht w)

end ComplexGeometry
