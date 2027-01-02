module

import ComplexGeometry.Surface.Fibration.VerticalField.ReducedSurfaceVector
import ComplexGeometry.Surface.Elliptic.Vertical.ComponentEquations
import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.Surface.Elliptic.Vertical.PrimitiveExcess
public import ComplexGeometry.Surface.Fibration.VerticalField.DividedSurfaceVector

/-!
# Canceling the excess section at every point of the fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) [Fintype ↥(divisorComponents s)]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) {x : X} {a h : X → ℂ}

/-- Cancellation is valid at singular points too. Nonvanishing is only
asserted here on the regular locus of the support. -/
theorem exists_excess_cancellation
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a x) (ha₀ : a x ≠ 0)
    (hh : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ h x) (hh₀ : h x ≠ 0) (k : ℕ) :
    ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧
      (x ∈ hypersurfaceRegularLocus E {y | s.val y = 0} → W x ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, D.excessLine.coeff D.excessSection.val (D.excessLine.indexAt x) y • W y =
        dividedSurfaceVector e a
          (D.primitiveLine.coeff D.primitiveSection.val (D.primitiveLine.indexAt x)) h k x y := by
  classical
  let c := D.componentEquation x
  refine ⟨reducedSurfaceVector Finset.univ c D.primitiveExcess e a h k x,
    contMDiffAt_reducedSurfaceVector _ _ ha (fun i _ ↦ D.componentEquation_holomorphic x i)
      hh hh₀ k,?_,?_⟩
  · intro hx
    obtain ⟨i,hi,ho,hd⟩ := D.exists_simple_componentEquation hx
    exact reducedSurfaceVector_ne_zero _ _ (Finset.mem_univ i) hi (fun j _ ↦ ho j)
      hd ha₀ hh₀ k
  · have hn : ∀ᶠ y in 𝓝 x, ∀ i, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (c i) y :=
      eventually_all.mpr fun i ↦ eventually_contMDiffAt_scalar
        (D.componentEquation_holomorphic x i)
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),hn] with y hy hcy
    rw [D.excess_coeff,funext (D.primitive_coeff x)]
    exact smul_reducedSurfaceVector _ _ hy (fun i _ ↦ hcy i) k

end ComplexGeometry.LineCocycle.IsCompactDivisor
