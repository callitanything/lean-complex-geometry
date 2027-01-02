module

import ComplexGeometry.AnalyticSet.Arc.TransverseOrder
import ComplexGeometry.AnalyticSet.Regular.SimpleEquation
public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic

/-!
# The differential of a reduced equation at a regular point
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x : X} {g : X → ℂ} {S : Set X}

theorem IsReducedEquationAt.surjective_of_mem_regularLocus
    (h : IsReducedEquationAt E S g x) (hx : x ∈ hypersurfaceRegularLocus E S) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x) := by
  obtain ⟨c,rfl,hc⟩ := mem_regularLocus_iff_exists_transverseArc.mp hx
  have ho := (h.transverse_iff hc.1).mp hc
  have hz : g (c 0) = 0 := h.support.self_of_nhds.mp hx.1
  have hs := (curveOrderAt_eq_one_iff_surjective (h.regular.comp 0 hc.1) hz).mp
    ((curveOrderAt_model _ _).trans ho)
  rw [mfderiv_comp 0 (h.regular.mdifferentiableAt (by simp))
    (hc.1.mdifferentiableAt (by simp))] at hs
  intro z
  obtain ⟨v,hv⟩ := hs z
  exact ⟨mfderiv 𝓘(ℂ) 𝓘(ℂ,E) c 0 v,hv⟩

end ComplexGeometry
