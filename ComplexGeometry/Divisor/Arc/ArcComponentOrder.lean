module

public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.AnalyticSet.AnalyticComponents
import ComplexGeometry.AnalyticSet.Arc.TransverseOrder

/-!
# Orders of reduced components on transverse arcs
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E : Type*} {M ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections} {c : ℂ → M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {Z S T : Set M}

open scoped Classical in
theorem IsReducedSection.orderAlong_component (h : L.IsReducedSection s S)
    (hZ : IsAnalyticHypersurface E Z)
    (hS : S ∈ analyticComponents E Z) (hT : T ∈ analyticComponents E Z)
    (hc : IsTransverseArc E Z c) (hx : c 0 ∈ T) :
    L.orderAlong s c = if T = S then 1 else 0 := by
  obtain ⟨ht, hn⟩ := (hZ.transverse_iff_of_mem_component hT hx).mp hc
  by_cases he : T = S
  · subst S
    simp only [ite_true]
    exact (h.orderAlong_eq_one_iff hc.1).mpr ht
  · simp only [he, ↓reduceIte]
    apply (orderAlong_eq_zero hc.1).mpr
    intro hz
    exact hn S hS (Ne.symm he) ((h.eq_zero_iff (c 0)).mp hz)

end LineCocycle

end ComplexGeometry
