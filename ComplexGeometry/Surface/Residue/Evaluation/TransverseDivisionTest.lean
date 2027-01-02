module

import ComplexGeometry.Surface.Residue.Evaluation.TransverseNondivision
public import ComplexGeometry.AnalyticSet.Arc.TransverseArc
public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Testing divisibility of sections on a single arc at each smooth point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

universe u v

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {ι : Type u} {κ : Type v} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor s) (d : Module.finrank ℂ E = 2)
  {Z : Set X} (hf : (Z ∩ {x | s.val x = 0}).Finite)

include D d hf in
theorem dividesSection_iff_transverse :
    DividesSection s t ↔
      ∀ x ∈ hypersurfaceRegularLocus E {y | s.val y = 0}, x ∉ Z →
        ∃ c : ℂ → X, c 0 = x ∧ IsTransverseArc E {y | s.val y = 0} c ∧
          L.orderAlong s c ≤ K.orderAlong t c := by
  constructor
  · intro h x hx _
    obtain ⟨c,hc,ht⟩ := mem_regularLocus_iff_exists_transverseArc.mp hx
    exact ⟨c,hc,ht,h.le_orderAlong ht.1⟩
  · intro h
    by_contra hn
    obtain ⟨x,hx,hz,ht⟩ := D.exists_transverse_order_lt d hf hn
    obtain ⟨c,hc,ha,hle⟩ := h x hx hz
    exact (ht c hc ha).not_ge hle

end LineCocycle.IsCompactDivisor

end ComplexGeometry
