module

import ComplexGeometry.Divisor.Reduced.ReducedCartier
import ComplexGeometry.AnalyticSet.Arc.TransverseOrder
public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.AnalyticSet.Arc.TransverseArc
public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation

/-!
# The canonical section for the reduced support
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

namespace LineCocycle

variable {ι : Type*} {L : LineCocycle E M ι} {s : L.sections} {Z : Set M}

/-- In every local frame the section generates the vanishing ideal. -/
def IsReducedSection (L : LineCocycle E M ι) (s : L.sections) (Z : Set M) : Prop :=
  ∀ i x, x ∈ L.domain i → IsReducedEquationAt E Z (L.coeff s.val i) x

theorem IsReducedSection.eq_zero_iff (h : L.IsReducedSection s Z) (x : M) :
    s.val x = 0 ↔ x ∈ Z := by
  have hh := (h (L.indexAt x) x (L.mem_domain x)).support.self_of_nhds
  simpa only [L.coeff_indexAt] using hh.symm

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem IsReducedSection.orderAlong_eq_one_iff (h : L.IsReducedSection s Z)
    {d : ℂ → M} (hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0) :
    L.orderAlong s d = 1 ↔ IsTransverseArc E Z d := by
  have hh := h (L.indexAt (d 0)) (d 0) (L.mem_domain (d 0))
  simpa only [LineCocycle.orderAlong, curveOrderAt_model] using (hh.transverse_iff hd).symm

end LineCocycle

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {Z : Set M}

theorem IsAnalyticHypersurface.exists_reduced_section (h : IsAnalyticHypersurface E Z) :
    ∃ (L : LineCocycle E M M) (s : L.sections), L.IsReducedSection s Z := by
  obtain ⟨D, hD⟩ := h.exists_reduced_cartier
  refine ⟨D.line, D.canonicalSection, ?_⟩
  intro i x hx
  apply (hD i x hx).congr
  filter_upwards [(D.domain i).isOpen.mem_nhds hx] with y hy
  exact (D.coeff_canonicalSection hy).symm

end ComplexGeometry
