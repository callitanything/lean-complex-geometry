module

public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # The local support of a compact divisor -/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) (x : X)

include D in
/-- Near a point, the support is the union of exactly its components
which pass through that point. -/
theorem eventually_support_iff_components_at :
    ∀ᶠ y in 𝓝 x, s.val y = 0 ↔
      ∃ C : ↥(divisorComponents s), x ∈ C.val ∧ y ∈ C.val := by
  classical
  let := D.finite.fintype
  have hnear (C : ↥(divisorComponents s)) : ∀ᶠ y in 𝓝 x, x ∉ C.val → y ∉ C.val := by
    by_cases hx : x ∈ C.val
    · exact Filter.Eventually.of_forall (fun _ h ↦ (h hx).elim)
    · filter_upwards [C.property.1.1.analytic.isClosed.isOpen_compl.mem_nhds hx] with y hy _
      exact hy
  filter_upwards [Filter.eventually_all.mpr hnear] with y hy
  constructor
  · intro hs
    obtain ⟨C,hC⟩ := D.exists_component hs
    refine ⟨C,?_,hC⟩
    by_contra hn
    exact hy C hn hC
  · rintro ⟨C,_,hC⟩
    exact component_zero C hC

end ComplexGeometry.LineCocycle.IsCompactDivisor
