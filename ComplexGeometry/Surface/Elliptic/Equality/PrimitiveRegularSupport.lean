module

import ComplexGeometry.Surface.Fibration.Primitive.IrreduciblePrimitive
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.AnalyticSet.Regular.RegularCriterion

/-!
# The primitive divisor of a connected smooth support
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections} (D : IsCompactDivisor s)
  [Fintype ↥(divisorComponents s)]

theorem isDefiningSection_primitive_of_regularLocus (e : E ≃ₗ[ℂ] ℂ × ℂ) {S : Set X}
    (hs : ∀ x, s.val x = 0 ↔ x ∈ S) (hc : IsConnected S)
    (hr : hypersurfaceRegularLocus E S = S) :
    IsDefiningSection D.primitiveSection S := by
  have he : {x | s.val x = 0} = S := Set.ext hs
  have hi := D.hypersurface.irreducible_iff_connected_regularLocus.mpr (by rw [he,hr]; exact hc)
  refine ⟨fun x ↦ (D.primitive_zero_iff x).trans (hs x),fun x hx ↦ ?_⟩
  apply D.transverse_primitive_of_regular e hi
  rw [he,hr]
  exact (hs x).mp ((D.primitive_zero_iff x).mp hx)

end ComplexGeometry.LineCocycle.IsCompactDivisor
