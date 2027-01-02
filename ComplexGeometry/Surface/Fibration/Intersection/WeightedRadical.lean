module

import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveGenus
import ComplexGeometry.Surface.Fibration.Intersection.ComponentKernel
public import ComplexGeometry.Surface.Divisor.Component.WeightedDegree

/-!
# An auxiliary degree detects the radical of a connected divisor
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
  [T2Space X] (d : finrank ℂ E = 2)

/-- A cycle on a connected fiber which has self-intersection zero
is detected by any line of nonzero total degree on the fiber. -/
theorem weighted_eq_zero_of_two_degrees (hc : IsConnected {x | s.val x = 0})
    (h₀ : ∀ i, (D.componentDivisor i).degree d L = 0)
    {κ : Type*} (K : LineCocycle E X κ) (hne : D.degree d K ≠ 0)
    (m : ↥(divisorComponents s) → ℕ)
    (hsq : (D.weightedDivisor m).degree d (weightedTensor D.equations.line m) = 0)
    (hm : (D.weightedDivisor m).degree d K = 0) : m = 0 := by
  rw [D.degree_weighted_pair] at hsq
  obtain ⟨k,hk⟩ := (D.componentMatrix_int_eq_zero_iff d hc h₀ _).mp hsq
  have he : (D.weightedDivisor m).degree d K = k * D.primitiveDivisor.degree d K := by
    rw [D.degree_weighted d m, D.degree_weighted d D.primitiveWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hk i, mul_assoc]
  have hn : D.primitiveDivisor.degree d K ≠ 0 :=
    mt (D.primitive_degree_eq_zero_iff d hc.nonempty K).mp hne
  have hz := (mul_eq_zero.mp (he.symm.trans hm)).resolve_right hn
  funext i
  have hi := hk i
  rw [hz, zero_mul] at hi
  exact Int.natCast_eq_zero.mp hi

end ComplexGeometry.LineCocycle.IsCompactDivisor
