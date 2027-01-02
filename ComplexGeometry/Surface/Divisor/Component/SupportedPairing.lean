module

import ComplexGeometry.Surface.Fibration.Intersection.ComponentKernel
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Algebra.IntersectionMatrix.Radical
public import ComplexGeometry.Surface.Fibration.Intersection.ComponentMatrix
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Divisor.Component.NegativeRestriction

/-!
# Intersection of two divisors supported in a fixed divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open Module Matrix

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]
  {ι μ ν : Type*} {L : LineCocycle E X ι} {s : L.sections}
  {J : LineCocycle E X μ} {t : J.sections} {R : LineCocycle E X ν} {a : R.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)
  (hJ : {x | t.val x = 0} ⊆ {x | s.val x = 0})
  (hR : {x | a.val x = 0} ⊆ {x | s.val x = 0})

include D hJ hR in
theorem intersectionNumber_supported [Fintype ↥(divisorComponents s)] :
    J.intersectionNumber d R = (fun i ↦ (D.weightOn i a : ℤ)) ⬝ᵥ
      D.componentMatrix d *ᵥ (fun i ↦ (D.weightOn i t : ℤ)) := by
  rw [← (D.of_subset hR).degree_eq_intersectionNumber, D.degree_eq_sum_of_subset d hR,
    D.componentMatrix_mulVec d hJ]
  simp only [dotProduct, D.degree_component]

variable (h₀ : ∀ i, (D.componentDivisor i).degree d L = 0)

include hJ h₀

theorem square_nonpos_of_supported : J.intersectionNumber d J ≤ 0 := by
  let := D.finite.fintype
  rw [D.intersectionNumber_supported d hJ hJ]
  exact D.componentMatrix_nonpos d h₀ _

include hR in
theorem orthogonal_of_supported_of_square_zero (hj : J.intersectionNumber d J = 0) :
    J.intersectionNumber d R = 0 := by
  let := D.finite.fintype
  rw [D.intersectionNumber_supported d hJ hJ] at hj
  rw [D.intersectionNumber_supported d hJ hR]
  exact IntersectionMatrix.dotProduct_eq_zero_of_nonpos (D.componentMatrix_isSymm d)
    (D.componentMatrix_nonpos d h₀) hj _

end ComplexGeometry.LineCocycle.IsCompactDivisor
