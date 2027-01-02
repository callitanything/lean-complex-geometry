module

import ComplexGeometry.Surface.AlgebraicDimension.BoundedDivisorIntersection
import ComplexGeometry.Surface.Divisor.Component.ComponentRestrictionBound
import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# Numerical triviality and absence of base points for pencils
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι : Type u} {A : LineCocycle E X ι} {s : A.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)

namespace LineCocycle

namespace IsCompactDivisor

include D d

variable (h : ∀ j : ↥(divisorComponents s), ∀ {κ : Type u} (M : LineCocycle E X κ),
      ∀ v : M.sections, (∃ x ∈ j.val, v.val x ≠ 0) →
        ∀ u : M.sections, ∃ c : ℂ, ∀ x ∈ j.val, u.val x = c * v.val x)

include h

/-- Proportionality is required separately on the reduced components.
The proportionality constants need not agree. -/
theorem intersectionNumber_eq_zero_of_proportional
    (hsq : 0 ≤ A.intersectionNumber d A) {ν : Type*} (L : LineCocycle E X ν) :
    L.intersectionNumber d A = 0 :=
  D.intersectionNumber_eq_zero_of_section_bound d hsq (D.finrank_sub_le_sum_weight h) L

/-- A pencil with no fixed component has no base point if sections of
every line restrict proportionally on the components of one member. -/
theorem commonZeros_eq_empty_of_proportional {t : A.sections}
    (ht : ∀ j : ↥(divisorComponents s), ∃ x ∈ j.val, t.val x ≠ 0) :
    commonZeros s t = ∅ := by
  have hf := (D.finite_commonZeros_iff d).mpr ht
  have hsq := intersectionNumber_nonneg d D.dense hf
  exact (intersectionNumber_eq_zero_iff d D.dense hf).mp
    (D.intersectionNumber_eq_zero_of_proportional d h hsq A)

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
