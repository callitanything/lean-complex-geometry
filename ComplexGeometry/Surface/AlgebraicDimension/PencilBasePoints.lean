module

import ComplexGeometry.LineBundle.Meromorphic.PencilSpecialization
import ComplexGeometry.Divisor.Equation.CoprimeDivisors
import ComplexGeometry.Surface.AlgebraicDimension.PencilIntersection
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection

/-!
# Elimination of pencil base points in algebraic dimension at most one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

namespace LineCocycle

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {A : LineCocycle E X ι} {s t : A.sections}
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X ≤ 1)

include d ha

/-- The line of any moving pencil without a fixed component pairs
trivially with every ambient line. -/
theorem intersectionNumber_eq_zero_of_pencil (hs : s ≠ 0) (hf : (commonZeros s t).Finite)
    (L : LineCocycle E X κ) : L.intersectionNumber d A = 0 := by
  have D := IsCompactDivisor.of_dense (A.dense_nonzero hs)
  have ht := (D.finite_commonZeros_iff d).mp hf
  refine D.intersectionNumber_eq_zero_of_proportional d ?_
    (intersectionNumber_nonneg d D.dense hf) L
  intro j μ M v hv u
  exact proportional_on_pencil_member ha hs (IsCompactDivisor.irreducible j)
    (fun _ hx ↦ IsCompactDivisor.component_zero j hx) (ht j) hv u

/-- Local relative primality suffices, even for the identically zero
numerator. No minimality of the surface is required. -/
theorem commonZeros_eq_empty_of_isRelPrime
    (hp : ∀ x, IsRelPrime (sectionGerm s x) (sectionGerm t x)) :
    commonZeros s t = ∅ := by
  by_cases hs : s = 0
  · subst s
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have he : sectionGerm (0 : A.sections) x = 0 := by
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      filter_upwards with y
      change A.factor (A.indexAt y) (A.indexAt x) y * 0 = 0
      exact mul_zero _
    have hu := hp x (show sectionGerm t x ∣ sectionGerm (0 : A.sections) x by
      rw [he]; exact dvd_zero _) dvd_rfl
    exact (holomorphicGerms.isUnit_iff _).mp hu (by rw [value_sectionGerm]; exact hx.2)
  have D := IsCompactDivisor.of_dense (A.dense_nonzero hs)
  have hf := D.finite_commonZeros_of_isRelPrime d hp
  exact (intersectionNumber_eq_zero_iff d D.dense hf).mp
    (intersectionNumber_eq_zero_of_pencil d ha hs hf A)

/-- Every meromorphic function has a presentation without simultaneous zeros. -/
theorem exists_sections_without_commonZeros (F : meromorphicFunctions E X) :
    ∃ (L : LineCocycle E X X) (u v : L.sections) (hv : Dense {x | v.val x ≠ 0}),
      meromorphicQuotient u v hv = F ∧ commonZeros u v = ∅ := by
  obtain ⟨L, u, v, hv, he, hp⟩ := exists_reduced_sections F
  exact ⟨L, u, v, hv, he, commonZeros_eq_empty_of_isRelPrime d ha hp⟩

end LineCocycle

end ComplexGeometry
