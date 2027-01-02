module

import ComplexGeometry.Surface.Divisor.Cohomology.AdjointRestriction
import ComplexGeometry.Divisor.LineBundle.PowerTrivialization
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalSquare
import ComplexGeometry.Surface.AlgebraicDimension.Zero.GenusOnePart
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Intersection
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# The restriction of adjoint powers to a numerically connected part
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsMinimalSurface

open Module CategoryTheory LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
  (hk : kodairaDimension E X ≠ ⊥)
  (hs : s ≠ 0) (hF : 0 ≤ F.intersectionNumber hm.dimension F)

include hm ha hk hs hF

theorem component_adjoint_degree_zero (D : IsCompactDivisor s) (j : ↥(divisorComponents s)) :
    (D.componentDivisor j).degree hm.dimension ((canonicalLine E X).tensor F) = 0 := by
  rw [IsCompactDivisor.degree_eq_intersectionNumber,intersectionNumber_comm,
    intersectionNumber_tensor_right,hm.canonical_intersection_eq_zero ha hk,
    intersectionNumber_eq_zero_of_algebraicDimension_zero hm.dimension ha hs hF,add_zero]

/-- A strict drop under twisting by the divisor gives a trivialization
on the full divisor, hence one for each power of the adjoint line. -/
theorem trivial_adjoint_powers_of_drop (D : IsCompactDivisor s)
    (hc : D.IsNumericallyConnected hm.dimension)
    (hlt : finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) <
      finrank ℂ ((canonicalLine E X).cohomology 2)) (n : ℕ) :
    Nonempty (divisorStructureModule s ≅
      divisorModule s (((canonicalLine E X).tensor F).power n)) := by
  apply trivial_divisorModule_power
  apply D.trivial_of_drop_two hm.dimension _ hc
    (arithmeticGenus_eq_one_of_nonneg hm.dimension ha hs hF)
    (hm.component_adjoint_degree_zero ha hk hs hF D)
  have he : (F.homLine ((canonicalLine E X).tensor F)).picardClass =
      (canonicalLine E X).picardClass := by
    simp [homLine,picardClass_tensor,picardClass_dual,mul_comm]
  obtain ⟨e⟩ := (picardClass_eq_iff _ _).mp he
  rw [(moduleCohomologyEquiv 2 e.moduleIso).finrank_eq]
  exact hlt

end ComplexGeometry.IsMinimalSurface
