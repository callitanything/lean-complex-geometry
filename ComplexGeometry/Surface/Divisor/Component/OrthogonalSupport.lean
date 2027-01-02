module

public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
import ComplexGeometry.Surface.Divisor.Component.SupportedPairing
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree

/-!
# Testing a nef class on a fixed support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]
  {ι μ ν : Type*} {L : LineCocycle E X ι} {s : L.sections}
  {J : LineCocycle E X μ} {t : J.sections} {R : LineCocycle E X ν} {a : R.sections}
  (D : IsCompactDivisor s) {d : finrank ℂ E = 2}

include D

theorem component_degree_zero_of_nef (h : J.IsNefOnCurves d)
    (h₀ : J.intersectionNumber d L = 0) :
    ∀ i, (D.componentDivisor i).degree d J = 0 := by
  apply (D.degree_eq_zero_iff_components d (K := J) _).mp
  · rwa [D.degree_eq_intersectionNumber]
  intro i
  rw [degree_eq_intersectionNumber]
  exact h (D.component i) i.property.1.1

theorem orthogonal_of_supported_of_nef (h : J.IsNefOnCurves d)
    (h₀ : J.intersectionNumber d L = 0)
    (ha : {x | a.val x = 0} ⊆ {x | s.val x = 0}) : J.intersectionNumber d R = 0 := by
  let := D.finite.fintype
  rw [← (D.of_subset ha).degree_eq_intersectionNumber, D.degree_eq_sum_of_subset d ha]
  apply Finset.sum_eq_zero
  intro i _
  have he := D.component_degree_zero_of_nef h h₀ i
  rw [D.degree_component] at he
  exact mul_eq_zero_of_right _ he

/-- A square-zero part is orthogonal to every component of its own
support, even when the original divisor is disconnected. -/
theorem component_degree_zero_of_supported_of_square_zero
    (h₀ : ∀ i, (D.componentDivisor i).degree d L = 0)
    (ht : {x | t.val x = 0} ⊆ {x | s.val x = 0}) (hj : J.intersectionNumber d J = 0)
    (B : IsCompactDivisor t) (i : ↥(divisorComponents t)) :
    (B.componentDivisor i).degree d J = 0 := by
  rw [degree_eq_intersectionNumber]
  have hi : {x | (B.component i).reducedSection.val x = 0} ⊆ {x | s.val x = 0} := by
    rw [B.reducedZeros]
    exact fun _ hx ↦ ht (component_zero i hx)
  exact D.orthogonal_of_supported_of_square_zero d ht hi h₀ hj

end ComplexGeometry.LineCocycle.IsCompactDivisor
