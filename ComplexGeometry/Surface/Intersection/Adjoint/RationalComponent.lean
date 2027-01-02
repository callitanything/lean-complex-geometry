module

import ComplexGeometry.Surface.Intersection.Adjoint.Component
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
import ComplexGeometry.Surface.Intersection.Adjoint.Effective
import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Normalization.IrreducibleGenus

/-!
# Rational components with trivial normal line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2} {s : L.sections}

theorem IsReducedSection.rational_of_isotropic_of_canonical_neg
    {S : Set M} (hr : L.IsReducedSection s S) (hi : IsIrreducibleAnalyticSubset E S)
    (hz : L.intersectionNumber d L = 0)
    (hk : (canonicalLine E M).intersectionNumber d L < 0) :
    (canonicalLine E M).intersectionNumber d L = -2 ∧
      ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
          range f = S ∧ HasNormalDegree E f 0 := by
  have h := arithmeticGenus_adjunction d hr.dense_nonzero
  have hg := hr.arithmeticGenus_nonneg_of_irreducible d hi
  obtain ⟨f,hf,rfl⟩ := (hr.arithmeticGenus_eq_zero_iff_rational d hi).mp (by omega)
  have hn := hf.hasNormalDegree_selfIntersection d
  rw [← hr.selfIntersection_of_rational d hf,hz] at hn
  exact ⟨by omega,f,hf,rfl,hn⟩

/-- Every representative of this system contains a smooth rational
component of square zero. Its multiplicity need not be one. -/
theorem IsNefOnCurves.exists_rational_component (h : L.IsNefOnCurves d)
    (hm : IsMinimalSurface E M) (hz : L.intersectionNumber d L = 0)
    (hk : (canonicalLine E M).intersectionNumber d L < 0) (D : IsCompactDivisor s) :
    ∃ i : ↥(divisorComponents s),
      let A := (D.component i).reducedLine
      L.intersectionNumber d A = 0 ∧ A.intersectionNumber d A = 0 ∧
        (canonicalLine E M).intersectionNumber d A = -2 ∧
        ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
          range f = i.val ∧ HasNormalDegree E f 0 := by
  obtain ⟨i,hi⟩ := D.exists_component_of_negative hk
  have hr := (D.component i).isReduced_reducedSection
  have hc := hr.isNefOnCurves_of_canonical_neg hm i.property.1.1 hi
  obtain ⟨ho,hs⟩ := h.isotropic_component hz D i hc
  exact ⟨i,ho,hs,hr.rational_of_isotropic_of_canonical_neg i.property.1.1 hs hi⟩

end ComplexGeometry.LineCocycle
