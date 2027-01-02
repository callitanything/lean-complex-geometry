module

import ComplexGeometry.Surface.Intersection.Adjoint.RationalComponent
import ComplexGeometry.Surface.Elliptic.Component.GenusOneComponents
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Intersection.Adjoint.Component

/-!
# A relatively minimal connected fiber of negative canonical degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (b : B)
  (hc : IsConnected (p ⁻¹' {b})) (d : finrank ℂ E = 2)
  (D : IsCompactDivisor (fiberDivisorSection hp b))
  (hm : IsRelativelyMinimal E p)

include hc hm D in
omit [T2Space B] in
/-- The support is an embedded projective line. The argument uses
relative minimality only along this fiber. -/
theorem exists_rational_support_of_negative_fiber
    (hn : (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) < 0) :
    ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
      range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0 := by
  let := D.finite.fintype
  obtain ⟨i,hi⟩ := D.exists_component_of_negative hn
  have hr := (D.component i).isReduced_reducedSection
  have hs : Subsingleton ↥(divisorComponents (fiberDivisorSection hp b)) := by
    cases subsingleton_or_nontrivial ↥(divisorComponents (fiberDivisorSection hp b)) with
    | inl h => exact h
    | inr h =>
      have ht := D.fiber_diagonal_neg hp b d hc i
      rw [D.componentMatrix_apply,IsCompactDivisor.degree_eq_intersectionNumber] at ht
      exact (hi.not_ge (hr.canonical_nonneg_of_vertical d i.property.1.1 ht hm (b := b)
        fun x hx ↦ (fiberDivisorSection_zero_iff hp b x).mp
          (IsCompactDivisor.component_zero i hx))).elim
  have hz := D.fiber_diagonal_eq_zero hp b d i
  rw [D.componentMatrix_apply,IsCompactDivisor.degree_eq_intersectionNumber] at hz
  obtain ⟨_,f,hf,he,hN⟩ := hr.rational_of_isotropic_of_canonical_neg i.property.1.1 hz hi
  refine ⟨f,hf,he.trans ?_,hN⟩
  ext x
  refine ⟨fun hx ↦ (fiberDivisorSection_zero_iff hp b x).mp (IsCompactDivisor.component_zero i hx),?_⟩
  intro hx
  obtain ⟨j,hj⟩ := D.exists_component ((fiberDivisorSection_zero_iff hp b x).mpr hx)
  rwa [hs.elim i j]

end ComplexGeometry
