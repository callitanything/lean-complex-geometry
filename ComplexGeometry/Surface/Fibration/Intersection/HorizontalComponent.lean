module

import ComplexGeometry.Fibration.Curve.CurveSurjection
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-!
# A nonzero fiber intersection gives a horizontal component
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι : Type*} {L : LineCocycle E M ι} {s : L.sections} (D : IsCompactDivisor s)
  (d : finrank ℂ E = 2)

theorem IsCompactDivisor.exists_horizontal_component
    (h : ((line (point b)).pullback hp).intersectionNumber d L ≠ 0) :
    ∃ i : ↥(divisorComponents s), Surjective (p ∘ (D.normalization i d).map) := by
  by_contra! hn
  apply h
  let := D.finite.fintype
  rw [← D.degree_eq_intersectionNumber, D.degree_eq_sum_component]
  refine Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ ?_
  let Y := D.normalization i d
  let y := Classical.arbitrary Y.Source
  apply (D.componentDivisor i).degree_pullback_of_constant hp (p (Y.map y)) _ d
  intro x hx
  have hx' := ((D.component i).isReduced_reducedSection.eq_zero_iff x).mp hx
  rw [← Y.isNormalization.range_eq] at hx'
  obtain ⟨z,rfl⟩ := hx'
  by_contra he
  let hf := hp.comp Y.holomorphic
  exact hn i (surjective_of_proper_nonconstant_to_curve hf hf.continuous.isProperMap ⟨z,y,he⟩)

end ComplexGeometry.LineCocycle
