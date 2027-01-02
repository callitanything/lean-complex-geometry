module

import ComplexGeometry.Surface.Normalization.Genus
import ComplexGeometry.Curve.Degree.NonpositiveDegree
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.Normalization.CompactNormalization

/-!
# The fiber intersects every horizontal component positively
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ) ∞ C] [T2Space C] [ConnectedSpace C]
  {p : X → C} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : C)
  {S : Set X} {ι : Type} {R : LineCocycle E X ι} {s : R.sections}

omit [ConnectedSpace X] [ConnectedSpace C] in
omit [T2Space C] in
theorem IsReducedSection.intersection_pos_of_horizontal (d : finrank ℂ E = 2)
    (hr : R.IsReducedSection s S) (Y : CompactNormalization E S) (hs : Surjective (p ∘ Y.map)) :
    0 < ((line (point b)).pullback hp).intersectionNumber d R := by
  rw [Y.isNormalization.intersectionNumber_eq_degree d hr, pullback_comp]
  let f := hp.comp Y.holomorphic
  have ht : (line (point b)).pullbackSections f (canonicalSection (point b) (point_nonneg b)) ≠ 0 :=
    fun he ↦ (isPointSection b).ne_zero ((line (point b)).pullbackSections_injective f hs
      (he.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := hs b
  apply lt_of_le_of_ne (degree_nonneg_of_section ht)
  intro he
  apply nowhere_zero_of_degree_zero he.symm ht y
  rw [pullbackSections_apply, hy]
  exact (isPointSection b).at_point

end ComplexGeometry.LineCocycle
