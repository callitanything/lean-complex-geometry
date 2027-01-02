module

import ComplexGeometry.Surface.Fibration.Intersection.PullbackDegreeTest
import ComplexGeometry.Surface.MinimalModel.CanonicalTest
import ComplexGeometry.Surface.Elliptic.Classification.PositiveGenusCases
import ComplexGeometry.Surface.Elliptic.Canonical.PowerPullback
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Curve.RiemannRoch.SectionBounds
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.LineBundle.Projection.ProjectionDimension
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees

/-!
# The converse canonical curve test for elliptic surfaces of algebraic dimension two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] {p : M → B} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E M = 2)

include f ha

/-- Over a genus zero base a negative degree would be detected on the
total surface. Positive genus is covered by the classification of
relatively minimal elliptic fibrations. -/
theorem IsEllipticFibration.kodairaDimension_ne_bot_of_nef
    (h : (canonicalLine E M).IsNefOnCurves f.dimension) : kodairaDimension E M ≠ ⊥ := by
  have hm := (isMinimalSurface_of_canonical_isNefOnCurves h).isRelativelyMinimal p
  rcases (curveGenus B).eq_zero_or_pos with hB | hB
  · obtain ⟨_,_,_⟩ := f.base_properties
    obtain ⟨n,ι,A,hn,⟨e⟩⟩ := f.exists_canonical_power_pullback hm
    have hd := degree_nonneg_of_nef_pullback f.holomorphic f.surjective ha
      ((h.power n).of_iso e)
    have hi := A.finrank_le_pullback f.holomorphic f.surjective
    rw [e.finrank_eq, A.finrank_of_genus_zero hB] at hi
    have := nontrivial_of_finrank_pos
      (show 0 < finrank ℂ ((canonicalLine E M).power n).sections by omega)
    exact kodairaDimension_ne_bot_iff_exists_section.mpr ⟨n,hn,exists_ne 0⟩
  rcases f.positive_genus_cases hm hB with hk | ⟨hk,_⟩ <;> simp [hk]

omit f in
theorem IsEllipticSurface.kodairaDimension_ne_bot_of_nef
    (hX : IsEllipticSurface E M)
    (h : (canonicalLine E M).IsNefOnCurves hX.1.dimension) : kodairaDimension E M ≠ ⊥ := by
  obtain ⟨B,_,_,_,_,_,_,_,p,f⟩ := hX.2
  exact f.kodairaDimension_ne_bot_of_nef ha h

omit f in
theorem IsEllipticSurface.canonical_isNefOnCurves_iff
    (hX : IsEllipticSurface E M) :
    (canonicalLine E M).IsNefOnCurves hX.1.dimension ↔
      IsMinimalSurface E M ∧ kodairaDimension E M ≠ ⊥ :=
  ⟨fun h ↦ ⟨isMinimalSurface_of_canonical_isNefOnCurves h,
      hX.kodairaDimension_ne_bot_of_nef ha h⟩, fun ⟨hm,hk⟩ ↦ hm.canonical_isNefOnCurves hk⟩

end ComplexGeometry
