module

import ComplexGeometry.Surface.Elliptic.Classification.PositiveGenusSubmersion
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.EllipticBundle.Torus
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.Elliptic.LocalProduct.GenusOneBundle
import ComplexGeometry.Surface.Elliptic.LocalProduct.SubmersionCriterion
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples

/-!
# The Kodaira alternatives over a positive genus base
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hg : 0 < curveGenus B)

include f hm hg

theorem kodaira_eq_zero_iff_genus_one_submersion :
    kodairaDimension E X = 0 ↔
      curveGenus B = 1 ∧ ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  refine ⟨fun h ↦ f.genus_one_and_submersion_of_ne_one hm hg (by simp [h]),?_⟩
  rintro ⟨h,h'⟩
  have ht := f.hasEllipticBundle_of_genus_one hm h h'
  have := ht.connectedSpace
  exact ht.kodairaDimension_eq_zero f.dimension

theorem positive_genus_cases :
    kodairaDimension E X = 1 ∨
    (kodairaDimension E X = 0 ∧ curveGenus B = 1 ∧ structureEulerChar E X = 0 ∧
      (IsBiellipticSurface E X ∨ IsPrimaryKodairaSurface E X ∨ IsComplexTorus E X)) := by
  by_cases hk : kodairaDimension E X = 1
  · exact .inl hk
  obtain ⟨h,h'⟩ := f.genus_one_and_submersion_of_ne_one hm hg hk
  have ht := f.hasEllipticBundle_of_genus_one hm h h'
  exact .inr ⟨(f.kodaira_eq_zero_iff_genus_one_submersion hm hg).mpr ⟨h,h'⟩,h,
    f.euler_eq_zero_of_submersion hm h',ht.classification f.dimension⟩

theorem canonicalOrder_cases_of_pos_genus (hk : kodairaDimension E X ≠ 1) :
    canonicalOrder E X = 1 ∨ canonicalOrder E X = 2 ∨ canonicalOrder E X = 3 ∨
      canonicalOrder E X = 4 ∨ canonicalOrder E X = 6 := by
  have ht := f.hasEllipticBundle_of_ne_one hm hg hk
  have := ht.connectedSpace
  exact ht.canonicalOrder_cases f.dimension

end ComplexGeometry.IsEllipticFibration
