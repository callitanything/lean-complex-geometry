module

import ComplexGeometry.Surface.EllipticBundle.LowDimensionBundle
import ComplexGeometry.Torus.FirstBetti
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.Elliptic.Classification.PositiveGenusSubmersion
import ComplexGeometry.Surface.Elliptic.LocalProduct.SubmersionCriterion
import ComplexGeometry.Surface.EllipticBundle.Order

/-!
# The positive genus branch in algebraic dimension one
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hg : 0 < curveGenus B)
  (ha : algebraicDimension E X ≤ 1)

include f hm hg ha

theorem primary_or_torus_of_pos_genus (hk : kodairaDimension E X ≠ 1) :
    IsPrimaryKodairaSurface E X ∨ IsComplexTorus E X :=
  (f.hasEllipticBundle_of_ne_one hm hg hk).primary_or_torus_of_algebraicDimension_le_one
    f.dimension ha

/-- The two alternatives in Kodaira dimension zero have different first
Betti numbers. The remaining case is the properly elliptic one. -/
theorem classification_of_pos_genus :
    kodairaDimension E X = 1 ∨
      (kodairaDimension E X = 0 ∧ curveGenus B = 1 ∧ structureEulerChar E X = 0 ∧
        canonicalOrder E X = 1 ∧
        ((IsPrimaryKodairaSurface E X ∧ firstBettiNumber X = 3) ∨
          (IsComplexTorus E X ∧ firstBettiNumber X = 4))) := by
  by_cases hk : kodairaDimension E X = 1
  · exact .inl hk
  have ht := f.hasEllipticBundle_of_ne_one hm hg hk
  obtain ⟨h,h'⟩ := f.genus_one_and_submersion_of_ne_one hm hg hk
  refine .inr ⟨ht.kodairaDimension_eq_zero f.dimension,h,f.euler_eq_zero_of_submersion hm h',
    ht.canonicalOrder_of_algebraicDimension_le_one f.dimension ha,?_⟩
  rcases f.primary_or_torus_of_pos_genus hm hg ha hk with hK|hT
  · exact .inl ⟨hK,hK.2.1⟩
  exact .inr ⟨hT,hT.firstBettiNumber_surface f.dimension⟩

end ComplexGeometry.IsEllipticFibration
