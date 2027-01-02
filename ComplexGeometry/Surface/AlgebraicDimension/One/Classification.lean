module

import ComplexGeometry.Surface.Elliptic.Classification.GenusZero
import ComplexGeometry.Surface.AlgebraicDimension.One.PositiveBaseGenus
import ComplexGeometry.Surface.AlgebraicDimension.One.Fibration
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.Classification.EllipticSurfaceClasses

/-!
# Minimal surfaces of algebraic dimension one
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]

theorem IsEllipticFibration.classification_of_algebraicDimension_le_one
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] {p : X → B} (f : IsEllipticFibration E p)
    (hm : IsRelativelyMinimal E p) (ha : algebraicDimension E X ≤ 1) :
    IsProperlyEllipticSurface E X ∨ IsClassVII E X ∨
      (kodairaDimension E X = 0 ∧
        ((IsK3Surface E X ∧ firstBettiNumber X = 0 ∧ canonicalOrder E X = 1) ∨
          (IsSecondaryKodairaSurface E X ∧ firstBettiNumber X = 1 ∧
            (canonicalOrder E X = 2 ∨ canonicalOrder E X = 3 ∨
              canonicalOrder E X = 4 ∨ canonicalOrder E X = 6)) ∨
          (IsPrimaryKodairaSurface E X ∧ firstBettiNumber X = 3 ∧ canonicalOrder E X = 1) ∨
          (IsComplexTorus E X ∧ firstBettiNumber X = 4 ∧ canonicalOrder E X = 1))) := by
  by_cases hb : curveGenus B = 0
  · rcases f.classification_of_genus_zero hb ha hm with h|h|⟨hk,h|h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨hk,.inl h⟩)
    · exact .inr (.inr ⟨hk,.inr (.inl h)⟩)
  rcases f.classification_of_pos_genus hm (Nat.pos_of_ne_zero hb) ha with h|⟨hk,_,_,ho,h⟩
  · exact .inl (f.properlyElliptic_iff.mpr h)
  refine .inr (.inr ⟨hk,.inr (.inr ?_)⟩)
  exact h.imp (fun hy ↦ ⟨hy.1,hy.2,ho⟩) (fun hy ↦ ⟨hy.1,hy.2,ho⟩)

/-- The six alternatives in BHPV VI §5 for a minimal compact complex
surface of algebraic dimension one. The Kodaira dimension zero cases
include their first Betti numbers and canonical orders. -/
theorem IsMinimalSurface.classification_of_algebraicDimension_one
    (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 1) :
    IsProperlyEllipticSurface E X ∨ IsClassVII E X ∨
      (kodairaDimension E X = 0 ∧
        ((IsK3Surface E X ∧ firstBettiNumber X = 0 ∧ canonicalOrder E X = 1) ∨
          (IsSecondaryKodairaSurface E X ∧ firstBettiNumber X = 1 ∧
            (canonicalOrder E X = 2 ∨ canonicalOrder E X = 3 ∨
              canonicalOrder E X = 4 ∨ canonicalOrder E X = 6)) ∨
          (IsPrimaryKodairaSurface E X ∧ firstBettiNumber X = 3 ∧ canonicalOrder E X = 1) ∨
          (IsComplexTorus E X ∧ firstBettiNumber X = 4 ∧ canonicalOrder E X = 1))) := by
  obtain ⟨B,t,c,m,hT,hK,hC,hn,p,f⟩ :=
    exists_ellipticFibration_of_algebraicDimension_one hm.dimension ha
  exact f.classification_of_algebraicDimension_le_one (hm.isRelativelyMinimal p) ha.le

end ComplexGeometry
