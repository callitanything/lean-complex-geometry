module

import ComplexGeometry.Surface.Elliptic.Classification.GenusZeroAlternatives
import ComplexGeometry.Surface.Kodaira.Secondary.Elliptic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality

/-!
# The four cases over a rational curve in algebraic dimension one
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hb : curveGenus B = 0)
  (ha : algebraicDimension E X ≤ 1)

include f hb ha

theorem classification_of_genus_zero (hm : IsRelativelyMinimal E p) :
    IsProperlyEllipticSurface E X ∨ IsClassVII E X ∨
      (kodairaDimension E X = 0 ∧
        ((IsK3Surface E X ∧ firstBettiNumber X = 0 ∧ canonicalOrder E X = 1) ∨
          (IsSecondaryKodairaSurface E X ∧ firstBettiNumber X = 1 ∧
            (canonicalOrder E X = 2 ∨ canonicalOrder E X = 3 ∨
              canonicalOrder E X = 4 ∨ canonicalOrder E X = 6)))) := by
  rcases f.alternatives_of_genus_zero hb ha hm with h|h|h|⟨h₁,hk,_,ho⟩
  · exact .inl h
  · have hu := h.2.1
    have hk := (f.kodairaDimension_eq_zero_iff_canonicalOrder_pos hm).mpr (by omega)
    exact .inr (.inr ⟨hk,.inl ⟨h,h.firstBettiNumber_eq_zero,hu⟩⟩)
  · exact .inr (.inl h)
  exact .inr (.inr ⟨hk,.inr ⟨(f.secondary_iff hm).mpr ⟨h₁,hk⟩,h₁,ho⟩⟩)

end ComplexGeometry.IsEllipticFibration
