module

import ComplexGeometry.Surface.Kodaira.Secondary.CurveMap
import ComplexGeometry.Surface.Elliptic.KodairaDimension.KodairaCriteria
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Classification.EllipticSurfaceClasses
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound

/-!
# Recognition of the secondary Kodaira case on an elliptic fibration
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

include f in
theorem secondary_iff_firstBettiNumber_and_order :
    IsSecondaryKodairaSurface E X ↔ firstBettiNumber X = 1 ∧ 0 < canonicalOrder E X := by
  let := f.compactComplexSurface.connected
  exact isSecondaryKodairaSurface_iff_of_curve_map f.holomorphic f.dimension f.surjective

include f in
theorem kodairaDimension_eq_zero_iff_canonicalOrder_pos (hm : IsRelativelyMinimal E p) :
    kodairaDimension E X = 0 ↔ 0 < canonicalOrder E X := by
  obtain ⟨_,_,_⟩ := f.base_properties
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  exact (kodairaDimension_eq_zero_iff_elliptic f.holomorphic e c hd hc hg hm).trans
    (isTorsion_canonicalLine_iff E X)

include f in
theorem secondary_iff (hm : IsRelativelyMinimal E p) :
    IsSecondaryKodairaSurface E X ↔ firstBettiNumber X = 1 ∧ kodairaDimension E X = 0 := by
  rw [f.secondary_iff_firstBettiNumber_and_order,
    f.kodairaDimension_eq_zero_iff_canonicalOrder_pos hm]

end ComplexGeometry.IsEllipticFibration
