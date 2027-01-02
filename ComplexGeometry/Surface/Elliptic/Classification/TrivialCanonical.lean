module

import ComplexGeometry.Surface.Elliptic.Classification.GenusZeroK3
import ComplexGeometry.Surface.Elliptic.Classification.PositiveGenusCases
import ComplexGeometry.Surface.MinimalModel.Torsion
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Classification.EllipticSurfaceClasses
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.EllipticBundle.Order

/-!
# Elliptic fibrations with trivial canonical bundle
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
/-- Trivial canonical bundle already forces minimality. No restriction on
algebraic dimension is needed on this surface. -/
theorem cases_of_canonicalOrder_one (ho : canonicalOrder E X = 1) :
    (curveGenus B = 0 ∧ IsK3Surface E X) ∨
      (curveGenus B = 1 ∧ (IsPrimaryKodairaSurface E X ∨ IsComplexTorus E X)) := by
  obtain ⟨_,_,_⟩ := f.base_properties
  let := f.compactComplexSurface.connected
  have hm := (isMinimalSurface_of_canonicalOrder_pos f.dimension
    (show 0 < canonicalOrder E X by omega)).isRelativelyMinimal p
  by_cases hb : curveGenus B = 0
  · exact .inl ⟨hb,(f.k3_iff_of_genus_zero hm hb).mpr
      ((f.canonicalOrder_one_iff_of_genus_zero hm hb).mp ho)⟩
  have hk := kodairaDimension_eq_zero_of_torsion E X (show 0 < (1 : ℕ) by decide)
    (by simpa only [Nat.cast_one] using (canonicalOrder_eq_one_iff E X).mp ho)
  obtain ⟨_,hg,_,ht⟩ := (f.positive_genus_cases hm (Nat.pos_of_ne_zero hb)).resolve_left
    (by simp [hk])
  exact .inr ⟨hg,ht.resolve_left fun h ↦ by have := h.canonicalOrder_cases; omega⟩

end ComplexGeometry.IsEllipticFibration
