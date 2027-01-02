module

import ComplexGeometry.Sheaf.Duality.PairingCoordinates
import ComplexGeometry.Sheaf.Duality.LineBundle
public import ComplexGeometry.LineBundle.Cohomology.SerreDuality

/-!
# Coordinate changes for line-bundle duality

For a compact Hausdorff complex manifold, these formulas compare the older line-bundle
Serre duality in two linear coordinates, with the canonical-line input held fixed.
The model may be in any universe. The manifold is in `Type` for sheaf cohomology.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison HolomorphicModule
open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.SerreDuality

set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ} (e e' : E ≃L[ℂ] (Fin n → ℂ))
  {ι : Type*} (L : LineCocycle E M ι)

/-- With the canonical-valued cohomology class fixed, the older line-bundle duality
changes by the determinant of the coordinate change. -/
theorem serreCohomologyEquiv_line_change {q l : ℕ} (h : q + l = n) (x : L.cohomology q)
    (y : (L.homLine (canonicalLine E M)).cohomology l) :
    LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap *
      L.serreCohomologyEquiv e' h x y = L.serreCohomologyEquiv e h x y := by
  let J := moduleCohomologyEquiv l (dualLineIso E M L)
  obtain ⟨z, rfl⟩ := J.surjective y
  rw [← serreDualityEquiv_line, ← serreDualityEquiv_line]
  exact serreDualityEquiv_change E M e e' L.moduleSheaf L.hasLocalFrames h x z

/-- With the canonical-valued global section fixed, top-cohomology duality changes
by the same determinant. -/
theorem topCohomologyEquiv_line_change (x : L.cohomology n)
    (s : (L.homLine (canonicalLine E M)).sections) :
    LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap *
      L.topCohomologyEquiv e' x s = L.topCohomologyEquiv e x s := by
  exact serreCohomologyEquiv_line_change E M e e' L (Nat.add_zero n) x
    ((L.homLine (canonicalLine E M)).cohomologyZero.symm s)

end ComplexGeometry.SerreDuality
