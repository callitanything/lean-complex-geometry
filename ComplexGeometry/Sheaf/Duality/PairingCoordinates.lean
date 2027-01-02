module

import ComplexGeometry.Sheaf.Duality.Cup
import ComplexGeometry.Sheaf.Duality.CanonicalTraceCoordinates
public import ComplexGeometry.Sheaf.Duality.Pairing

/-!
# Coordinate changes for the Serre pairing

For fixed canonical-line coefficients, changing model coordinates multiplies the
pairing by the determinant. The manifold is compact and Hausdorff, and the module has
local frames of fixed finite rank. The pairing uses the order in Demailly VI (7.3)
and Huybrechts §4.1. The duality equivalence has the direction in Huybrechts 4.1.16.
The model may lie in any universe.
The manifold lies in `Type` as required by the sheaf cohomology construction.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison HolomorphicModule
open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.SerreDuality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ} (e e' : E ≃L[ℂ] (Fin n → ℂ))
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) {r : ℕ} (hf : HasLocalFrames N r)

/-- For a fixed class with canonical-line coefficients, changing the coordinates
multiplies the Serre pairing by the determinant of the coordinate change. -/
theorem serrePairing_change {q l : ℕ} (h : q + l = n) (x : moduleCohomology N q)
    (y : moduleCohomology (dualCoefficients E M N) l) :
    LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap *
      serrePairing E M e' N hf h x y = serrePairing E M e N hf h x y := by
  let := hf.isTensorExact
  rw [serrePairing_eq_cup, serrePairing_eq_cup]
  exact canonicalTrace_change E M e e' _

/-- The coordinate change has the same determinant factor for the original
Serre duality equivalence. -/
theorem serreDualityEquiv_change {q l : ℕ} (h : q + l = n) (x : moduleCohomology N q)
    (y : moduleCohomology (dualCoefficients E M N) l) :
    LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap *
      serreDualityEquiv E M e' N hf h x y = serreDualityEquiv E M e N hf h x y := by
  have hp := serrePairing_change E M e e' N hf h x y
  rw [serrePairing_apply, serrePairing_apply] at hp
  have hn : (-1 : ℂ) ^ q ≠ 0 := pow_ne_zero q (neg_ne_zero.mpr one_ne_zero)
  apply mul_left_cancel₀ hn
  calc
    (-1 : ℂ) ^ q * (_ * _) = _ * ((-1 : ℂ) ^ q * _) := by ring
    _ = (-1 : ℂ) ^ q * _ := hp

/-- The pairing does not depend on the choice or rank of local frames. -/
theorem serrePairing_eq_of_frames {r' : ℕ} (hf' : HasLocalFrames N r') {q l : ℕ}
    (h : q + l = n) (x : moduleCohomology N q)
    (y : moduleCohomology (dualCoefficients E M N) l) :
    serrePairing E M e N hf h x y = serrePairing E M e N hf' h x y := by
  let := hf.isTensorExact
  rw [serrePairing_eq_cup, serrePairing_eq_cup]

end ComplexGeometry.SerreDuality
