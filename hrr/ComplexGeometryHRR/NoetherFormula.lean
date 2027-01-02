module

public import ComplexGeometryHRR.SurfaceCalibration
public import ComplexGeometry.Topology.Betti.Euler
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

public section

/-! Noether's equality for compact Hausdorff complex surfaces. -/

noncomputable section

open ComplexGeometry Module IsManifold TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]

namespace ComplexGeometry

omit [FiniteDimensional ℂ E] in
/-- Noether's formula on a compact Hausdorff complex surface, in the integral normalization of
the surface intersection pairing. Connectedness is not required. The model and manifold lie in
`Type`, matching the current canonical-square construction. -/
theorem noether_formula (d : finrank ℂ E = 2) :
    canonicalSquare X d + topologicalEulerChar X = 12 * structureEulerChar E X := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ d
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
  rw [topologicalEulerChar_eq_eulerChar]
  have h := IndexInterop.canonical_intersection_scaled X d
  change 12 * structureEulerChar E X - eulerChar X =
    IndexInterop.surfaceMultiplier * canonicalSquare X d at h
  rw [IndexInterop.surfaceMultiplier_eq_one, one_mul] at h
  exact (sub_eq_iff_eq_add.mp h).symm

end ComplexGeometry
