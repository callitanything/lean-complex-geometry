module

public import ComplexGeometryHRR.SurfaceCalibration

@[expose] public section

/-! Noether's equality for compact Hausdorff complex surfaces. -/

noncomputable section

open ComplexGeometry Module IsManifold TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]

namespace ComplexGeometry

/-- Noether's formula, in the integral normalization of the surface intersection pairing. -/
theorem noether_formula (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    canonicalSquare X d + eulerChar X = 12 * structureEulerChar E X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
  have h := IndexInterop.canonical_intersection_scaled X d
  change 12 * structureEulerChar E X - eulerChar X =
    IndexInterop.surfaceMultiplier * canonicalSquare X d at h
  rw [IndexInterop.surfaceMultiplier_eq_one, one_mul] at h
  exact (sub_eq_iff_eq_add.mp h).symm

end ComplexGeometry
