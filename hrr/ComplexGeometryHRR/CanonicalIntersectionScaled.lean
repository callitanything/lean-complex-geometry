module

public import ComplexGeometryHRR.TangentTwistIntersection
public import ComplexGeometryHRR.SurfaceDetKClass
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.Cohomology.Scalar.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import TauCeti.Geometry.Manifold.Morse.CWModel

@[expose] public section

/-! The canonical line in the integral intersection pairing. -/

noncomputable section

open ComplexGeometry Module IsManifold TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]

namespace IndexInterop

theorem canonical_intersection_scaled (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    12 * structureEulerChar E X - eulerChar X =
      surfaceMultiplier * canonicalSquare X d := by
  let e : E ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  exact tangent_twist_intersection E X (canonicalLine E X) e (surface_cotangent_kclass E X e) d

end IndexInterop
