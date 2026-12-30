module

public import ComplexGeometryHRR.SurfaceFirstSquare
public import ComplexGeometryHRR.TangentTwistSquare

@[expose] public section

/-! Compute the intersection number of a line twisting the tangent class to the dual. -/

noncomputable section
namespace IndexInterop

open ComplexGeometry ComplexGeometry.ANNSComparison
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open TopologicalSpace IsManifold TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]

theorem tangent_twist_intersection {ι : Type*} (K : LineCocycle E X ι)
    (e : E ≃L[ℂ] (Fin 2 → ℂ))
    (ht : let b := pure E X e
          coefficient_class (Tangent.bundle b).data * cocycleKClass K =
            coefficient_class (Tangent.cotangent b).data) (d : Module.finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    12 * structureEulerChar E X - TauCeti.eulerChar X =
      surfaceMultiplier * K.intersectionNumber d K := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
  have h := (surface_euler_difference E X e).trans (tangent_twist_square E X e K ht d)
  exact_mod_cast h

end IndexInterop
