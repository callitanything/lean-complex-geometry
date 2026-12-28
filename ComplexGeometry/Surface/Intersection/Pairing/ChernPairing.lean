module

public import ComplexGeometry.Surface.Intersection.Pairing.SurfacePairing
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# Poincaré duals of first Chern classes in the integral homology pairing
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open ANNS.AlgebraicTopology Module Singular TauCeti

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  (d : finrank ℂ E = 2)

variable (X) in
/-- Duality in the coefficient convention of the continuous exponential sequence. -/
def surfaceIntegralDuality : SingularCohomology X ℤ 2 ≃ₗ[ℤ] IntegralHomology X 2 :=
  (integralCohomologyEquiv X 2).symm.trans
    ((integralEvaluationEquiv X 2).trans (surfaceDuality X d))

theorem LineCocycle.intersectionNumber_eq_surfacePairing [ConnectedSpace X]
    {ι κ : Type*} (L : LineCocycle E X ι) (K : LineCocycle E X κ) :
    L.intersectionNumber d K =
      surfacePairing X d (surfaceIntegralDuality X d L.firstChern)
        (surfaceIntegralDuality X d K.firstChern) := by
  rw [L.intersectionNumber_eq_chern]
  change _ = surfaceIntersectionForm X d
    ((surfaceDuality X d).symm (surfaceDuality X d (integralEvaluationEquiv X 2 L.firstChernLift)))
    ((surfaceDuality X d).symm (surfaceDuality X d (integralEvaluationEquiv X 2 K.firstChernLift)))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

end ComplexGeometry
