module

public import ComplexGeometryHRR.SurfaceIntegration
public import ComplexGeometryHRR.CocycleChern
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Analysis.Dolbeault.RealAtlas
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

@[expose] public section

noncomputable section
open AtiyahSinger TopologicalSpace
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.Singular
open scoped ContDiff Manifold
namespace IndexInterop

variable {E M : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem signed_cup (a b : singularCohomology ℤ M 2) :
    singularCohomologyCup ℤ M 2 2 (lineSign • a) (lineSign • b) =
      singularCohomologyCup ℤ M 2 2 a b := by
  rcases Int.isUnit_iff.mp line_sign_unit with h | h <;> simp [h]

theorem index_pair (L : LineCocycle E M ι) (K : LineCocycle E M κ) :
    singularCohomologyCup ℤ M 2 2 (indexChern L) (indexChern K) =
      singularCohomologyCup ℤ M 2 2 L.eulerClass K.eulerClass := by
  rw [cocycle_euler, cocycle_euler]
  exact signed_cup (M := M) L.eulerClass K.eulerClass

variable [FiniteDimensional ℂ E] [T2Space M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [CompactSpace M] (hd : Module.finrank ℂ E = 2)

theorem index_intersection (e : E ≃L[ℂ] (Fin 2 → ℂ))
    (L : LineCocycle E M ι) (K : LineCocycle E M κ) :
    let b := pure E M e
    letI := DolbeaultRealAtlas.charted b
    letI := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) M
    compactManifoldCohomologyIntegral
      (asOrientation (complexFundamentalOrientation M (r := 1) hd)
        (real_dimension_of_complex (r := 1) hd))
      (singularCohomologyRationalization M 4
        (singularCohomologyCup ℤ M 2 2 (indexChern L) (indexChern K))) =
      (L.intersectionNumber hd K : ℚ) := by
  dsimp only
  rw [index_pair]
  exact integral_intersection hd e L K

end IndexInterop
end
