module

public import ComplexGeometryHRR.CohomologyPairingComparison
public import ComplexGeometryHRR.CompactIntegration
public import ComplexGeometry.Analysis.Dolbeault.RealAtlas
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Index
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

@[expose] public section

open AtiyahSinger TopologicalSpace
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.Singular
open scoped ContDiff Manifold

namespace IndexInterop

variable {E M : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] (hd : Module.finrank ℂ E = 2)

/-- The integral of the degree-four cup product equals the oriented line intersection pairing. -/
theorem integral_intersection (e : E ≃L[ℂ] (Fin 2 → ℂ))
    (L : LineCocycle E M ι) (K : LineCocycle E M κ) :
    let b := pure E M e
    letI := DolbeaultRealAtlas.charted b
    letI := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) M
    compactManifoldCohomologyIntegral
      (asOrientation (complexFundamentalOrientation M (r := 1) hd)
        (real_dimension_of_complex (r := 1) hd))
      (singularCohomologyRationalization M 4
        (singularCohomologyCup ℤ M 2 2 L.eulerClass K.eulerClass)) =
      (L.intersectionNumber hd K : ℚ) := by
  let b := pure E M e
  let := DolbeaultRealAtlas.charted b
  let := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) M
  exact (integral_int (complexFundamentalOrientation M (r := 1) hd)
    (real_dimension_of_complex (r := 1) hd)
    (singularCohomologyCup ℤ M 2 2 L.eulerClass K.eulerClass)).trans
      (congrArg (fun z : ℤ ↦ (z : ℚ)) (IndexInterop.CupComparison.surface_cup_intersection hd L K))

end IndexInterop
