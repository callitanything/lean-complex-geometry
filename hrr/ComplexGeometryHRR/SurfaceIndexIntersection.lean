module

public import ComplexGeometryHRR.SurfaceChartOrigin
public import ComplexGeometryHRR.ScaleIntegration
public import ComplexGeometryHRR.IndexIntersection
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas

@[expose] public section

/-! Compare the integral used in HRR with integer intersections on surfaces. -/

noncomputable section
open AtiyahSinger TopologicalSpace
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.Singular
open scoped ContDiff Manifold
namespace IndexInterop

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] (d : Module.finrank ℂ E = 2) (e : E ≃L[ℂ] (Fin 2 → ℂ))

theorem interleaved_surface_scale (a : singularCohomology ℚ X 4) :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) X
    compactManifoldCohomologyIntegral (interleavedOrientation b) a =
      (surfaceMultiplier : ℚ) * compactManifoldCohomologyIntegral
        (asOrientation (complexFundamentalOrientation X (r := 1) d)
          (real_dimension_of_complex (r := 1) d)) a := by
  let b := pure E X e
  let := DolbeaultRealAtlas.charted b
  let := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) X
  exact manifold_integral_scale _ _ _ (interleaved_local_surface d e) a

theorem interleaved_intersection (L : LineCocycle E X ι) (K : LineCocycle E X κ) :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) X
    compactManifoldCohomologyIntegral (interleavedOrientation b)
      (singularCohomologyRationalization X 4
        (singularCohomologyCup ℤ X 2 2 (indexChern L) (indexChern K))) =
      (surfaceMultiplier : ℚ) * (L.intersectionNumber d K : ℚ) := by
  exact (interleaved_surface_scale d e _).trans
    (congrArg ((surfaceMultiplier : ℚ) * ·) (index_intersection d e L K))

theorem interleaved_canonical_square (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) X
    let k := indexChern (canonicalLine E X)
    compactManifoldCohomologyIntegral (interleavedOrientation b)
      (singularCohomologyRationalization X 4 (singularCohomologyCup ℤ X 2 2 k k)) =
      (surfaceMultiplier : ℚ) * (canonicalSquare X d : ℚ) :=
  interleaved_intersection d e (canonicalLine E X) (canonicalLine E X)

end IndexInterop
