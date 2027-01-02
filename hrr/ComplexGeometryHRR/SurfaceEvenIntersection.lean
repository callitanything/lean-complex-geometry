module

public import ComplexGeometryHRR.SurfaceIndexIntersection
public import AtiyahSinger.Topology.CohomologyRationalizationPolynomials
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Topology.CompactManifoldPairing
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

@[expose] public section

/-! Read the comparison in the grading used by characteristic classes. -/

noncomputable section
open AtiyahSinger TopologicalSpace
open ComplexGeometry ComplexGeometry.ANNSComparison
open scoped ContDiff Manifold
namespace IndexInterop

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] (d : Module.finrank ℂ E = 2) (e : E ≃L[ℂ] (Fin 2 → ℂ))

theorem even_intersection (L : LineCocycle E X ι) (K : LineCocycle E X κ) :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) X
    compactManifoldCohomologyIntegral (interleavedOrientation b)
      (singularCohomologyEvenCup ℚ X 1 1
        (singularCohomologyRationalization X 2 (indexChern L))
        (singularCohomologyRationalization X 2 (indexChern K))) =
      (surfaceMultiplier : ℚ) * (L.intersectionNumber d K : ℚ) := by
  let b := pure E X e
  let := DolbeaultRealAtlas.charted b
  let := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) X
  exact (congrArg (compactManifoldCohomologyIntegral (interleavedOrientation b))
    (singularCohomologyRationalization_evenCup X 1 1 (indexChern L) (indexChern K)).symm).trans
    (interleaved_intersection d e L K)

theorem even_canonical_square (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) X
    let k := singularCohomologyRationalization X 2 (indexChern (canonicalLine E X))
    compactManifoldCohomologyIntegral (interleavedOrientation b)
      (singularCohomologyEvenCup ℚ X 1 1 k k) =
      (surfaceMultiplier : ℚ) * (canonicalSquare X d : ℚ) :=
  even_intersection d e (canonicalLine E X) (canonicalLine E X)

end IndexInterop
