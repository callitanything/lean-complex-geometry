module

public import ComplexGeometryHRR.SurfaceCalibration
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Topology.EvenCohomologyPolynomials
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

@[expose] public section

/-! Equality of the two local generators and the resulting integrals in complex dimension two. -/

noncomputable section
open AtiyahSinger TopologicalSpace
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.Singular
open scoped ContDiff Manifold
namespace IndexInterop

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] (d : Module.finrank ℂ E = 2) (e : E ≃L[ℂ] (Fin 2 → ℂ))

omit [CompactSpace X] in
theorem surface_generator_eq (x : X) :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    (interleavedOrientation b).localGenerator x 1 =
      asGenerator (complexFundamentalOrientation X (r := 1) d)
        (real_dimension_of_complex (r := 1) d) x 1 := by
  simpa only [surfaceMultiplier_eq_one, one_smul] using interleaved_local_surface d e x

theorem surface_interleaved_integral_eq (a : singularCohomology ℚ X 4) :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) X
    compactManifoldCohomologyIntegral (interleavedOrientation b) a =
      compactManifoldCohomologyIntegral
        (asOrientation (complexFundamentalOrientation X (r := 1) d)
          (real_dimension_of_complex (r := 1) d)) a := by
  simpa only [surfaceMultiplier_eq_one, Int.cast_one, one_mul] using interleaved_surface_scale d e a

theorem surface_cup_eq_intersection (L : LineCocycle E X ι) (K : LineCocycle E X κ) :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) X
    compactManifoldCohomologyIntegral (interleavedOrientation b)
      (singularCohomologyEvenCup ℚ X 1 1
        (singularCohomologyRationalization X 2 (indexChern L))
        (singularCohomologyRationalization X 2 (indexChern K))) =
      (L.intersectionNumber d K : ℚ) := by
  simpa only [surfaceMultiplier_eq_one, Int.cast_one, one_mul] using even_intersection d e L K

end IndexInterop
