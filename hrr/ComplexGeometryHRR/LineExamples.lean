module

public import ComplexGeometryHRR.CurveConvention
public import ComplexGeometryHRR.IndexIntersection
public import ComplexGeometry.Curve.Sphere.LineBundle.Picard
public import ComplexGeometry.Surface.ProjectivePlane.HyperplaneSquare
public import ComplexGeometry.Surface.Blowup.Numerical.Intersection
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Analysis.Dolbeault.RealAtlas
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ComplexGeometry.Surface.Blowup.Canonical.ExceptionalCurve
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.ProjectivePlane.Hyperplane
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass

@[expose] public section

open AtiyahSinger Module ComplexGeometry ComplexGeometry.Singular
open ComplexGeometry.ANNSComparison
open scoped Manifold ContDiff
noncomputable section
namespace IndexInterop

open scoped RiemannSphere in
theorem line_example :
    let b := pure ℂ RiemannSphere toCoordinates
    letI := DolbeaultRealAtlas.charted b
    letI := ChartedSpace.secondCountable_of_sigmaCompact
      (DolbeaultRealAtlas.RealModel 1) RiemannSphere
    compactManifoldCohomologyIntegral
      (asOrientation (-(TauCeti.complexHomologicalOrientation RiemannSphere))
        Complex.finrank_real_complex)
      (singularCohomologyRationalization RiemannSphere 2
        (indexChern RiemannSphere.hyperplane)) = 1 :=
  (integral_line_degree RiemannSphere.hyperplane).trans (by rw [RiemannSphere.degree_hyperplane]; norm_num)

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X]

def surfaceIntegral (d : finrank ℂ E = 2) (L : LineCocycle E X ι)
    (K : LineCocycle E X κ) : ℚ :=
  let e : E ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let b := pure E X e
  letI := DolbeaultRealAtlas.charted b
  letI := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 2) X
  compactManifoldCohomologyIntegral
    (asOrientation (complexFundamentalOrientation X (r := 1) d)
      (real_dimension_of_complex (r := 1) d))
    (singularCohomologyRationalization X 4
      (singularCohomologyCup ℤ X 2 2 (indexChern L) (indexChern K)))

theorem surface_integral_eq (d : finrank ℂ E = 2) (L : LineCocycle E X ι)
    (K : LineCocycle E X κ) : surfaceIntegral d L K = (L.intersectionNumber d K : ℚ) :=
  index_intersection d (ContinuousLinearEquiv.ofFinrankEq (by simp [d])) L K

open scoped ProjectivePlane in
theorem plane_example [ConnectedSpace X] (d : finrank ℂ E = 2)
    (f : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) :
    let H := ProjectivePlane.hyperplane.pullback f.contMDiff
    surfaceIntegral d H H = 1 := by
  dsimp only
  rw [surface_integral_eq, ProjectivePlane.hyperplane_square]
  norm_num

open PointBlowup in
theorem blowup_example (e : E ≃L[ℂ] ℂ × ℂ) (a : X) :
    surfaceIntegral (finrank_eq_two e) (exceptionalLine e a) (exceptionalLine e a) = -1 := by
  rw [surface_integral_eq, intersectionNumber_exceptional_self]
  norm_num

end IndexInterop
end
