module

public import ComplexGeometryHRR.SurfaceIntegration
public import ComplexGeometryHRR.LineConvention
public import ComplexGeometry.Curve.Euler.CurveEulerDegree
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Analysis.Dolbeault.RealAtlas
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass

@[expose] public section

noncomputable section
open CategoryTheory AtiyahSinger TauCeti
open ComplexGeometry ComplexGeometry.Singular ComplexGeometry.ANNSComparison
open scoped Manifold ContDiff
namespace IndexInterop

theorem reverse_cycle {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
    [CompactSpace M] (o : TauCeti.HomologicalOrientation M E n) (hn : Module.finrank ℝ E = n) :
    (-o).fundamentalClass hn = -o.fundamentalClass hn := by
  refine singularHomology_ext_of_singularHomologyToLocalHomology integerCoefficients.{0}
    hn (D := Set.univ) (fun y ↦ ⟨y, Set.mem_univ _, Joined.refl y⟩) ?_
  intro x _
  rw [map_neg, o.singularHomologyToLocalHomology_fundamentalClass,
    (-o).singularHomologyToLocalHomology_fundamentalClass]
  rfl

theorem normalize_pair (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] (n : ℕ)
    (a : singularCohomology R M n) (z : singularHomology R M n) :
    pairing R n (-a) (-z) = pairing R n a z := by
  unfold pairing
  erw [map_neg, map_neg, ModuleCat.hom_neg, LinearMap.neg_apply, neg_neg]

variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]

theorem integral_line_degree (L : LineCocycle ℂ B ι) :
    let b := pure ℂ B toCoordinates
    letI := DolbeaultRealAtlas.charted b
    letI := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 1) B
    compactManifoldCohomologyIntegral
      (asOrientation (-(complexHomologicalOrientation B)) Complex.finrank_real_complex)
      (singularCohomologyRationalization B 2 (indexChern L)) = (L.degree : ℚ) := by
  let b := pure ℂ B toCoordinates
  let := DolbeaultRealAtlas.charted b
  let := ChartedSpace.secondCountable_of_sigmaCompact (DolbeaultRealAtlas.RealModel 1) B
  let o := complexHomologicalOrientation B
  refine (integral_int (-o) Complex.finrank_real_complex (indexChern L)).trans ?_
  apply congrArg (fun k : ℤ ↦ (k : ℚ))
  refine (pairing_fundamental (-o) Complex.finrank_real_complex (indexChern L)).symm.trans ?_
  rw [reverse_cycle, index_chern_euler]
  refine (normalize_pair ℤ (M := B) 2 L.eulerClass (o.fundamentalClass Complex.finrank_real_complex)).trans ?_
  exact (pairing_fundamental o Complex.finrank_real_complex L.eulerClass).trans L.eulerNumber_eq_degree

end IndexInterop
end
