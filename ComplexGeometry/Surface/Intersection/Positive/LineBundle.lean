module

public import ComplexGeometry.Surface.Intersection.Positive.RationalApproximation
public import ComplexGeometry.Surface.LinePair.Modification.Obstruction
public import ComplexGeometry.LineBundle.Picard.ChernLifting
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.LinePair.Modification.Frame
public import ComplexGeometry.Surface.LinePair.Frame.SquareFrame
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import ComplexGeometry.Surface.LinePair.Modification.LargeSquare
public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison
public import ComplexGeometry.Surface.Blowup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# A line bundle of positive square from integral cohomology
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

open TauCeti Bundle CategoryTheory
open scoped Bundle
namespace ComplexGeometry.SurfaceAnalysis
universe u
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι : Type u} (L : LineCocycle E X ι)
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

attribute [local instance] realPair diffPair
local notation "𝒯" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ)

open ComplexGeometry.Singular

variable [ConnectedSpace X] (h : finrank ℂ E = 2)

theorem positive_line_of_real_square (hz : Subsingleton (holomorphicCohomology E X 2))
    {I : Type*} [Fintype I] (v : I → (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) (x : I → ℝ)
    (hs : 0 < IntegerModule.realSquare (surfaceIntersectionForm X h) v x) :
    ∃ A : LineCocycle E X X, 0 < A.intersectionNumber h A := by
  obtain ⟨w,hw⟩ := IntegerModule.integral_positive_of_real (surfaceIntersectionForm X h) v hs
  obtain ⟨A,hA⟩ := surjective_firstChernLift E X hz ((Singular.integralEvaluationEquiv X 2).symm w)
  refine ⟨A,?_⟩
  change A.firstChernLift = (Singular.integralEvaluationEquiv X 2).symm w at hA
  rwa [intersectionNumber_eq_chern,hA,LinearEquiv.apply_symm_apply]

theorem positive_square_alternatives
    (ha : algebraicDimension E X = 0)
    (hz : Subsingleton (holomorphicCohomology E X 2))
    {I : Type*} [Fintype I] (v : I → (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) (x : I → ℝ)
    (hs : 0 < IntegerModule.realSquare (surfaceIntersectionForm X h) v x) :
    (∃ D : LineCocycle E X X, 0 < D.intersectionNumber h D ∧
      (finrank ℂ (D.cohomology 2) ≠ finrank ℂ (D.homLine (canonicalLine E X)).sections ∨
        ∃ q : ℕ, 2 < q ∧ Nontrivial (D.cohomology q))) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : T2Space Y) (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
      (p : Y → X) (κ : Type) (B : LineCocycle E Y κ),
      IsModificationOffFinite E p ∧ structureEulerChar E Y = structureEulerChar E X ∧
      B.intersectionNumber h B = 0 ∧ HasPairFrame B ∧
      B.holomorphicEulerChar + (B.power (-1)).holomorphicEulerChar <
        2 * structureEulerChar E Y := by
  obtain ⟨A,hA⟩ := positive_line_of_real_square h hz v x hs
  exact square_comparison_obstruction A h ha hA

end ComplexGeometry.SurfaceAnalysis
