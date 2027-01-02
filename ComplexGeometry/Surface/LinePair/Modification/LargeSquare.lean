module

public import ComplexGeometry.Surface.AlgebraicDimension.Zero.Intersection
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.LineBundle.Meromorphic.AlgebraicDimensionZero
public import ComplexGeometry.Surface.LinePair.Frame.SquareFrame
public import ComplexGeometry.Surface.LinePair.Modification.Frame
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import ANNS.ChapterII.FlatChernNatural
public import ComplexGeometry.Analysis.Hypersurface.Path.CodimensionTwo
public import ComplexGeometry.Analysis.PuncturedSpace.Punctured
public import ComplexGeometry.Curve.Chern.PointChernEvaluation
public import ComplexGeometry.Curve.Euler.CurveSectionIndex
public import ComplexGeometry.Curve.SerreDuality.Basic
public import ComplexGeometry.Manifold.Topology.RealEmbedding
public import ComplexGeometry.Manifold.Topology.SmoothRetraction
public import ComplexGeometry.Manifold.VectorBundle.ZeroSet.Directions
public import ComplexGeometry.Manifold.VectorBundle.ZeroSet.EulerCriterion
public import ComplexGeometry.Manifold.VectorBundle.ZeroSet.Localization
public import ComplexGeometry.Manifold.VectorBundle.ZeroSet.SphereExtension
public import ComplexGeometry.Sheaf.Cohomology.Compact.CompactSupportCohomology
public import ComplexGeometry.Sheaf.Open.Restriction.OpenCohomologyGerm
public import ComplexGeometry.Surface.Exceptional.Normal.NormalExpressionDifferential
public import ComplexGeometry.Topology.Cohomology.Rational.RationalBetti
public import ComplexGeometry.Topology.Duality.FourManifold.IntegralDuality
public import TauCeti.Analysis.Normed.Module.Connected
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive

/-!
# Positive square and the Euler characteristic of a line bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

open Bundle
open scoped Bundle
namespace ComplexGeometry.SurfaceAnalysis
universe u
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι : Type u} (L : LineCocycle E X ι)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

attribute [local instance] realPair diffPair
local notation "𝒯" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ)

variable [ConnectedSpace X] (h : finrank ℂ E = 2)

theorem section_zero_of_positive (ha : algebraicDimension E X = 0)
    (hs : 0 < L.intersectionNumber h L) : Subsingleton L.sections := by
  apply _root_.subsingleton_of_forall_eq 0
  intro s
  by_contra hne
  exact (selfIntersection_nonpos_of_algebraicDimension_zero h ha hne).not_gt hs

theorem positive_euler_le_one (ha : algebraicDimension E X = 0)
    (hs : 0 < L.intersectionNumber h L)
    (h₂ : finrank ℂ (L.cohomology 2) = finrank ℂ (L.homLine (canonicalLine E X)).sections)
    (hV : ∀ q : ℕ, 2 < q → Subsingleton (L.cohomology q)) :
    L.holomorphicEulerChar ≤ 1 := by
  have hi := (L.homLine (canonicalLine E X)).finrank_sections_le_one_of_algebraicDimension_zero ha
  let := section_zero_of_positive L h ha hs
  have h₀ : finrank ℂ (L.cohomology 0) = 0 :=
    L.cohomologyZero.finrank_eq.trans finrank_zero_of_subsingleton
  have eq : L.holomorphicEulerChar =
      (finrank ℂ (L.cohomology 0) : ℤ) - finrank ℂ (L.cohomology 1) + finrank ℂ (L.cohomology 2) := by
    rw [holomorphicEulerChar, moduleEulerChar_eq_sum (n := 3) (fun q hq ↦ hV q (by omega))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one, one_mul, neg_one_mul, neg_one_sq, sub_eq_add_neg]
  omega

omit [ConnectedSpace X] in
theorem exists_large_square (hs : 0 < L.intersectionNumber h L) :
    ∃ n : ℕ, 0 < n ∧ 0 < (L.power n).intersectionNumber h (L.power n) ∧
      2 < (L.power n).intersectionNumber h (L.power n) + 2 * structureEulerChar E X := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (2 - 2 * structureEulerChar E X))
  have hk : 0 < (n : ℤ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hle : (n : ℤ) ≤ (n : ℤ) * ((n : ℤ) * L.intersectionNumber h L) :=
    le_mul_of_one_le_right hk.le (by have := mul_pos hk hs; omega)
  refine ⟨n,by omega,?_⟩
  rw [intersectionNumber_power_left,intersectionNumber_power_right]
  omega

end ComplexGeometry.SurfaceAnalysis
