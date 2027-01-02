module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.DivisorVanishing
import ComplexGeometry.Surface.Divisor.Component.IrreducibleDegreeOne
import ComplexGeometry.Surface.Classification.Table.ClassVIINumerics
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Restriction.CoefficientKernel
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
import ComplexGeometry.Surface.AlgebraicDimension.Zero.PeriodRestriction
import ComplexGeometry.Surface.Divisor.Connected.ConnectedReducedDivisor
import ComplexGeometry.Surface.Divisor.Connected.NumericallyConnectedUnit
import ComplexGeometry.Surface.Intersection.Pairing.RationalVanishing
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Restriction to an irreducible curve on a class VII surface
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle
open CategoryTheory Opposite
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

/-- Restriction and adjoint vanishing for a reduced irreducible curve on a class VII surface. -/
theorem IsReducedSection.restriction_and_adjoint_of_classVII
    (hr : F.IsReducedSection s S) (hi : IsIrreducibleAnalyticSubset E S)
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) :
    Injective (divisorCohomologyMap s 1) ∧
    Subsingleton ((F.power (-1)).cohomology 1) ∧
    Subsingleton (((F.power (-1)).homLine (canonicalLine E X)).sections) := by
  let d := hVII.1.dimension
  have hS : {x | s.val x = 0} = S := Set.ext hr.eq_zero_iff
  have hr' : F.IsReducedSection s {x | s.val x = 0} := hS.symm ▸ hr
  have hi' : IsIrreducibleAnalyticSubset E {x | s.val x = 0} := hS.symm ▸ hi
  have hc := hr'.connected_support_of_irreducible hi' d
  have hs : s ≠ 0 := by
    obtain ⟨x,hx⟩ := hr.dense_nonzero.nonempty
    intro h
    exact hx (congrFun (congrArg Subtype.val h) x)
  have hzero : ∃ x, s.val x = 0 := hc.nonempty
  let D := IsCompactDivisor.of_dense hr.dense_nonzero
  have hn := D.isNumericallyConnected_of_reduced d hr' hc
  have h0 := hn.finrank_structure D d
  have hχ := hVII.irregularity_and_euler.2.2
  have hq := hVII.irregularity_and_euler.1
  have hb₁ : 1 ≤ firstBettiNumber X := by rw [hVII.2.2]
  have hres := divisorCohomologyMap_injective_of_torsion_obstruction s d hb ha hχ hq hb₁
    hs hc.isPreconnected hzero
  have hself : F.intersectionNumber d F = 0 :=
    F.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      (F.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) d F
  have hcan : (canonicalLine E X).intersectionNumber d F = 0 :=
    (canonicalLine E X).intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      ((canonicalLine E X).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) d F
  have hgen : arithmeticGenus s = 1 := by
    have h := arithmeticGenus_adjunction_of_ne_zero d hs
    rw [hcan,hself] at h
    omega
  exact ⟨hres, negative_and_adjoint_vanish s d hs hzero h0 hres hgen hχ⟩

end ComplexGeometry.LineCocycle
