module

import ComplexGeometry.Topology.Cohomology.Rational.ScalarCupKernel
import ComplexGeometry.Sheaf.Period.Rational.ConjugateRelation
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Irregularity
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
import ComplexGeometry.Algebra.LinearMap.ConjugateRelation
import ComplexGeometry.Sheaf.Comparison.Real.RealIndependence
import ComplexGeometry.Sheaf.Period.Rational.PairIndependence

/-!
# The cup product of a period relation with its conjugate
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module
open scoped ComplexConjugate

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X] [CompactSpace X] [T2Space X]
  (e : Basis (Fin 3) ℚ (RationalCohomology X 1))

omit [FiniteDimensional ℂ E] in
theorem exists_pair_of_zero_conjugate_period {u : Fin 3 → ℂ} (hn : u ≠ 0)
    (hu : (∑ i, u i • rationalToHolomorphic E X 1 (e i)) = 0)
    (he : ∀ z : IntegralHomology X 2, (∑ i, ∑ j, RationalCohomology.periods X 2
        (rationalCup X 1 1 (e i) (e j)) (IntegralHomology.toRational X 2 z) •
          (u i * conj (u j))) = 0) :
    ∃ w : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ w ∧
      rationalCup X 1 1 (w 0) (w 1) = 0 :=
  exists_pair_of_rationalCup_relation_over_field e
    (linearIndependent_relation_conj (realIndependent_rationalToHolomorphic E e.linearIndependent)
      hn hu) he

omit [PreconnectedSpace X] in
/-- Either a rational pair with zero cup product maps to a complex basis
of first holomorphic cohomology, or an integral two-cycle detects the
product of a period relation with its conjugate. -/
theorem exists_basis_zero_cup_or_conjugate_period [ConnectedSpace X]
    (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    (∃ w : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ w ∧
      rationalCup X 1 1 (w 0) (w 1) = 0 ∧
      LinearIndependent ℂ (rationalToHolomorphic E X 1 ∘ w) ∧
      Submodule.span ℂ (range (rationalToHolomorphic E X 1 ∘ w)) = ⊤) ∨
    ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ (∑ i, u i • rationalToHolomorphic E X 1 (e i)) = 0 ∧
      LinearIndependent ℂ ![u,fun i ↦ conj (u i)] ∧
      ∃ z : IntegralHomology X 2, (∑ i, ∑ j, RationalCohomology.periods X 2
        (rationalCup X 1 1 (e i) (e j)) (IntegralHomology.toRational X 2 z) •
          (u i * conj (u j))) ≠ 0 := by
  obtain ⟨u,hn,hu,hi⟩ := exists_independent_conjugate_relation e.linearIndependent
    (show finrank ℂ (holomorphicCohomology E X 1) < Fintype.card (Fin 3) by simp [hq])
  by_cases h : ∀ z : IntegralHomology X 2, (∑ i, ∑ j, RationalCohomology.periods X 2
        (rationalCup X 1 1 (e i) (e j)) (IntegralHomology.toRational X 2 z) •
          (u i * conj (u j))) = 0
  · obtain ⟨w,hw,hc⟩ := exists_pair_of_zero_conjugate_period e hn hu h
    exact .inl ⟨w,hw,hc,linearIndependent_pair_rationalToHolomorphic ha hw,
      span_pair_rationalToHolomorphic ha hq hw⟩
  · exact .inr ⟨u,hn,hu,hi,not_forall.mp h⟩

end ComplexGeometry
