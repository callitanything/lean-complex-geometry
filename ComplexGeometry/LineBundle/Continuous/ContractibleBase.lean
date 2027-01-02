module

import ComplexGeometry.LineBundle.Chern.Exponent
import ComplexGeometry.Topology.Cohomology.Rational.RationalBetti
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import ComplexGeometry.LineBundle.Continuous.ContinuousFrame
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Topology.Compactness.Paracompact
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Continuous triviality on a contractible manifold
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

theorem bettiNumber_eq_zero_of_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    {n : ℕ} (hn : n ≠ 0) :
    bettiNumber X n = 0 := by
  let : Subsingleton (RationalHomology X n) := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℚ ℚ) (TopCat.of X) hn)
  rw [bettiNumber_eq_rank_rational, rank_subsingleton']
  simp

theorem LineCocycle.isContinuouslyTrivial_of_contractible
    {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
    [ContractibleSpace M] (L : LineCocycle E M ι) :
    L.IsContinuouslyTrivial := by
  let : Subsingleton (FirstHomology M) := subsingleton_firstHomology_of_simplyConnected M
  exact L.isContinuouslyTrivial_of_subsingleton_firstHomology
    (bettiNumber_eq_zero_of_contractible M (by decide : 2 ≠ 0))

end ComplexGeometry
