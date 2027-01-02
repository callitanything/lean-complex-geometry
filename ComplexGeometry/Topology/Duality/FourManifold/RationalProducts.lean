module

import ComplexGeometry.Topology.Cohomology.Rational.CupDimension
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients

/-!
# Rational products on oriented compact four-manifolds of small second Betti number
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open CategoryTheory Module TauCeti

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [CompactSpace X]

/-- Three independent products would span a totally isotropic subspace of
dimension three, which is impossible in a nondegenerate space of dimension at most five. -/
theorem exists_pair_of_rationalCup_zero_of_betti_bounds
    (o : HomologicalOrientation X E 4) (h : finrank ℝ E = 4)
    (hb : firstBettiNumber X = 3) (hd : bettiNumber X 2 ≤ 5) :
    ∃ v : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ v ∧
      rationalCup X 1 1 (v 0) (v 1) = 0 := by
  let μ := o.fundamentalClassOver h ℚ
  apply exists_pair_of_rationalCupPairing_nondegenerate hb hd μ
  apply ((TopCat.of X).nondegenerate_singularCupPairing_iff ℚ _ μ).mpr
  exact (o.bijective_singularCapLinearMap_fundamentalClassOver h ℚ _).injective

end ComplexGeometry
