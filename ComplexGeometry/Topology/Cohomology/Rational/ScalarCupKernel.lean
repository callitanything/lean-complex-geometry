module

import ComplexGeometry.Algebra.AlternatingForm.ThreeMinors
import ComplexGeometry.Topology.Cohomology.Rational.CupKernel
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback

/-!
# A pair with zero rational cup product from a scalar extension
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {L : Type*} [Field L] [CharZero L] {X : Type} [TopologicalSpace X]

/-- Vanishing after extending scalars can be tested on integral homology.
There is no rationality assumption on the given plane or its basis. -/
theorem exists_pair_of_rationalCup_relation_over_field
    (e : Basis (Fin 3) ℚ (RationalCohomology X 1)) {u v : Fin 3 → L}
    (hi : LinearIndependent L ![u,v])
    (he : ∀ z : IntegralHomology X 2, (∑ i, ∑ j, RationalCohomology.periods X 2
      (rationalCup X 1 1 (e i) (e j)) (IntegralHomology.toRational X 2 z) • (u i * v j)) = 0) :
    ∃ w : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ w ∧
      rationalCup X 1 1 (w 0) (w 1) = 0 := by
  refine exists_pair_of_evaluated_rationalCup_relation e _ _ _ (exists_ne_zero_minor_three hi) ?_
  intro z
  let p := fun i j ↦ RationalCohomology.periods X 2
    (rationalCup X 1 1 (e i) (e j)) (IntegralHomology.toRational X 2 z)
  have hp (i) : p i i = 0 := by
    simp only [p,(isAlt_rationalCup_one X).self_eq_zero,map_zero,LinearMap.zero_apply]
  have hs (i j) : p j i = - p i j := by
    unfold p
    rw [rationalCup_swap_one X (e i) (e j),map_neg,LinearMap.neg_apply]
  exact (sum_alternating_three p hp hs u v).symm.trans (he z)

end ComplexGeometry
