module

import ComplexGeometry.Algebra.AlternatingForm.EvaluatedRelation
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
import ComplexGeometry.Algebra.AlternatingForm.CyclicProducts

/-!
# A rational pair with zero cup product in first Betti number three
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module ANNS.AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

theorem nonempty_rationalCohomology_basis_of_bettiNumber {n r : ℕ}
    (h : bettiNumber X n = r) : Nonempty (Basis (Fin r) ℚ (RationalCohomology X n)) := by
  have hf : bettiNumber X n ≠ ⊤ := by simp [h]
  let := (finiteDimensional_rationalHomology_iff X n).mpr hf
  let := (finiteDimensional_rationalCohomology_iff X n).mpr hf
  rw [bettiNumber_eq_finrank_rationalCohomology] at h
  exact ⟨finBasisOfFinrankEq ℚ _ (by exact_mod_cast h)⟩

theorem eq_zero_of_rational_periods_on_integral {n : ℕ} (w : RationalCohomology X n)
    (h : ∀ z, RationalCohomology.periods X n w (IntegralHomology.toRational X n z) = 0) :
    w = 0 := by
  apply (rationalCohomologyEquiv X n).injective
  apply (singularCohomologyDivisibleEquiv X ℚ n).injective
  rw [map_zero,map_zero]
  ext z
  have hz := h z
  rw [RationalCohomology.periods, TopCat.singularCohomologyDualEquiv_apply] at hz
  exact (eval_rationalCohomologyEquiv w z).trans hz

/-- It suffices to give one relation with vector coefficients on every
integral cycle. The rational classes themselves need not be integral. -/
theorem exists_pair_of_evaluated_rationalCup_relation
    (e : Basis (Fin 3) ℚ (RationalCohomology X 1))
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (a b c : A) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (he : ∀ z : IntegralHomology X 2, let w := IntegralHomology.toRational X 2 z
      RationalCohomology.periods X 2 (rationalCup X 1 1 (e 0) (e 1)) w • a +
      RationalCohomology.periods X 2 (rationalCup X 1 1 (e 1) (e 2)) w • b +
      RationalCohomology.periods X 2 (rationalCup X 1 1 (e 2) (e 0)) w • c = 0) :
    ∃ v : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ v ∧
      rationalCup X 1 1 (v 0) (v 1) = 0 := by
  let ev (z : IntegralHomology X 2) : Dual ℚ (RationalCohomology X 2) :=
    (LinearMap.applyₗ (IntegralHomology.toRational X 2 z)).comp
      (RationalCohomology.periods X 2).toLinearMap
  exact exists_pair_of_evaluated_three_product_relation e (isAlt_rationalCup_one X)
    ev eq_zero_of_rational_periods_on_integral a b c hn he

theorem exists_pair_of_rationalCup_span_lt_three (hb : firstBettiNumber X = 3)
    (S : Submodule ℚ (RationalCohomology X 2)) [FiniteDimensional ℚ S]
    (hd : finrank ℚ S < 3) (hs : ∀ x y, rationalCup X 1 1 x y ∈ S) :
    ∃ v : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ v ∧
      rationalCup X 1 1 (v 0) (v 1) = 0 := by
  obtain ⟨e⟩ := nonempty_rationalCohomology_basis_of_bettiNumber (X := X) (n := 1)
    (r := 3) (by simpa using hb)
  exact exists_pair_of_products_in_submodule e (isAlt_rationalCup_one X) S hd hs

end ComplexGeometry
