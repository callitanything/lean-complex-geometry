module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The rational cup product on singular cohomology
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open CategoryTheory AlgebraicTopology Module
open scoped MonoidalCategory TensorProduct

variable (X : Type) [TopologicalSpace X]

/-- Use the left unitor on the tensor unit for both the diagonal and
the coefficient product. -/
def rationalCup (p q : ℕ) :
    RationalCohomology X p →ₗ[ℚ] RationalCohomology X q →ₗ[ℚ] RationalCohomology X (p + q) :=
  (TopCat.of X).singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
    (λ_ (ModuleCat.of ℚ ℚ)).hom p q (p + q) rfl

theorem rationalCup_swap_one (x y : RationalCohomology X 1) :
    rationalCup X 1 1 y x = -rationalCup X 1 1 x y := by
  have hc : (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom ≫
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
    rw [braiding_tensorUnit_left,Category.assoc, ← MonoidalCategory.unitors_inv_equal, Iso.inv_hom_id,Category.comp_id]
  have h := (TopCat.of X).singularCup_gradedComm_tensorUnit ℚ hc (show 1 + 1 = 2 from rfl) x y
  simp only [one_mul,pow_one,neg_one_zsmul] at h
  exact h

theorem isAlt_rationalCup_one : (rationalCup X 1 1).IsAlt := by
  intro x
  have he := rationalCup_swap_one X x x
  have hz : (2 : ℚ) • rationalCup X 1 1 x x = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact he
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end ComplexGeometry
