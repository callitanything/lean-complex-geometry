module

public import ComplexGeometry.Topology.Orientation.Product.ProductCoordinates
public import TauCeti.LinearAlgebra.Complex.Orientation
public import TauCeti.AlgebraicTopology.Cohomology.Local.OrientedProduct

/-!
# Local products in two complex coordinates

The two real dimensions of each factor give a positive product sign.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Module Set
open scoped MonoidalCategory TensorProduct

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.Singular

def holomorphicPlaneOrientation : Orientation ℝ (ℂ × ℂ) (Fin 4) :=
  Complex.orientation.prod Complex.orientation
    Complex.finrank_real_complex Complex.finrank_real_complex

theorem holomorphicPlaneOrientation_eq :
    holomorphicPlaneOrientation = Orientation.reindex ℝ (ℂ × ℂ)
      (finCongr (show 2 * finrank ℂ (ℂ × ℂ) = 4 by simp [finrank_prod]))
      (complexOrientation (ℂ × ℂ)) := by
  rw [holomorphicPlaneOrientation, ← reindex_complexOrientation_complex,
    Orientation.prod_reindex_finCongr, prod_complexOrientation,
    Orientation.reindex_finCongr_reindex_finCongr]

theorem real_dimension_plane : finrank ℝ (ℂ × ℂ) = 4 := by
  rw [finrank_prod, Complex.finrank_real_complex]

theorem plane_localOrientation_eq_cross :
    (holomorphicPlaneOrientation.localOrientation (n := 3) real_dimension_plane).val =
      localHomologyRestriction integerCoefficients.{0}
        (singleton_prod_singleton.ge : ({0} : Set (ℂ × ℂ)) ⊆ {0} ×ˢ {0}) 4
        (localHomologyCross {0} {0} 2 2
          ((Complex.orientation.localOrientation Complex.finrank_real_complex).val ⊗ₜ
            (Complex.orientation.localOrientation Complex.finrank_real_complex).val)) := by
  rw [localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod
    Complex.finrank_real_complex Complex.finrank_real_complex,
    LocalOrientation.prod_localOrientation, finCongr_refl, Orientation.reindex_refl,
    Equiv.refl_apply]
  norm_num [holomorphicPlaneOrientation]

theorem localEval_plane_product {M : ModuleCat.{0} ℤ} (μ : M ⊗ integerCoefficients.{0} ⟶ M)
    (hμ : ∀ x : M, μ (x ⊗ₜ (1 : ULift.{0} ℤ)) = x)
    (a : Supported ({0} : Set ℂ) M 2) :
    Supported.localEval (holomorphicPlaneOrientation.localOrientation (n := 3) real_dimension_plane)
      (complZeroPairCross ℤ ℂ ℂ (ModuleCat.uliftTensorSelfIso ℤ).inv μ 2 2 4 rfl a
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)) =
      Supported.localEval (Complex.orientation.localOrientation Complex.finrank_real_complex) a := by
  unfold Supported.localEval
  rw [plane_localOrientation_eq_cross]
  refine (singularKronecker_complZeroPairCross_localHomologyCross μ Complex.finrank_real_complex
    Complex.finrank_real_complex a _ _ _).trans ?_
  erw [Complex.orientation.kronecker_localCohomologyClass]
  exact hμ _

end ComplexGeometry.Singular
