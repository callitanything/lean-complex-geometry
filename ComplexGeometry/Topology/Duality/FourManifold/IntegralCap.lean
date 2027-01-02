module

public import ComplexGeometry.Topology.Duality.FourManifold.IntegralProduct
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker

/-!
# Comparing integral cap and cup products with arbitrary coefficient groups

The duality map uses the tensor unit on the uncapped face and the right
unitor. Change that face to lifted integer coefficients and the capped
cochain to values in the tensor unit before using the Kronecker identity.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Module HomologicalComplex
open scoped MonoidalCategory TensorProduct

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.Singular

def intValue : integerCoefficients.{0} ⟶ 𝟙_ (ModuleCat.{0} ℤ) :=
  (ULift.moduleEquiv (M := ℤ) (R := ℤ)).toModuleIso.hom

theorem intValue_comul :
    𝟙 _ ≫ (ρ_ integerCoefficients.{0}).inv =
      (ModuleCat.uliftTensorSelfIso ℤ).inv ≫ (𝟙 _ ⊗ₘ intValue) := by
  rw [Category.id_comp, MonoidalCategory.id_tensorHom, ← cancel_mono (ρ_ _).hom,
    Iso.inv_hom_id, Category.assoc, show (_ ◁ intValue) ≫ (ρ_ integerCoefficients.{0}).hom =
      (ModuleCat.uliftTensorSelfIso ℤ).hom from mulRight_int, Iso.inv_hom_id]

theorem intValue_swap (M : ModuleCat.{0} ℤ) :
    (β_ M integerCoefficients.{0}).hom ≫ intValue ▷ M ≫ (λ_ M).hom = mulRight M := by
  rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc,
    braiding_leftUnitor]
  rfl

theorem intValue_mul :
    intValue ▷ integerCoefficients.{0} ≫ (λ_ integerCoefficients.{0}).hom =
      integerCoefficients.{0} ◁ intValue ≫ (ρ_ integerCoefficients.{0}).hom ≫ 𝟙 _ := by
  rw [Category.comp_id, show _ ◁ intValue ≫ (ρ_ integerCoefficients.{0}).hom =
    (ModuleCat.uliftTensorSelfIso ℤ).hom from mulRight_int,
    ← cancel_epi (β_ integerCoefficients.{0} integerCoefficients.{0}).hom,
    int_mul_swap, intValue_swap, mulRight_int]

variable {X : TopCat.{0}} {M : ModuleCat.{0} ℤ} {p q n : ℕ}

theorem integralCap_kronecker (h : p + q = n)
    (a : X.singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} p)
    (b : X.singularCohomology integerCoefficients.{0} ℤ M q) :
    X.singularCap ℤ (ρ_ _).inv (ρ_ integerCoefficients.{0}).hom p q n h a ≫
      X.singularKronecker ℤ q b =
    X.singularKronecker ℤ n (X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
      (intValue ▷ M ≫ (λ_ M).hom) p q n h a b) := by
  have hc := X.singularCap_coefficient_naturality ℤ (ρ_ _).inv
    (ModuleCat.uliftTensorSelfIso ℤ).inv (ρ_ integerCoefficients.{0}).hom
    (λ_ integerCoefficients.{0}).hom (𝟙 _) intValue (𝟙 _) intValue (𝟙 _)
    intValue_comul intValue_mul p q n h a
  rw [TopCat.singularCohomologyChainCoefficientMap_id, ConcreteCategory.id_apply,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app, NatTrans.id_app,
    Category.id_comp, Category.comp_id] at hc
  rw [← hc, TopCat.singularCap_comp_singularKronecker,
    TopCat.singularCup_homologyMap_linearYonedaObjMap_left]

theorem integralCap_kronecker_two
    (a : X.singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2)
    (b : X.singularCohomology integerCoefficients.{0} ℤ M 2) :
    X.singularCap ℤ (ρ_ _).inv (ρ_ integerCoefficients.{0}).hom 2 2 4 rfl a ≫
      X.singularKronecker ℤ 2 b =
    X.singularKronecker ℤ 4 (X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
      (mulRight M) 2 2 4 rfl b a) := by
  rw [integralCap_kronecker, TopCat.singularCup_gradedComm X ℤ int_comul_swap (intValue_swap M)
    (show 2 + 2 = 4 from rfl) b a]
  simp

end ComplexGeometry.Singular
