module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalBetti
public import ComplexGeometry.Topology.Homology.Singular.SingularPairing

/-!
# Integral classes inside rational homology

Changing the coefficients of chains to the rationals commutes with maps
of spaces. The images of integral classes span rational homology even
without a finiteness hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology TensorProduct
open scoped ENat

namespace ComplexGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ)

/-- Map on homology with rational chains. -/
abbrev RationalHomology.map (f : C(X, Y)) (n : ℕ) : RationalHomology X n →ₗ[ℚ] RationalHomology Y n :=
  (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)).hom

theorem rationalHomologyEquiv_naturality (f : C(X, Y)) (c : ℚ ⊗[ℤ] IntegralHomology X n) :
    rationalHomologyEquiv Y n ((IntegralHomology.map f n).baseChange ℚ c) =
      RationalHomology.map f n (rationalHomologyEquiv X n c) := by
  let : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let I := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
  let eX := (I.app (TopCat.of X)).toLinearEquiv
  let eY := (I.app (TopCat.of Y)).toLinearEquiv
  have he (z : IntegralHomology X n) : eY (IntegralHomology.map f n z) =
      (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map (TopCat.ofHom f)) n) (eX z) := by
    have h := ConcreteCategory.congr_hom (I.hom.naturality (TopCat.ofHom f)) z
    simp only [ModuleCat.comp_apply] at h
    change eY (IntegralHomology.map f n z) =
      (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map (TopCat.ofHom f)) n) (eX z) at h
    exact h
  have ht := ConcreteCategory.congr_hom
    (TauCeti.singularHomologyTensorIso_hom_naturality ℤ ℚ (TopCat.ofHom f) n)
  change (TauCeti.singularHomologyTensorIso ℤ ℚ (TopCat.of Y) n).toLinearEquiv
      ((eY.baseChange ℤ ℚ) ((IntegralHomology.map f n).baseChange ℚ c)) =
    RationalHomology.map f n ((TauCeti.singularHomologyTensorIso ℤ ℚ (TopCat.of X) n).toLinearEquiv
      ((eX.baseChange ℤ ℚ) c))
  have hc : (eY.baseChange ℤ ℚ) ((IntegralHomology.map f n).baseChange ℚ c) =
      (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map (TopCat.ofHom f)) n).hom.baseChange ℚ
        ((eX.baseChange ℤ ℚ) c) := by
    induction c using TensorProduct.inductionOn with
    | tmul q z =>
      simp only [LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul, he]
      exact (LinearMap.baseChange_tmul _ _ _).symm
    | add c d hc hd =>
      simp only [map_add, hc, hd]
      exact (map_add _ _ _).symm
  rw [hc]
  exact ht _

/-- The image of an integral homology class in homology with rational chains. -/
def IntegralHomology.toRational (X : Type) [TopologicalSpace X] (n : ℕ) :
    IntegralHomology X n →ₗ[ℤ] RationalHomology X n :=
  ((rationalHomologyEquiv X n).toLinearMap.restrictScalars ℤ).comp
    (TensorProduct.mk ℤ ℚ (IntegralHomology X n) 1)

theorem IntegralHomology.toRational_map (f : C(X, Y)) (z : IntegralHomology X n) :
    toRational Y n (map f n z) = RationalHomology.map f n (toRational X n z) := by
  exact rationalHomologyEquiv_naturality n f (1 ⊗ₜ[ℤ] z)

/-- Maps out of rational homology are determined on integral classes. -/
theorem RationalHomology.ext_on_integral {V : Type*} [AddCommGroup V] [Module ℚ V]
    {g h : RationalHomology X n →ₗ[ℚ] V}
    (he : ∀ z, g (IntegralHomology.toRational X n z) = h (IntegralHomology.toRational X n z)) :
    g = h := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := (rationalHomologyEquiv X n).surjective x
  induction c using TensorProduct.inductionOn with
  | add c d hc hd => simp [hc, hd]
  | tmul q z =>
    have hz := he z
    change g (rationalHomologyEquiv X n (q ⊗ₜ[ℤ] z)) =
      h (rationalHomologyEquiv X n (q ⊗ₜ[ℤ] z))
    have hc : q ⊗ₜ[ℤ] z = q • (1 ⊗ₜ[ℤ] z) := TensorProduct.tmul_eq_smul_one_tmul q z
    rw [hc, map_smul, map_smul, map_smul]
    exact congrArg (q • ·) hz

end ComplexGeometry
