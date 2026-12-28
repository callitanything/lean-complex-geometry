module

public import ComplexGeometry.Topology.EulerClass.PuncturedDual
public import ComplexGeometry.Topology.Thom.ThomDescent
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Descent along nonzero covectors

For a complex bundle of rank r + 2, a class of degree 2r + 2 on the
punctured dual has a unique antecedent. Its restriction along any map
can therefore be computed using any continuous nonzero covector along it.
-/

@[expose] public noncomputable section

open Bundle FiberBundle Module TauCeti Function CategoryTheory

universe u

namespace ComplexGeometry.PuncturedDual

variable {B : Type u} [TopologicalSpace B]
  (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (E : B → Type u) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]

variable [FiniteDimensional ℂ F] {r : ℕ} (hd : finrank ℂ F = r + 2)

include hd in
theorem lt_real_rank : 2 * r + 2 + 1 < finrank ℝ (F →L[ℂ] ℂ) := by
  rw [finrank_real_eq_two_mul_finrank_complex,
    ← (LinearMap.toContinuousLinearMap : (F →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (F →L[ℂ] ℂ)).finrank_eq,
    finrank_linearMap_self, hd]
  omega

local instance : VectorBundle ℝ (F →L[ℂ] ℂ) (fun b ↦ E b →L[ℂ] Trivial B ℂ b) :=
  VectorBundle.restrictScalars ℝ ℂ (F →L[ℂ] ℂ) (fun b ↦ E b →L[ℂ] Trivial B ℂ b)

/-- Pullback to the punctured dual is an equivalence in degree two
less than the real rank. -/
def pullbackEquiv :
    (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) (2 * r + 2) ≃ₗ[ℤ]
    (TopCat.of (PuncturedDual F E)).singularCohomology
      (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) (2 * r + 2) :=
  puncturedBundleEquiv (fun b ↦ E b →L[ℂ] Trivial B ℂ b) _ _ (lt_real_rank F hd)

theorem pullbackEquiv_apply
    (x : (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) (2 * r + 2)) :
    pullbackEquiv F E hd x =
      TopCat.singularCohomologyMap (TopCat.ofHom (proj F E)) (2 * r + 2) x :=
  puncturedBundleEquiv_apply _ _ _ _

theorem pullback_descent {X : Type u} [TopologicalSpace X]
    (f : C(X,B)) (g : C(X,PuncturedDual F E)) (hg : ∀ x, proj F E (g x) = f x)
    (a : (TopCat.of (PuncturedDual F E)).singularCohomology
      (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) (2 * r + 2)) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) (2 * r + 2) ((pullbackEquiv F E hd).symm a) =
      TopCat.singularCohomologyMap (TopCat.ofHom g) (2 * r + 2) a := by
  have he : f = (proj F E).comp g := ContinuousMap.ext fun x ↦ (hg x).symm
  rw [he, TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply,
    ← pullbackEquiv_apply F E hd, LinearEquiv.apply_symm_apply]

end ComplexGeometry.PuncturedDual
