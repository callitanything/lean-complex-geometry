module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Monomials from algebraically independent elements

The box of exponents has one side for each generator.
-/

public section

open Function

namespace ComplexGeometry

variable {K A I : Type*} [Field K] [CommRing A] [Algebra K A]
  [Fintype I] {x : I → A}

/-- Distinct bounded exponent vectors give linearly independent monomials. -/
theorem linearIndependent_monomial_box (hx : AlgebraicIndependent K x) (n : ℕ) :
    LinearIndependent K (fun m : I → Fin n ↦ ∏ i, x i ^ (m i : ℕ)) := by
  classical
  let f : (I → Fin n) → (I →₀ ℕ) := fun m ↦
    Finsupp.equivFunOnFinite.symm (fun i ↦ (m i).val)
  have hf : Injective f := by
    intro a b hab
    have hh := congrArg Finsupp.equivFunOnFinite hab
    funext i
    apply Fin.ext
    exact congrFun hh i
  have h := (MvPolynomial.basisMonomials I K).linearIndependent.comp f hf
  have hh := h.map' (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr hx)
  convert hh using 1
  funext m
  simp [f, Function.comp_def, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]

end ComplexGeometry
