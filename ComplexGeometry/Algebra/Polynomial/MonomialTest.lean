module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The monomial test for algebraic independence in finitely many variables
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

variable {K A I : Type*} [Field K] [CommRing A] [Algebra K A]
  [Fintype I] {x : I → A}

theorem algebraicIndependent_iff_independent_products :
    AlgebraicIndependent K x ↔ LinearIndependent K (fun d : I → ℕ ↦ ∏ i, x i ^ d i) := by
  classical
  constructor
  · intro hx
    let f : (I → ℕ) → (I →₀ ℕ) := Finsupp.equivFunOnFinite.symm
    have hi := (MvPolynomial.basisMonomials I K).linearIndependent.comp f
      Finsupp.equivFunOnFinite.symm.injective
    have hh := hi.map' (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr hx)
    convert hh using 1
    funext d
    simp [f, Function.comp_def, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  · intro hi
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro p hp
    rw [p.as_sum, map_sum] at hp
    have hj := hi.comp Finsupp.equivFunOnFinite Finsupp.equivFunOnFinite.injective
    by_contra hn
    obtain ⟨w, hw⟩ := MvPolynomial.support_nonempty.mpr hn
    apply MvPolynomial.mem_support_iff.mp hw
    refine linearIndependent_iff'.mp hj p.support p.coeff ?_ w hw
    simpa [Function.comp_def, MvPolynomial.aeval_monomial, Finsupp.prod_fintype,
      Algebra.smul_def] using hp

/-- The positive exponents can be chosen separately for the different generators. -/
theorem algebraicIndependent_positive_powers (hx : AlgebraicIndependent K x)
    {d : I → ℕ} (hd : ∀ i, 0 < d i) :
    AlgebraicIndependent K (fun i ↦ x i ^ d i) := by
  let f (n : I → ℕ) (i) := d i * n i
  have hf : Injective f := by
    intro a b h
    funext i
    exact Nat.eq_of_mul_eq_mul_left (hd i) (congrFun h i)
  rw [algebraicIndependent_iff_independent_products] at hx ⊢
  simpa only [f, Function.comp_def, pow_mul] using hx.comp f hf

end ComplexGeometry
