module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Data.Finsupp.Weight

/-!
# Testing algebraic independence by homogeneous evaluations
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Polynomial

variable {K A I T : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype I]
  {x : I → A} {m : ℕ} {F : I → T → K}
  (φ : T → A →ₐ[K] K[X]) (hφ : ∀ v i, φ v (x i) = C (F i v) * X ^ m)

include hφ in
theorem eval_homogeneous_monomial (v : T) (u : I →₀ ℕ) (c : K) :
    φ v (MvPolynomial.aeval x (MvPolynomial.monomial u c)) =
      C (c * ∏ i, F i v ^ u i) * X ^ (m * u.degree) := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    map_mul, AlgHom.commutes, map_prod]
  simp only [map_pow, hφ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_eq_sum, pow_mul, map_prod,
    algebraMap_eq, map_mul, mul_assoc]

include hφ in
/-- To rule out a polynomial relation, test each block of monomials of fixed
total degree. All generators must have the same strictly positive degree. -/
theorem algebraicIndependent_of_homogeneous_values (hm : 0 < m)
    (test : ∀ (d : ℕ) (s : Finset (I →₀ ℕ)) (c : (I →₀ ℕ) → K),
      s.Nonempty → (∀ u ∈ s, u.degree = d) → (∀ u ∈ s, c u ≠ 0) →
      ¬ ∀ v, ∑ u ∈ s, c u * ∏ i, F i v ^ u i = 0) :
    AlgebraicIndependent K x := by
  classical
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  obtain ⟨w, hw⟩ := MvPolynomial.support_nonempty.mpr hne
  let s := p.support.filter fun u ↦ w.degree = u.degree
  apply test w.degree s p.coeff ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    (fun _ hu ↦ (Finset.mem_filter.mp hu).2.symm)
    (fun _ hu ↦ MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hu).1)
  intro v
  have h := congrArg (φ v) hp
  rw [p.as_sum, map_sum, map_sum, map_zero] at h
  have he := congrArg (fun P : K[X] ↦ P.coeff (m * w.degree)) h
  simp only [finsetSum_coeff, eval_homogeneous_monomial φ hφ,
    coeff_C_mul_X_pow, Nat.mul_right_inj hm.ne', coeff_zero] at he
  simpa only [s, Finset.sum_filter] using he

end ComplexGeometry
