module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.EReal.Inv

/-!
# Relations from a real basis of a complex vector space
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {ι J V : Type} [Fintype ι] [Fintype J] [AddCommGroup V] [Module ℂ V]
  (b : Basis ι ℝ V) (c : Basis J ℂ V)

/-- The columns are real coordinates of a complex basis combined with
the real coordinates of its multiples by the imaginary unit. -/
def periodCoordinates (i : ι) (j : J) : ℂ :=
  b.repr (c j) i + (b.repr (Complex.I • c j) i : ℂ) * Complex.I

omit [Fintype J] in
theorem sum_periodCoordinates_smul (j : J) :
    (∑ i, periodCoordinates b c i j • b i) = 0 := by
  have hs (v : V) : (∑ i, (b.repr v i : ℂ) • b i) = v := by
    simpa only [Complex.coe_smul] using b.sum_repr v
  simp only [periodCoordinates, add_smul, Finset.sum_add_distrib]
  simp_rw [mul_comm _ Complex.I, mul_smul]
  rw [hs, ← Finset.smul_sum, hs, ← mul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]

include c in
theorem realFunctional_eq_zero_of_basis (f : V →ₗ[ℝ] ℝ) (h : ∀ j, f (c j) = 0)
    (hi : ∀ j, f (Complex.I • c j) = 0) (v : V) : f v = 0 := by
  rw [← c.sum_repr v, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Complex.re_add_im (c.repr v j), add_smul, mul_smul,
    Complex.coe_smul, Complex.coe_smul, map_add, map_smul, map_smul, h, hi]
  simp

theorem linearIndependent_periodCoordinates : LinearIndependent ℝ (periodCoordinates b c) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let f := b.constr ℝ a
  have he (j : J) : f (c j) = 0 ∧ f (Complex.I • c j) = 0 := by
    have h := congrFun ha j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [Complex.re_sum, Complex.im_sum, Complex.smul_re, Complex.smul_im,
      periodCoordinates, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
      neg_zero, add_zero, zero_add, smul_eq_mul] at hr hi
    simp only [f, Basis.constr_apply_fintype, Basis.equivFun_apply, smul_eq_mul]
    exact ⟨by simpa only [mul_comm] using hr, by simpa only [mul_comm] using hi⟩
  simpa only [f, Basis.constr_basis] using
    realFunctional_eq_zero_of_basis c f (fun j ↦ (he j).1) (fun j ↦ (he j).2) (b i)

end ComplexGeometry
