module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# An additive functional with integral values on a finite family
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V]

/-- Forget any topology on the coefficients. Project over the rationals and
clear denominators, preserving a prescribed nonzero entry. -/
theorem exists_additive_integral_values (a : I → V) {i : I} (hi : a i ≠ 0) :
    ∃ (f : V →+ ℚ) (m : I → ℤ), m i ≠ 0 ∧ ∀ j, f (a j) = m j := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℚ hi
  let d := ∏ j, (l (a j)).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (l (a j)).den_ne_zero
  have h (j : I) : ∃ m : ℤ, (d : ℚ) * l (a j) = m := by
    obtain ⟨k,hk⟩ : (l (a j)).den ∣ d :=
      Finset.dvd_prod_of_mem (fun j ↦ (l (a j)).den) (Finset.mem_univ _)
    refine ⟨k * (l (a j)).num,?_⟩
    have hv := (div_eq_iff ((Nat.cast_ne_zero (R := ℚ)).mpr (l (a j)).den_ne_zero)).mp
      (l (a j)).num_div_den
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, hv]
    rw [mul_comm ((l (a j)).den : ℚ), mul_assoc, mul_comm _ (l (a j))]
  choose m hm using h
  refine ⟨d • l.toAddMonoidHom,m,?_,?_⟩
  · intro hm0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd) hl ((hm i).trans (by rw [hm0,Int.cast_zero]))
  · intro j
    change d • l (a j) = m j
    rw [nsmul_eq_mul,hm]

end ComplexGeometry
