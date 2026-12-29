module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel

/-!
# The three minors of two independent coefficient vectors
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {L : Type*} [Field L] {u v : Fin 3 → L}

/-- An independent pair has a nonzero minor in cyclic order. -/
theorem exists_ne_zero_minor_three (hi : LinearIndependent L ![u,v]) :
    u 0 * v 1 - u 1 * v 0 ≠ 0 ∨ u 1 * v 2 - u 2 * v 1 ≠ 0 ∨
      u 2 * v 0 - u 0 * v 2 ≠ 0 := by
  by_contra! h
  obtain ⟨h₀,h₁,h₂⟩ := h
  rw [sub_eq_zero] at h₀ h₁ h₂
  have hm (i j : Fin 3) : u i * v j = u j * v i := by
    fin_cases i <;> fin_cases j <;> first | rfl | assumption | symm; assumption
  have hv : v ≠ 0 := hi.ne_zero 1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  apply (linearIndependent_fin2.mp hi).2 (u j / v j)
  change (u j / v j) • v = u
  funext i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hj]
  exact hm j i

theorem sum_alternating_three {K : Type*} [Field K] [Module K L]
    (p : Fin 3 → Fin 3 → K) (h : ∀ i, p i i = 0) (hs : ∀ i j, p j i = -p i j)
    (u v : Fin 3 → L) :
    (∑ i, ∑ j, p i j • (u i * v j)) =
      p 0 1 • (u 0 * v 1 - u 1 * v 0) + p 1 2 • (u 1 * v 2 - u 2 * v 1) +
      p 2 0 • (u 2 * v 0 - u 0 * v 2) := by
  simp only [Fin.sum_univ_three,h,zero_smul,hs 0 1,hs 1 2,hs 2 0,neg_smul,smul_sub]
  abel

end ComplexGeometry
