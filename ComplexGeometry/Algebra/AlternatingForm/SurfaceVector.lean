module

import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD

/-!
# Contraction with the coordinate area form on a complex plane

The sign is fixed by evaluating the area form on the vector first.
A change of coordinates contributes the determinant of the forward map.
-/

@[expose] public noncomputable section

namespace ComplexGeometry

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

/-- Contraction with the chosen coordinate area form in the first slot. -/
def surfaceArea (v : E) : E →ₗ[ℂ] ℂ where
  toFun w := (e v).1 * (e w).2 - (e v).2 * (e w).1
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

theorem surfaceArea_apply (v w : E) :
    surfaceArea e v w = (e v).1 * (e w).2 - (e v).2 * (e w).1 := rfl

private theorem dual_expansion (p : E →ₗ[ℂ] ℂ) (x : E) :
    p x = (e x).1 * p (e.symm (1,0)) + (e x).2 * p (e.symm (0,1)) := by
  have h : x = (e x).1 • e.symm (1,0) + (e x).2 • e.symm (0,1) := by
    apply e.injective
    simp
  exact (congrArg p h).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])

/-- The vector whose contraction into the coordinate area form is the given covector. -/
def surfaceVector : (E →ₗ[ℂ] ℂ) ≃ₗ[ℂ] E where
  toFun p := e.symm (p (e.symm (0,1)), -p (e.symm (1,0)))
  invFun := surfaceArea e
  map_add' p q := by apply e.injective; simp [add_comm]
  map_smul' c p := by apply e.injective; simp
  left_inv p := by
    ext w
    rw [surfaceArea_apply, e.apply_symm_apply]
    conv_rhs => rw [dual_expansion e p w]
    simp only
    ring
  right_inv v := by
    apply e.injective
    simp [surfaceArea_apply]

theorem surfaceVector_apply (p : E →ₗ[ℂ] ℂ) :
    surfaceVector e p = e.symm (p (e.symm (0,1)), -p (e.symm (1,0))) := rfl

@[simp] theorem surfaceArea_surfaceVector (p : E →ₗ[ℂ] ℂ) :
    surfaceArea e (surfaceVector e p) = p := (surfaceVector e).symm_apply_apply p

@[simp] theorem surfaceVector_surfaceArea (v : E) :
    surfaceVector e (surfaceArea e v) = v := (surfaceVector e).apply_symm_apply v

@[simp] theorem apply_surfaceVector (p : E →ₗ[ℂ] ℂ) : p (surfaceVector e p) = 0 := by
  let v := surfaceVector e p
  calc
    p v = surfaceArea e v v := by rw [show surfaceArea e v = p from surfaceArea_surfaceVector e p]
    _ = 0 := by rw [surfaceArea_apply,mul_comm,sub_self]

end ComplexGeometry
