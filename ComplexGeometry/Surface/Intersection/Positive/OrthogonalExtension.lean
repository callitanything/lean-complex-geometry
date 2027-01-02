module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Extending an orthogonal family by one vector
-/

@[expose] public noncomputable section

namespace ComplexGeometry.SurfaceAnalysis

open Module

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {I : Type*} [Fintype I] [DecidableEq I]
   {q : LinearMap.BilinForm ℝ W} {s : ℝ} {u v : I → W}
set_option maxHeartbeats 625000

def DualRow (q : LinearMap.BilinForm ℝ W) (s : ℝ) (u v : I → W) : Prop :=
  ∀ i j, q (u i) (v j) = if i = j then s else 0

def Nonpositive (q : LinearMap.BilinForm ℝ W) (u : I → W) : Prop :=
  ∀ c : I → ℝ, q (∑ i, c i • u i) (∑ i, c i • u i) ≤ 0

def extendRow (u : I → W) (A : W) : Option I → W
  | none => A
  | some i => u i

omit [Fintype I] in
theorem DualRow.extend (h : DualRow q s u v) {A : W}
    (hA : q A A = -s) (hl : ∀ i, q A (v i) = 0) (hr : ∀ i, q (u i) A = 0) :
    DualRow q s (extendRow u A) (extendRow v (-A)) := by
  rintro (_|i) (_|j) <;> simp [extendRow, hA,hl,hr,h _ _]

omit [DecidableEq I] in
theorem Nonpositive.extend (h : Nonpositive q u) {A : W}
    (hA : q A A ≤ 0) (hl : ∀ i, q A (u i) = 0) (hr : ∀ i, q (u i) A = 0) :
    Nonpositive q (extendRow u A) := by
  intro c
  let d : I → ℝ := fun i ↦ c (some i)
  let w := ∑ i, d i • u i
  have he : ∑ i, c i • extendRow u A i = c none • A + w := by
    rw [Fintype.sum_option];rfl
  have hr' : q w A = 0 := by
    simp [w,map_sum,LinearMap.sum_apply,hr]
  have hl' : q A w = 0 := by simp [w,hl]
  have hh : q w w ≤ 0 := h d
  rw [he,map_add q,LinearMap.add_apply,map_add,map_add]
  simpa only [map_smul, LinearMap.smul_apply,hl',hr',smul_zero,zero_add,add_zero,smul_eq_mul,
      ←mul_assoc,mul_zero,sq] using add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c none)) hA) hh

end ComplexGeometry.SurfaceAnalysis
