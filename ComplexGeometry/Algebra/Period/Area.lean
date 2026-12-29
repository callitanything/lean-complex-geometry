module

public import Mathlib.Analysis.Complex.Basic

/-!
# Real area in complex coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

open Module
open scoped ComplexConjugate

variable {I : Type} [Fintype I]

/-- The imaginary part of a product with conjugate coefficients.
The first index belongs to the front edge. -/
def periodArea (Q : I → I → ℚ) (z : I → ℂ) : ℝ :=
  ∑ i, ∑ j, (z j * conj (z i)).im * (Q i j : ℝ)

theorem periodArea_conj (Q : I → I → ℚ) (z : I → ℂ) :
    periodArea Q (fun i ↦ conj (z i)) = -periodArea Q z := by
  simp only [periodArea,starRingEnd_self_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem periodArea_product (x y : I → ℚ) (z : I → ℂ) :
    periodArea (fun i j ↦ x i * y j) z =
      ((∑ j, (y j : ℂ) * z j) * conj (∑ i, (x i : ℂ) * z i)).im := by
  simp only [periodArea,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ratCast_re,Complex.ratCast_im,Rat.cast_mul]
  ring

theorem periodArea_sub_mul (Q R : I → I → ℚ) (z : I → ℂ) (t : ℚ) :
    periodArea (fun i j ↦ Q i j - R i j * t) z =
      periodArea Q z - periodArea R z * t := by
  simp only [periodArea,Rat.cast_sub,Rat.cast_mul,mul_sub,← mul_assoc,
    Finset.sum_sub_distrib,Finset.sum_mul]

end ComplexGeometry
