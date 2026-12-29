module

public import ComplexGeometry.Algebra.Period.Area
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue

/-!
# A subspace avoiding the null cone has a definite sign
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

open Module
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {Q : I → I → ℚ}

theorem continuous_periodArea (Q : I → I → ℚ) : Continuous (periodArea Q) := by
  unfold periodArea
  fun_prop

@[simp] theorem periodArea_zero (Q : I → I → ℚ) : periodArea Q 0 = 0 := by
  simp [periodArea]

@[simp] theorem periodArea_neg (Q : I → I → ℚ) (x : I → ℂ) :
    periodArea (-Q) x = -periodArea Q x := by
  simp [periodArea,Finset.sum_neg_distrib]

theorem periodArea_real_smul (Q : I → I → ℚ) (t : ℝ) (x : I → ℂ) :
    periodArea Q ((t : ℂ) • x) = t ^ 2 * periodArea Q x := by
  simp only [periodArea,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,
    Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem periodArea_nonneg_of_pos {S : Submodule ℂ (I → ℂ)}
    (hn : ∀ v ∈ S, v ≠ 0 → periodArea Q v ≠ 0)
    {v : I → ℂ} (hv : v ∈ S) (hp : 0 < periodArea Q v) {w : I → ℂ} (hw : w ∈ S) :
    0 ≤ periodArea Q w := by
  by_contra! h
  let u := fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) • v + (t : ℂ) • w
  have hc : Continuous (periodArea Q ∘ u) := (continuous_periodArea Q).comp (by
    unfold u
    fun_prop)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
    (show (0 : ℝ) ∈ Icc ((periodArea Q ∘ u) 1) ((periodArea Q ∘ u) 0) by
      simpa [u] using And.intro h.le hp.le)
  have hu : u t = 0 := by
    by_contra hu
    exact hn _ (S.add_mem (S.smul_mem _ hv) (S.smul_mem _ hw)) hu ht'
  have he : (((1-t : ℝ) : ℂ) • v) = ((-t : ℝ) : ℂ) • w := by
    rw [Complex.ofReal_neg,neg_smul]
    exact eq_neg_of_add_eq_zero_left hu
  have hh := congrArg (periodArea Q) he
  rw [periodArea_real_smul,periodArea_real_smul] at hh
  by_cases ht : t = 0
  · subst t
    simp at hh
    exact hp.ne' hh
  · exact (mul_nonneg (sq_nonneg _) hp.le).not_gt
      (hh.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (neg_ne_zero.mpr ht)) h))

end ComplexGeometry
