module

import ComplexGeometry.Analysis.Gluing.Majorant.RecursiveCoefficients
import ComplexGeometry.Analysis.Gluing.Majorant.NonlinearSum
public import ComplexGeometry.Analysis.Gluing.Majorant.NonlinearBlocks

/-!
# A convergent scalar majorant for analytic gluing
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal

namespace ComplexGeometry.SeriesMajorant

structure Majorizes (M K R : ℝ) (a : ℕ → ℝ) : Prop where
  zero : a 0 = 0
  one : a 1 = M
  higher : ∀ n, 2 ≤ n → a n = K * nonlinear R a n

variable {M K R : ℝ} {a : ℕ → ℝ}

theorem exists_majorant (M K R : ℝ) : ∃ a, Majorizes M K R a := by
  let F (a : ℕ → ℝ) (n : ℕ) := if n = 0 then 0 else if n = 1 then M else K * nonlinear R a n
  have he {a b : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, a k = b k) : F a n = F b n := by
    simp only [F, nonlinear_congr R h]
  have h : ∃ a : ℕ → ℝ, ∀ n, a n = F a n := by
    apply exists_sequence (P := fun a n ↦ a n = F a n)
    · intro a b n h ha
      exact (h n le_rfl).symm.trans (ha.trans (he fun k hk ↦ h k hk.le))
    · intro a n _
      exact ⟨F a n,(update_self _ _ _).trans (he fun k hk ↦ (update_of_ne hk.ne _ _).symm)⟩
  obtain ⟨a,ha⟩ := h
  refine ⟨a,by simpa [F] using ha 0,by simpa [F] using ha 1,?_⟩
  intro n hn
  simpa [F,show n ≠ 0 by omega,show n ≠ 1 by omega] using ha n

namespace Majorizes

theorem nonneg (h : Majorizes M K R a) (hM : 0 ≤ M) (hK : 0 ≤ K) (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [h.zero]
    · rwa [h.one]
    · rw [h.higher _ (by omega)]
      exact mul_nonneg hK (nonlinear_nonneg hR ih)

theorem partial_bound (h : Majorizes M K R a) (hM : 0 ≤ M) (hK : 0 ≤ K) (hR : 0 ≤ R)
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hsmall : R * s ≤ 1 / 2)
    (hstep : M * r + K * (2 * (R * s)^2) ≤ s) (N : ℕ) :
    ∑ n ∈ Icc 1 N, a n * r ^ n ≤ s := by
  let b (n : ℕ) := a n * r ^ n
  have hb (n) : 0 ≤ b n := mul_nonneg (h.nonneg hM hK hR n) (pow_nonneg hr _)
  induction N with
  | zero => simpa using hs
  | succ N ih =>
    let S := ∑ n ∈ Icc 1 N, b n
    have hS : 0 ≤ S := sum_nonneg fun n _ ↦ hb n
    have hl : R * S ≤ R * s := mul_le_mul_of_nonneg_left ih hR
    have hj := (sum_nonlinear_le N hR hb).trans
      (sum_powers_le N (mul_nonneg hR hS) (hl.trans hsmall))
    have hh : (∑ n ∈ Icc 2 (N+1), b n) = K * ∑ n ∈ Icc 2 (N+1), nonlinear R b n := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn ↦ ?_
      unfold b
      rw [h.higher n (mem_Icc.mp hn).1,mul_assoc,nonlinear_rescale]
    have he : Icc 1 (N+1) = insert 1 (Icc 2 (N+1)) := by
      ext k
      simp only [mem_insert,mem_Icc]; omega
    change ∑ n ∈ Icc 1 (N+1), b n ≤ s
    rw [he, sum_insert (by simp), hh, show b 1 = M * r by simp [b,h.one]]
    refine le_trans ?_ hstep
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hj.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hR hS) hl 2) (by norm_num))) hK)

end Majorizes

end ComplexGeometry.SeriesMajorant
