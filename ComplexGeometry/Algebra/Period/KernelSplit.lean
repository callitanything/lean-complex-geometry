module

import ComplexGeometry.Algebra.Period.LocalEquations
public import ComplexGeometry.Algebra.Period.Area
public import ComplexGeometry.Algebra.Period.Transverse
import ComplexGeometry.Algebra.Period.AreaSign
import ComplexGeometry.Algebra.Period.Projection

/-!
# A direct sum of a definite kernel and its conjugate
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {Q : I → I → ℚ}
  {A : (I → ℂ) →L[ℂ] (J → ℂ)}
  (hn : ∀ v, A v = 0 → v ≠ 0 → periodArea Q v ≠ 0)
  (hd : 2 * Fintype.card J ≤ Fintype.card I)

include hn hd

theorem isInvertible_conjugate_pair : (A.prod (conjugate A)).IsInvertible := by
  have hdim : Fintype.card J + Fintype.card J ≤ Fintype.card I := by omega
  by_cases h : ∀ v, A v = 0 → 0 ≤ periodArea Q v
  · exact isInvertible_of_nonneg hdim hn h h
  push Not at h
  obtain ⟨v,hv,hv'⟩ := h
  have hn' : ∀ w, A w = 0 → w ≠ 0 → periodArea (-Q) w ≠ 0 := fun w hw hne ↦ by
    simpa only [periodArea_neg, neg_ne_zero] using hn w hw hne
  have hp : ∀ w, A w = 0 → 0 ≤ periodArea (-Q) w := fun w hw ↦
    periodArea_nonneg_of_pos (S := LinearMap.ker A.toLinearMap) hn'
      (v := v) hv (by simpa only [periodArea_neg,neg_pos]) hw
  exact isInvertible_of_nonneg hdim hn' hp hp

theorem exists_kernel_conjugate_sum (z : I → ℂ) :
    ∃ v w, A v = 0 ∧ A w = 0 ∧ z = v + (fun i ↦ conj (w i)) := by
  let P := conjugate A
  let v := (A.prod P).inverse (0,P z)
  have h : A v = 0 ∧ P v = P z :=
    (prod_inverse_eq (isInvertible_conjugate_pair hn hd)).mp rfl
  refine ⟨v,fun i ↦ conj ((z-v) i),h.1,(conjugate_kernel A (z-v)).mp ?_,?_⟩
  · change P (z-v) = 0
    rw [map_sub,h.2,sub_self]
  · funext i
    simp

end ComplexGeometry.PeriodKernel
