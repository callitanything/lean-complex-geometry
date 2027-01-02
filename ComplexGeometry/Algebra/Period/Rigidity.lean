module

import ComplexGeometry.Algebra.Period.Lift
import ComplexGeometry.Algebra.Period.Orientation
public import ComplexGeometry.Algebra.Period.LocalEquations
import ComplexGeometry.Algebra.Period.AreaSign
import Mathlib.Tactic.Positivity.Finset

/-!
# Rigidity of the period relations over the complex plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {Q : I → I → ℚ}
variable {S : ℂ → Set (I → ℂ)} (hS : HasEquations S)
  (hn : ∀ t, ∀ v ∈ S t, v ≠ 0 → periodArea Q v ≠ 0)

include hS hn

theorem HasEquations.eq_of_nonneg (hs : ∀ t, ∀ v ∈ S t, 0 ≤ periodArea Q v)
    (t s : ℂ) : S t = S s := by
  obtain ⟨J,_,A,hd,_,he⟩ := hS t
  apply hS.eq_of_projection hs (conjugate (A t)) hd _ t s
  intro v hp hv
  have h := (he.self_of_nhds _).mpr ((conjugate_kernel _ _).mp hp)
  apply eq_zero_of_conjugate
  by_contra hz
  have hv' := hs _ _ h
  exact hn t _ h hz (le_antisymm ((periodArea_conj Q v).trans_le (neg_nonpos.mpr hv)) hv')

/-- If no nonzero relation has zero area, any such family of kernels
over the complex plane is constant. -/
theorem HasEquations.eq (t s : ℂ) : S t = S s := by
  rcases isEmpty_or_nonempty I with hi | hi
  · have he (r : ℂ) : S r = univ := by
      obtain ⟨_,_,A,_,_,h⟩ := hS r
      exact eq_univ_of_forall fun v ↦ (h.self_of_nhds v).mpr
        (by rw [Subsingleton.elim v 0,map_zero])
    rw [he,he]
  obtain ⟨v,hv,hv'⟩ := hS.exists_ne_zero t
  rcases lt_or_gt_of_ne (hn t v hv hv') with hl | hp
  · have hneg : ∀ r, ∀ u ∈ S r, u ≠ 0 → periodArea (-Q) u ≠ 0 := by
      intro r u hu hu'
      rw [periodArea_neg]
      exact neg_ne_zero.mpr (hn r u hu hu')
    apply hS.eq_of_nonneg hneg _ t s
    apply hS.nonneg_all hneg hv
    rw [periodArea_neg]
    exact neg_pos.mpr hl
  · exact hS.eq_of_nonneg hn (hS.nonneg_all hn hv hp) t s

end ComplexGeometry.PeriodKernel
