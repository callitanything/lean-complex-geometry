module

public import ComplexGeometry.Algebra.Period.LocalEquations
public import Mathlib.Analysis.Complex.Basic
import ComplexGeometry.Algebra.Period.AreaSign
import ComplexGeometry.Algebra.Period.Projection

/-!
# Persistence of the sign in a holomorphic family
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

theorem HasEquations.isOpen_pos :
    IsOpen {t | ∃ v ∈ S t, 0 < periodArea Q v} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨v,hv,hp⟩
  obtain ⟨J,_,A,hd,ha,he⟩ := hS t
  have hl (w) (hw : A t w = 0) : 0 ≤ periodArea Q w :=
    hS.nonneg_of_pos hn hv hp ((he.self_of_nhds w).mpr hw)
  have hi := isInvertible_of_nonneg (A := A t) (P := A t) (by omega)
    (fun w hw ↦ hn t w ((he.self_of_nhds w).mpr hw)) hl hl
  let P := conjugate (A t)
  let g := fun s ↦ ((A s).prod P).inverse (0,P v)
  have ht : g t = v := (prod_inverse_eq hi).mpr ⟨(he.self_of_nhds v).mp hv,rfl⟩
  have hc : ContinuousAt (fun s ↦ periodArea Q (g s)) t :=
    (continuous_periodArea Q).continuousAt.comp
      (differentiableAt_prod_inverse ha hi (P v)).continuousAt
  have ho := hc.eventually (lt_mem_nhds (show 0 < periodArea Q (g t) by rwa [ht]))
  filter_upwards [ho,he,eventually_isInvertible_prod ha hi] with s hs hs' hs''
  exact ⟨g s,(hs' _).mpr ((prod_inverse_eq hs'').mp (show g s = g s from rfl)).1,hs⟩

theorem HasEquations.nonneg_all [Nonempty I] {t : ℂ} {v : I → ℂ} (hv : v ∈ S t)
    (hp : 0 < periodArea Q v) : ∀ s, ∀ w ∈ S s, 0 ≤ periodArea Q w := by
  let U := {s | ∃ w ∈ S s, 0 < periodArea Q w}
  have he : Uᶜ = {s | ∃ w ∈ S s, 0 < periodArea (-Q) w} := by
    ext s
    constructor
    · intro hs
      obtain ⟨w,hw,hw'⟩ := hS.exists_ne_zero s
      have h : periodArea Q w < 0 :=
        lt_of_le_of_ne (le_of_not_gt fun h ↦ hs ⟨w,hw,h⟩) (hn s w hw hw')
      exact ⟨w,hw,by rw [periodArea_neg]; exact neg_pos.mpr h⟩
    · rintro ⟨w,hw,hw'⟩ ⟨u,hu,hu'⟩
      rw [periodArea_neg] at hw'
      exact (hS.nonneg_of_pos hn hu hu' hw).not_gt (neg_pos.mp hw')
  have hc : IsClopen U := by
    refine ⟨isOpen_compl_iff.mp ?_,hS.isOpen_pos hn⟩
    rw [he]
    apply hS.isOpen_pos (Q := -Q)
    intro s w hw hw'
    rw [periodArea_neg]
    exact neg_ne_zero.mpr (hn s w hw hw')
  intro s w hw
  obtain ⟨u,hu,hp'⟩ := show s ∈ U from hc.eq_univ ⟨t,v,hv,hp⟩ ▸ mem_univ _
  exact hS.nonneg_of_pos hn hu hp' hw

end ComplexGeometry.PeriodKernel
