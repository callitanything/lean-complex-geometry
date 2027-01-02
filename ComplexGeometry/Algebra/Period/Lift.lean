module

import ComplexGeometry.Algebra.Period.ProjectionBound
public import ComplexGeometry.Algebra.Period.LocalEquations
import ComplexGeometry.Algebra.Period.Projection

/-!
# Entire sections of the kernels with prescribed projection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {Q : I → I → ℚ}
variable {S : ℂ → Set (I → ℂ)} (hS : HasEquations S)
  (hs : ∀ t, ∀ v ∈ S t, 0 ≤ periodArea Q v)
  {K : Type} [Fintype K] (P : (I → ℂ) →L[ℂ] (K → ℂ))
  (hd : 2 * Fintype.card K ≤ Fintype.card I)
  (hp : ∀ v, P v = 0 → 0 ≤ periodArea Q v → v = 0)

include hS hs hd hp

theorem HasEquations.existsUnique_lift (t : ℂ) (y : K → ℂ) :
    ∃! v, v ∈ S t ∧ P v = y := by
  obtain ⟨J,_,A,hd',_,he⟩ := hS t
  have hi : ((A t).prod P).IsInvertible := isInvertible_prod (by omega) fun v hv hv' ↦
    hp v hv' (hs t v ((he.self_of_nhds v).mpr hv))
  simp_rw [he.self_of_nhds, ← prod_inverse_eq hi]
  exact ⟨_, rfl,fun v hv ↦ hv.symm⟩

theorem HasEquations.differentiable_lift {y : K → ℂ} (g : ℂ → I → ℂ)
    (hg : ∀ t, g t ∈ S t ∧ P (g t) = y) : Differentiable ℂ g := by
  intro t
  obtain ⟨J,_,A,hd',ha,he⟩ := hS t
  have hi : ((A t).prod P).IsInvertible := isInvertible_prod (by omega) fun v hv hv' ↦
    hp v hv' (hs t v ((he.self_of_nhds v).mpr hv))
  apply (differentiableAt_prod_inverse ha hi y).congr_of_eventuallyEq
  filter_upwards [he,eventually_isInvertible_prod ha hi] with s h h'
  exact ((prod_inverse_eq h').mpr ⟨(h _).mp (hg s).1,(hg s).2⟩).symm

theorem HasEquations.eq_of_projection (t s : ℂ) : S t = S s := by
  have hsub (t s : ℂ) : S t ⊆ S s := by
    intro v hv
    choose g hg hu using fun r ↦ show ∃ w, (w ∈ S r ∧ P w = P v) ∧ ∀ w', w' ∈ S r ∧ P w' = P v → w' = w from
      hS.existsUnique_lift hs P hd hp r (P v)
    have h := hS.differentiable_lift hs P hd hp g hg
    obtain ⟨C,_,hc⟩ := exists_bound P hp
    have hb : Bornology.IsBounded (range g) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨C * ‖P v‖, ?_⟩
      rintro _ ⟨r,rfl⟩
      exact (hc _ (hs r _ (hg r).1)).trans_eq (by rw [(hg r).2])
    exact ((hu t v ⟨hv,rfl⟩).trans (h.apply_eq_apply_of_bounded hb t s)).symm ▸ (hg s).1
  exact Subset.antisymm (hsub t s) (hsub s t)

end ComplexGeometry.PeriodKernel
