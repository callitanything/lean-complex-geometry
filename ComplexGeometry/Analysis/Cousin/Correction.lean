module

public import ComplexGeometry.Analysis.Cousin.Patching

/-!
# A single compactly supported correction for the smooth splitting
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

namespace Cover

variable {ι : Type*} {A : Cover ι} {c : ι → ι → ℂ → ℂ} {z : ℂ} {i j : ι}

variable [Fintype ι]

def error (A : Cover ι) (c : ι → ι → ℂ → ℂ) (z : ℂ) : ℂ :=
  dbar (A.patch c (A.index z)) z

namespace IsCocycle

variable (hc : A.IsCocycle c)

include hc

theorem error_eq (hi : z ∈ A.U i) :
    A.error c z = dbar (A.patch c i) z :=
  hc.dbar_patch_eq (A.mem z) hi

theorem smooth_error : ContDiff ℝ 1 (A.error c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have h := (hc.smooth_patch (A.mem z)).conjWirtingerDeriv_apply (m := 1) (by simp) 1
  apply h.congr_of_eventuallyEq
  filter_upwards [(A.isOpen _).mem_nhds (A.mem z)] with w hw
  exact hc.error_eq hw

theorem support_error : support (A.error c) ⊆ closedBall 0 A.radius := by
  intro z hz
  by_contra h
  have hr : A.radius < ‖z‖ := by simpa using h
  let i := A.index z
  have hi : z ∈ A.U i := A.mem z
  have he : A.patch c i =ᶠ[𝓝 z] 0 := by
    filter_upwards [(A.isOpen i).mem_nhds hi,continuous_norm.continuousAt.eventually
      (lt_mem_nhds hr)] with w hw hw'
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : w ∈ A.U k
    · rw [← A.outer hw hk hw']
      have hh : c i i w = 0 := add_left_cancel ((hc.add i i i w hw hw hw).trans (add_zero _).symm)
      rw [hh, mul_zero]
    · rw [show A.cutoff k w = 0 from (A.locally_zero hk).eq_of_nhds, zero_mul]
  exact hz ((dbar_congr he).trans (dbar_zero (differentiableAt_const _)))

end IsCocycle

variable {B L : ℝ}

theorem norm_patch_sum (u : ι → ℂ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hu : ∀ k, ‖u k‖ ≤ B) (hv : ∀ k, z ∉ A.U k → u k = 0)
    (hm : ∀ k, z ∈ A.U k → ‖c i k z‖ ≤ L) :
    ‖∑ k, u k * c i k z‖ ≤ (Fintype.card ι : ℝ) * B * L := by
  refine (norm_sum_le _ _).trans ?_
  have h (k : ι) : ‖u k * c i k z‖ ≤ B * L := by
    by_cases hk : z ∈ A.U k
    · rw [norm_mul]
      exact mul_le_mul (hu k) (hm k hk) (norm_nonneg _) hB
    · rw [hv k hk, zero_mul, norm_zero]
      exact mul_nonneg hB hL
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ h k

theorem norm_patch (hL : 0 ≤ L) (hm : ∀ k, z ∈ A.U k → ‖c i k z‖ ≤ L) :
    ‖A.patch c i z‖ ≤ (Fintype.card ι : ℝ) * L := by
  simpa [patch] using norm_patch_sum (fun k ↦ A.cutoff k z) zero_le_one hL
    (fun k ↦ A.norm_le k z) (fun _ hk ↦ (A.locally_zero hk).eq_of_nhds) hm

theorem IsCocycle.norm_error (hc : A.IsCocycle c) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : ∀ k, ‖z‖ ≤ A.radius → ‖dbar (A.cutoff k) z‖ ≤ B)
    (hm : ∀ i k, z ∈ A.U i → z ∈ A.U k → ‖c i k z‖ ≤ L) :
    ‖A.error c z‖ ≤ (Fintype.card ι : ℝ) * B * L := by
  by_cases hz : ‖z‖ ≤ A.radius
  · rw [error, hc.dbar_patch (A.mem z)]
    refine norm_patch_sum _ hB hL (fun k ↦ hb k hz) ?_ (fun k ↦ hm _ k (A.mem z))
    intro k hk
    exact (dbar_congr (A.locally_zero hk)).trans (dbar_zero (differentiableAt_const _))
  · have he : A.error c z = 0 :=
      not_ne_iff.mp fun h ↦ hz (by simpa using hc.support_error h)
    rw [he,norm_zero]
    positivity

end Cover

end ComplexGeometry.ProjectiveGrowth
