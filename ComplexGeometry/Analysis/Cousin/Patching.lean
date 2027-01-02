module

public import ComplexGeometry.Analysis.Cousin.CutoffDerivative
public import ComplexGeometry.Analysis.Cousin.AffinePartition

/-!
# A smooth splitting of additive holomorphic transition data
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

namespace Cover

variable {ι : Type*} {A : Cover ι} {c : ι → ι → ℂ → ℂ} {z : ℂ} {i j : ι}

structure IsCocycle (A : Cover ι) (c : ι → ι → ℂ → ℂ) : Prop where
  analytic : ∀ i j z, z ∈ A.U i → z ∈ A.U j → AnalyticAt ℂ (c i j) z
  add : ∀ i j k z, z ∈ A.U i → z ∈ A.U j → z ∈ A.U k →
    c i j z + c j k z = c i k z

variable [Fintype ι]

def patch (A : Cover ι) (c : ι → ι → ℂ → ℂ) (i : ι) (z : ℂ) : ℂ :=
  ∑ j, A.cutoff j z * c i j z

namespace IsCocycle

variable (hc : A.IsCocycle c)

include hc

theorem local_term (hi : z ∈ A.U i) (k : ι) :
    AnalyticAt ℂ (c i k) z ∨ A.cutoff k =ᶠ[𝓝 z] 0 := by
  by_cases hk : z ∈ A.U k
  · exact .inl (hc.analytic _ _ _ hi hk)
  · exact .inr (A.locally_zero hk)

theorem smooth_patch (hi : z ∈ A.U i) : ContDiffAt ℝ ∞ (A.patch c i) z :=
  ContDiffAt.sum (f := fun k w ↦ A.cutoff k w * c i k w)
    fun k _ ↦ smooth_term (A.smooth k).contDiffAt (hc.local_term hi k)

theorem dbar_patch (hi : z ∈ A.U i) :
    dbar (A.patch c i) z = ∑ k, dbar (A.cutoff k) z * c i k z := by
  have h (k : ι) := smooth_term (A.smooth k).contDiffAt (hc.local_term hi k)
  refine (dbar_sum Finset.univ (u := fun k w ↦ A.cutoff k w * c i k w)
    (fun k ↦ (h k).differentiableAt (by simp))).trans ?_
  exact Finset.sum_congr rfl fun k _ ↦ dbar_term (A.smooth k).contDiffAt (hc.local_term hi k)

theorem patch_sub (hi : z ∈ A.U i) (hj : z ∈ A.U j) :
    A.patch c i z - A.patch c j z = c i j z := by
  unfold patch
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, A.cutoff k z * c i j z := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : z ∈ A.U k
      · rw [← mul_sub, ← hc.add i j k z hi hj hk, add_sub_cancel_right]
      · have h : A.cutoff k z = 0 := (A.locally_zero hk).eq_of_nhds
        simp [h]
    _ = _ := by rw [← Finset.sum_mul,A.sum_eq_one,one_mul]

theorem dbar_patch_eq (hi : z ∈ A.U i) (hj : z ∈ A.U j) :
    dbar (A.patch c i) z = dbar (A.patch c j) z := by
  have h : (fun w ↦ A.patch c i w - A.patch c j w) =ᶠ[𝓝 z] c i j := by
    filter_upwards [(A.isOpen i).mem_nhds hi,(A.isOpen j).mem_nhds hj] with w hw hw'
    exact hc.patch_sub hw hw'
  have he := (dbar_congr h).trans (dbar_zero (hc.analytic i j z hi hj).differentiableAt)
  rw [dbar_sub ((hc.smooth_patch hi).differentiableAt (by simp))
    ((hc.smooth_patch hj).differentiableAt (by simp)), sub_eq_zero] at he
  exact he

end IsCocycle

end Cover

end ComplexGeometry.ProjectiveGrowth
