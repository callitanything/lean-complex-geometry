module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Conjugate derivatives of finite holomorphic patchings
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

def dbar (f : ℂ → ℂ) (z : ℂ) := conjWirtingerDeriv f z 1

variable {f g : ℂ → ℂ} {z : ℂ}

theorem dbar_congr (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := by
  simp only [dbar, conjWirtingerDeriv_apply, h.fderiv_eq]

theorem differentiableAt_iff (h : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ dbar f z = 0 :=
  differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero h

theorem dbar_zero (h : DifferentiableAt ℂ f z) : dbar f z = 0 :=
  (differentiableAt_iff (h.restrictScalars ℝ)).mp h

theorem dbar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w + g w) z = dbar f z + dbar g z := by
  unfold dbar
  rw [conjWirtingerDeriv_fun_add hf hg]
  rfl

theorem dbar_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w - g w) z = dbar f z - dbar g z := by
  unfold dbar
  rw [conjWirtingerDeriv_fun_sub hf hg]
  rfl

theorem dbar_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g z) :
    dbar (fun w ↦ f w * g w) z = dbar f z * g z := by
  change conjWirtingerDeriv (fun w ↦ f w • g w) z 1 = _
  rw [conjWirtingerDeriv_smul_apply hf (hg.restrictScalars ℝ), show
    conjWirtingerDeriv g z 1 = 0 from dbar_zero hg, smul_zero,zero_add]
  rfl

theorem dbar_sum {ι : Type*} (s : Finset ι) {u : ι → ℂ → ℂ}
    (hu : ∀ j, DifferentiableAt ℝ (u j) z) :
    dbar (fun w ↦ ∑ j ∈ s, u j w) z = ∑ j ∈ s, dbar (u j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact dbar_zero (differentiableAt_const _)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi, dbar_add (hu i) (DifferentiableAt.fun_sum
      (fun j _ ↦ hu j)), ih]

theorem smooth_term (hf : ContDiffAt ℝ ∞ f z)
    (hg : AnalyticAt ℂ g z ∨ f =ᶠ[𝓝 z] 0) :
    ContDiffAt ℝ ∞ (fun w ↦ f w * g w) z := by
  rcases hg with h | h
  · exact hf.mul (h.contDiffAt.restrict_scalars ℝ)
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [h] with w hw
    exact (congrArg (· * g w) hw).trans (zero_mul _)

theorem dbar_term (hf : ContDiffAt ℝ ∞ f z)
    (hg : AnalyticAt ℂ g z ∨ f =ᶠ[𝓝 z] 0) :
    dbar (fun w ↦ f w * g w) z = dbar f z * g z := by
  rcases hg with h | h
  · exact dbar_mul (hf.differentiableAt (by simp)) h.differentiableAt
  · have hh : (fun w ↦ f w * g w) =ᶠ[𝓝 z] 0 := by
      filter_upwards [h] with w hw
      exact (congrArg (· * g w) hw).trans (zero_mul _)
    have hz : dbar 0 z = 0 := dbar_zero (differentiableAt_const _)
    rw [dbar_congr h, dbar_congr hh, hz, zero_mul]

end ComplexGeometry.ProjectiveGrowth
