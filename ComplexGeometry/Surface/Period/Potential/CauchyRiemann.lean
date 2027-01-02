module

public import TauCeti.Geometry.Manifold.Complex.Analytic
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
public import ComplexGeometry.Surface.Period.Potential.LocalPrimitives

/-!
# Holomorphicity from the real differential
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Function Set
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology ContDiff Manifold
open ComplexGeometry

namespace ComplexGeometry.SurfaceAnalysis
namespace Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {ι : Type} {U : ι → Opens M}

set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
private theorem complex_of_real (l : E →L[ℝ] ℂ)
    (hl : ∀ v, (l (Complex.I • v)).im = (l v).re) :
    ∃ c : E →L[ℂ] ℂ, c.restrictScalars ℝ = l := by
  have hI (v : E) : l (Complex.I • v) = Complex.I • l v := by
    apply Complex.ext
    · have h := hl (Complex.I • v)
      simp only [smul_smul,Complex.I_mul_I, neg_smul,one_smul,map_neg,Complex.neg_im] at h
      simpa using h.symm
    · simpa using hl v
  have hs (c : ℂ) (v : E) : l (c • v) = c • l v := by
    rw [← Complex.re_add_im c]
    simp only [add_smul,mul_smul,Complex.coe_smul,map_add,map_smul,hI]
  let a : E →L[ℂ] ℂ := {
    toFun := l
    map_add' := map_add l
    map_smul' := hs
    cont := l.continuous
  }
  exact ⟨a, rfl⟩

def defect (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] (f : M → ℂ) (x : M) (v : E) : ℝ :=
  (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) f x (Complex.I • v) : ℂ).im -
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) f x v : ℂ).re

theorem defect_zero {f : M → ℂ} {x : M} (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) :
    defect E f x = 0 := by
  funext v
  simp only [defect, mfderiv_real_apply h, Pi.zero_apply]
  let l : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x
  change (l (Complex.I • v)).im - (l v).re = 0
  simp only [map_smul, smul_eq_mul, Complex.I_mul_im, sub_self]

theorem mdifferentiable_of_zero {f : M → ℂ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ f x) (hz : defect E f x = 0) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) f x := by
  let g (y : E) := f ((chartAt E x).symm y)
  have hr := hf.mdifferentiableAt (by simp)
  have hc := (contMDiffAt_iff.mp hf).2
  simp only [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at hc
  have hd : DifferentiableAt ℝ g (chartAt E x x) := hc.differentiableAt (by simp)
  have he (v : E) :
      (fderiv ℝ g (chartAt E x x) (Complex.I • v)).im = (fderiv ℝ g (chartAt E x x) v).re := by
    have h := congrFun hz v
    simp only [defect,hr.mfderiv_abuse,modelWithCornersSelf_coe,range_id,fderivWithin_univ,
      Pi.zero_apply,sub_eq_zero] at h
    exact h
  have hd' : DifferentiableAt ℂ g (chartAt E x x) :=
    (differentiableAt_iff_restrictScalars (𝕜' := ℂ) ℝ hd).mpr (complex_of_real _ he)
  rw [mdifferentiableAt_iff]
  refine ⟨hf.continuousAt,?_⟩
  simp only [modelWithCornersSelf_coe,range_id,differentiableWithinAt_univ]
  exact hd'

end Potentials
end ComplexGeometry.SurfaceAnalysis
