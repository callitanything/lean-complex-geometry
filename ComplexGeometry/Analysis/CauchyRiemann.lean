module

public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The Cauchy-Riemann equation with a constant right-hand side
-/

@[expose] public noncomputable section

open Complex Filter
open scoped Topology ContDiff

namespace ComplexGeometry

/-- The difference of the two sides of the Cauchy-Riemann equation. -/
def cauchyRiemann (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z I - I * fderiv ℝ f z 1

/-- A chosen real-linear primitive for a constant Cauchy-Riemann difference. -/
def imaginaryCorrection (c : ℂ) : ℂ →L[ℝ] ℂ :=
  c • Complex.ofRealCLM.comp Complex.imCLM

variable {f g : ℂ → ℂ} {z : ℂ}

theorem cauchyRiemann_eq_zero_iff (hf : DifferentiableAt ℝ f z) :
    cauchyRiemann f z = 0 ↔ DifferentiableAt ℂ f z := by
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right hf,
    cauchyRiemann, sub_eq_zero, smul_eq_mul]

theorem cauchyRiemann_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    cauchyRiemann (fun w ↦ f w - g w) z = cauchyRiemann f z - cauchyRiemann g z := by
  simp [cauchyRiemann, fderiv_fun_sub hf hg]
  ring

theorem cauchyRiemann_add_const (f : ℂ → ℂ) (c z : ℂ) :
    cauchyRiemann (fun w ↦ f w + c) z = cauchyRiemann f z := by
  simp only [cauchyRiemann, fderiv_add_const]

theorem cauchyRiemann_shift {u : ℂ} (hf : DifferentiableAt ℝ f (z + u)) :
    cauchyRiemann (fun w ↦ f (w + u)) z = cauchyRiemann f (z + u) := by
  have h : HasFDerivAt (fun w ↦ f (w + u)) (fderiv ℝ f (z + u)) z :=
    hf.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const u)
  rw [cauchyRiemann, h.fderiv, cauchyRiemann]

theorem cauchyRiemann_congr (h : f =ᶠ[𝓝 z] g) :
    cauchyRiemann f z = cauchyRiemann g z := by
  rw [cauchyRiemann, h.fderiv_eq, cauchyRiemann]

theorem continuous_cauchyRiemann (hf : ContDiff ℝ 1 f) :
    Continuous (cauchyRiemann f) := by
  have hc := hf.continuous_fderiv one_ne_zero
  unfold cauchyRiemann
  exact (hc.clm_apply continuous_const).sub (continuous_const.mul (hc.clm_apply continuous_const))

theorem cauchyRiemann_correction (c z : ℂ) :
    cauchyRiemann (imaginaryCorrection c) z = c := by
  rw [cauchyRiemann, (imaginaryCorrection c).hasFDerivAt.fderiv]
  simp [imaginaryCorrection]

theorem differentiableAt_sub_correction (hf : DifferentiableAt ℝ f z) {c : ℂ}
    (h : cauchyRiemann f z = c) :
    DifferentiableAt ℂ (fun w ↦ f w - imaginaryCorrection c w) z := by
  have hg := (imaginaryCorrection c).differentiableAt (x := z)
  apply (cauchyRiemann_eq_zero_iff (f := fun w ↦ f w - imaginaryCorrection c w) (hf.sub hg)).mp
  rw [cauchyRiemann_sub hf hg,
    cauchyRiemann_correction, h, sub_self]

end ComplexGeometry
