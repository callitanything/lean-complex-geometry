module

import ComplexGeometry.Manifold.Function.RealMaximum
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A maximum principle for a squared modulus with a harmonic correction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ComplexConjugate

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

private theorem tangent_re (z w v : ℂ) :
    (conj z * w + Complex.I * v).re =
      ‖w‖ ^ 2 / 2 - v.im + ‖z‖ ^ 2 / 2 - ‖w - z‖ ^ 2 / 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
  ring

/-- At a maximum of the corrected squared norm the complex supporting
linear function attains a maximum of its real part. -/
theorem eq_of_square_im_max [PreconnectedSpace X] {g f : X → ℂ}
    (hg : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ) g) (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ) f)
    (x : X) (hm : ∀ y, ‖g y‖ ^ 2 / 2 - (f y).im ≤ ‖g x‖ ^ 2 / 2 - (f x).im) (y : X) :
    g y = g x ∧ f y = f x := by
  let H := fun t ↦ conj (g x) * g t + Complex.I * f t
  have hH : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ) H :=
    fun z ↦ (mdifferentiableAt_const.mul (hg z)).add (mdifferentiableAt_const.mul (hf z))
  have hmax (t : X) : (H t).re ≤ (H x).re := by
    simp only [H, tangent_re, sub_self, norm_zero]
    nlinarith [hm t, sq_nonneg ‖g t - g x‖]
  have he := eq_of_real_part_max hH x hmax y
  have hz := congrArg Complex.re he
  simp only [H, tangent_re, sub_self, norm_zero] at hz
  have hu : ‖g y - g x‖ = 0 := by nlinarith [hm y]
  have hv := sub_eq_zero.mp (norm_eq_zero.mp hu)
  change conj (g x) * g x + Complex.I * f x = conj (g x) * g y + Complex.I * f y at he
  rw [hv] at he
  exact ⟨hv, mul_left_cancel₀ Complex.I_ne_zero (add_left_cancel he).symm⟩

end ComplexGeometry
