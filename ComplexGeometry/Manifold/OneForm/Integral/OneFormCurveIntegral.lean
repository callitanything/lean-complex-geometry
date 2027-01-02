module

public import ComplexGeometry.Manifold.OneForm.Integral.OneFormPullback
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

/-!
# Curve integrals in a parameter domain

A form pulled back to a normed space can be integrated using the
Mathlib curve integral, with the same value as the ordinary interval
integral along the composite. The parameterization only needs to be
smooth at points of the curve.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

open MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : F}

theorem coeff_comp_deriv (α : RealOneForm E M) {g : F → M} {f : ℝ → F} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,E) g (f t)) (hf : DifferentiableAt ℝ f t) :
    α.coeff (g ∘ f) t 1 = α.coeff g (f t) (deriv f t) := by
  unfold coeff RealOneForm.pullback
  rw [mfderiv_comp t hg hf.mdifferentiableAt,mfderiv_eq_fderiv]
  rfl

theorem curveIntegral_coeff (α : RealOneForm E M) (γ : Path a b) {g : F → M} {f : ℝ → F}
    (hg : ∀ t : unitInterval, MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,E) g (γ t))
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f t) (he : ∀ t : unitInterval, f t = γ t) :
    curveIntegral (α.coeff g) γ = ∫ t in (0 : ℝ)..1, α.coeff (g ∘ f) t 1 := by
  rw [curveIntegral_eq_intervalIntegral_deriv]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' := Ioo_subset_Icc_self ht
  have hp : γ.extend =ᶠ[𝓝 t] f := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (γ.extend_apply hs).trans (he ⟨s,hs⟩).symm
  have hm : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,E) g (f t) := by
    simpa only [he ⟨t,ht'⟩] using hg ⟨t,ht'⟩
  rw [hp.eq_of_nhds,hp.deriv_eq,α.coeff_comp_deriv hm (hf t ht)]

end RealOneForm

end ComplexGeometry
