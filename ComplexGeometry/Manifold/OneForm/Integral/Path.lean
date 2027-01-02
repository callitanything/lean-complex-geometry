module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPeriod
public import ComplexGeometry.Manifold.OneForm.Integral.OneFormPullback

/-!
# Integration on smooth paths

Continuation through local primitives needs only continuity of a path.
On each smooth segment its endpoint difference is the ordinary integral
of the pulled-back form evaluated on the unit vector.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

theorem PrimitiveAlong.integral_eq_sub {a b : ℝ} (hab : a ≤ b) {f : ℝ → M}
    {γ : Icc a b → M} {U : Icc a b → ℝ}
    (h : α.PrimitiveAlong γ U) (hc : Continuous γ) (he : ∀ t : Icc a b, f t = γ t)
    (hf : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,E) ∞ f s) :
    (∫ t in a..b, α.coeff f t 1) = U ⟨b,right_mem_Icc.mpr hab⟩ - U ⟨a,left_mem_Icc.mpr hab⟩ := by
  have hl (t : ℝ) (ht : t ∈ Icc a b) : ∃ u, α.HasPrimitiveAt u (f t) ∧
      ∀ᶠ s in 𝓝 (⟨t,ht⟩ : Icc a b), U s = u (f s) := by
    obtain ⟨u,hu,hv⟩ := h ⟨t,ht⟩
    exact ⟨u,by rw [← he] at hu; exact hu,hv.mono fun s hs ↦ by rw [he,hs]⟩
  let V := IccExtend hab U
  have hv : Continuous V := continuous_IccExtend_iff.mpr (h.continuous hc)
  have he' (t : ℝ) (ht : t ∈ Icc a b) : V t = U ⟨t,ht⟩ := IccExtend_of_mem hab U ht
  rw [← he',← he']
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hv.continuousOn
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨u,hu,hu'⟩ := hl t ht'
    have hm := (hf t ht').self_of_nhds
    rw [hu.coeff_eq (hm.mdifferentiableAt (by simp))]
    have hd := (contMDiffAt_iff_contDiffAt.mp (hu.smooth.comp t hm)).differentiableAt (by simp)
    apply hd.hasFDerivAt.hasDerivAt.congr_of_eventuallyEq
    have hp : Tendsto (projIcc a b hab) (𝓝 t) (𝓝 (⟨t,ht'⟩ : Icc a b)) :=
      projIcc_of_mem hab ht' ▸ continuous_projIcc.continuousAt (x := t)
    filter_upwards [hp.eventually hu',Icc_mem_nhds ht.1 ht.2] with s hs hs'
    rw [projIcc_of_mem hab hs'] at hs
    exact (he' s hs').trans hs
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro t ht
    obtain ⟨u,hu,-⟩ := hl t ht
    have hd := contMDiffAt_iff_contDiffAt.mp (hu.smooth.comp t (hf t ht).self_of_nhds)
    have ha := (hd.fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq
      (hu.coeff_eventuallyEq (hf t ht))
    exact (ha.continuousAt.clm_apply continuousAt_const).continuousWithinAt

theorem IsPeriod.integral_eq {L : FirstHomology M →+ ℝ} (h : α.IsPeriod L)
    (γ : Path x x) {f : ℝ → M} (he : ∀ t : unitInterval, f t = γ t)
    (hf : ∀ t ∈ unitInterval, ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,E) ∞ f s) :
    (∫ t in (0 : ℝ)..1, α.coeff f t 1) = L (hurewicz x (.of (.mk γ))).toAdd := by
  obtain ⟨U,hU,he'⟩ := h x γ
  exact (hU.integral_eq_sub zero_le_one γ.continuous he hf).trans he'.symm

end RealOneForm

end ComplexGeometry
