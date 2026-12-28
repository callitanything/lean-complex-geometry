/-
The elimination identity on representatives is adapted from lean-SCV,
SeveralComplexVariables/AnalyticGerm/RelativePrimality.lean.
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under the Apache 2.0 license, see vendor/LICENSE-lean-SCV.
Here persistence of zeros yields separation on the hypersurface.
-/
module

public import SeveralComplexVariables.AnalyticGerm.RelativePrimality
import ComplexGeometry.Analysis.ZeroSet.PersistenceOfZeros
import ComplexGeometry.Analysis.Hypersurface.Reduced.LocalGermEquiv
import ComplexGeometry.Analysis.Coordinate.RegularAxis

/-!
# Separating relatively prime analytic germs

If two germs are relatively prime, the second is nonzero at some zeros
of the first arbitrarily close to any zero of the first. This conclusion
also applies to a singular hypersurface.
-/

public section

open Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem frequently_zero_and_ne_zero_of_order {f g : E × ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (h0 : f 0 = 0)
    (hr : IsRelPrime (ofAnalyticAt f hf) (ofAnalyticAt g hg))
    {d : ℕ} (hd : analyticOrderAt (fun z : ℂ ↦ f (0, z)) 0 = d) :
    ∃ᶠ y in 𝓝 (0 : E × ℂ), f y = 0 ∧ g y ≠ 0 := by
  have horder : orderInLastVariable (ofAnalyticAt f hf) = d := by
    simpa only [orderInLastVariable_ofAnalyticAt] using hd
  obtain ⟨H, hH, A, B, hcomb⟩ := exists_base_combination_of_isRelPrime horder hr
  obtain ⟨hfun, hha, rfl⟩ := exists_rep H
  obtain ⟨afun, haa, rfl⟩ := exists_rep A
  obtain ⟨bfun, hba, rfl⟩ := exists_rep B
  change ofAnalyticAt (fun y : E × ℂ ↦ hfun y.1) (hha.comp_of_eq analyticAt_fst rfl) =
    ofAnalyticAt (fun y ↦ afun y * f y + bfun y * g y) ((haa.mul hf).add (hba.mul hg)) at hcomb
  have heq : ∀ᶠ y : E × ℂ in 𝓝 0, hfun y.1 = afun y * f y + bfun y * g y :=
    ofAnalyticAt_eq_iff.mp hcomb
  have hslice : ¬ (fun z : ℂ ↦ f (0, z)) =ᶠ[𝓝 0] 0 := by
    intro hz
    have ht := analyticOrderAt_eq_top.mpr hz
    rw [hd] at ht
    exact ENat.natCast_ne_top d ht
  have hfrequent : ∃ᶠ w in 𝓝 (0 : E), hfun w ≠ 0 := by
    apply Filter.not_eventually.mp
    exact (ofAnalyticAt_ne_zero_iff hha).mp hH
  apply Filter.frequently_iff.mpr
  intro U hU
  have hU' : U ∩ {y | hfun y.1 = afun y * f y + bfun y * g y} ∈ 𝓝 (0 : E × ℂ) :=
    inter_mem hU heq
  have hp := eventually_exists_zero_snd_of_nonzero_germ hf h0 hslice hU'
  obtain ⟨w, hwne, z, hzU, hzf⟩ := (hfrequent.and_eventually hp).exists
  refine ⟨(w, z), hzU.1, hzf, ?_⟩
  intro hz
  apply hwne
  simpa [hzf, hz] using hzU.2

/-- A relatively prime germ cannot vanish along the whole local hypersurface. -/
theorem frequently_zero_and_ne_zero {x : E} {f g : E → ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (h0 : f x = 0)
    (hr : IsRelPrime (ofAnalyticAt f hf) (ofAnalyticAt g hg)) :
    ∃ᶠ y in 𝓝 x, f y = 0 ∧ g y ≠ 0 := by
  classical
  by_cases hzero : ofAnalyticAt f hf = 0
  · have hgx : g x ≠ 0 := by
      simpa only [hzero, isRelPrime_zero_left, AnalyticGerm.isUnit_iff, eval_ofAnalyticAt] using hr
    apply Filter.frequently_iff.mpr
    intro U hU
    exact ⟨x, mem_of_mem_nhds hU, h0, hgx⟩
  obtain ⟨P, e, d, hd⟩ := exists_regular_axis hf h0 hzero
  let φ : P × ℂ → E := fun z ↦ x + e z
  let ψ : E → P × ℂ := fun y ↦ e.symm (y - x)
  have hφ : AnalyticAt ℂ φ 0 := analyticAt_const.add (e.analyticAt 0)
  have hφ0 : φ 0 = x := by simp [φ]
  have hψ : AnalyticAt ℂ ψ x := by
    apply (e.symm.analyticAt (x - x)).comp_of_eq
      (analyticAt_id.sub analyticAt_const)
    rfl
  have hl : ∀ᶠ z in 𝓝 0, ψ (φ z) = z := by
    filter_upwards with z
    simp [φ, ψ]
  have hr' : ∀ᶠ y in 𝓝 x, φ (ψ y) = y := by
    filter_upwards with y
    simp [φ, ψ]
  obtain ⟨q, hq⟩ := exists_localGermEquiv hφ hψ hφ0 hl hr'
  have hfφ : AnalyticAt ℂ (f ∘ φ) 0 := hf.comp_of_eq hφ hφ0
  have hgφ : AnalyticAt ℂ (g ∘ φ) 0 := hg.comp_of_eq hφ hφ0
  have hrel : IsRelPrime (ofAnalyticAt (f ∘ φ) hfφ) (ofAnalyticAt (g ∘ φ) hgφ) := by
    have hqrel : IsRelPrime (q (ofAnalyticAt f hf)) (q (ofAnalyticAt g hg)) :=
      IsRelPrime.of_map q.symm (by simpa only [AlgEquiv.symm_apply_apply] using hr)
    simpa only [hq] using hqrel
  have hf0 : (f ∘ φ) 0 = 0 := by simpa [Function.comp_def, hφ0] using h0
  have horder : analyticOrderAt (fun z : ℂ ↦ (f ∘ φ) (0, z)) 0 = d := by
    simpa [φ, Function.comp_def] using hd
  have hfreq := frequently_zero_and_ne_zero_of_order hfφ hgφ hf0 hrel horder
  have ht : Tendsto φ (𝓝 0) (𝓝 x) := by
    rw [← hφ0]
    exact hφ.continuousAt.tendsto
  exact ht.frequently hfreq

end ComplexGeometry
