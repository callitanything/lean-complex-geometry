module

import ComplexGeometry.Analysis.Removable.RegularizedQuotient
public import TauCeti.Analysis.Contour.Residue.Basic

/-!
# The residue of two quotients with possibly coincident simple poles
-/

public section

open Filter
open scoped Topology

namespace ComplexGeometry

variable {a : ℂ} {r s t d e k u : ℂ → ℂ}

theorem residue_of_sub_quotients (hk : AnalyticAt ℂ k a)
    (hr : AnalyticAt ℂ r a) (hs : AnalyticAt ℂ s a) (ht : AnalyticAt ℂ t a)
    (hd : AnalyticAt ℂ d a) (he : AnalyticAt ℂ e a)
    (hd' : d a = 0 → deriv d a ≠ 0) (he' : e a = 0 → deriv e a ≠ 0)
    (hu : ∀ᶠ z in 𝓝 a, d z ≠ 0 → e z ≠ 0 → u z = k z * (r z / d z - s z / e z - t z)) :
    TauCeti.Contour.residue u a =
      (if d a = 0 then k a * r a / deriv d a else 0) -
      (if e a = 0 then k a * s a / deriv e a else 0) := by
  obtain ⟨R,hR,hRa,hRz⟩ := exists_regularized_quotient hr hd hd'
  obtain ⟨S,hS,hSa,hSz⟩ := exists_regularized_quotient hs he he'
  let g := fun z ↦ k z * (R z - S z - (z - a) * t z)
  have hg : AnalyticAt ℂ g a :=
    hk.fun_mul ((hR.fun_sub hS).fun_sub ((analyticAt_id.fun_sub analyticAt_const).fun_mul ht))
  have hx : u =ᶠ[𝓝[≠] a] fun z ↦ (z - a) ^ (-1 : ℤ) • g z := by
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds,hRz,hSz,eventually_mem_nhdsWithin]
      with z hz hd he hn
    have hn' : z - a ≠ 0 := sub_ne_zero.mpr hn
    rw [hz hd.1 he.1,zpow_neg_one,smul_eq_mul,inv_mul_eq_div, eq_div_iff hn']
    unfold g
    rw [hd.2,he.2]
    ring
  have h := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (le_refl (-1 : ℤ)) hg hx
  simpa [g,hRa,hSa,mul_sub,mul_ite,mul_div_assoc] using h

end ComplexGeometry
