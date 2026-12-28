module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic

/-!
# Removing the singularities of a quotient of one-variable analytic functions
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace ComplexGeometry

theorem eventuallyEq_fill {f g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x)
    (he : f =ᶠ[𝓝[≠] x] g) :
    g =ᶠ[𝓝 x] (fun z ↦ limUnder (𝓝[≠] z) f) := by
  have hh : ∀ᶠ y in 𝓝 x, y ≠ x → f y = g y := eventually_nhdsWithin_iff.mp he
  filter_upwards [hg.eventually_analyticAt, eventually_eventually_nhds.mpr hh] with y hy hy'
  have hyx : f =ᶠ[𝓝[≠] y] g := by
    by_cases h : y = x
    · exact h.symm ▸ he
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hy', eventually_ne_nhds h] with z hz hz'
    exact hz hz'
  exact ((hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hyx.symm).limUnder_eq.symm

theorem analyticAt_fill {f g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x)
    (he : f =ᶠ[𝓝[≠] x] g) :
    AnalyticAt ℂ (fun z ↦ limUnder (𝓝[≠] z) f) x :=
  hg.congr (eventuallyEq_fill hg he)

/-- The values at removable singularities are determined by the punctured germs. -/
def regularizedQuotient (f g : ℂ → ℂ) (x : ℂ) : ℂ :=
  limUnder (𝓝[≠] x) (f / g)

variable {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
  (hn : analyticOrderAt g x ≠ ⊤)

include hf hg hn

theorem analyticAt_regularizedQuotient (hle : analyticOrderAt g x ≤ analyticOrderAt f x) :
    AnalyticAt ℂ (regularizedQuotient f g) x ∧
    f =ᶠ[𝓝 x] regularizedQuotient f g * g := by
  obtain ⟨v,hv,hvn,he⟩ := hg.analyticOrderAt_ne_top.mp hn
  obtain ⟨u,hu,hd⟩ := (natCast_le_analyticOrderAt hf (n := analyticOrderNatAt g x)).mp
    (by rwa [Nat.cast_analyticOrderNatAt hn])
  have heq : f / g =ᶠ[𝓝[≠] x] u / v := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hd, he] with z hz hz' hn'
    rw [Pi.div_apply, hz, hz', smul_eq_mul, smul_eq_mul, Pi.div_apply]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hn'))
  have ha := hu.div hv hvn
  refine ⟨analyticAt_fill ha heq, ?_⟩
  have hh : (u / v) =ᶠ[𝓝 x] regularizedQuotient f g := eventuallyEq_fill ha heq
  filter_upwards [hh, hd, he, hv.continuousAt.eventually_ne hvn] with z hz hd' he' hvz
  rw [Pi.mul_apply, ← hz, Pi.div_apply, hd', he', smul_eq_mul, smul_eq_mul,
    mul_left_comm, div_mul_cancel₀ _ hvz]

theorem regularizedQuotient_ne_zero (he : analyticOrderAt g x = analyticOrderAt f x) :
    regularizedQuotient f g x ≠ 0 := by
  obtain ⟨ha,hd⟩ := analyticAt_regularizedQuotient hf hg hn he.le
  have h := analyticOrderAt_congr hd
  rw [analyticOrderAt_mul ha hg, ← he] at h
  apply ha.analyticOrderAt_eq_zero.mp
  exact ENat.add_left_injective_of_ne_top hn (h.symm.trans (zero_add _).symm)

end ComplexGeometry
