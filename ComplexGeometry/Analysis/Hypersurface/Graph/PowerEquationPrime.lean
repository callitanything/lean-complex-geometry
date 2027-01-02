module

public import ComplexGeometry.Analysis.Hypersurface.Graph.PowerEquation
import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedSupport
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ComplexGeometry.Analysis.Hypersurface.Reduced.GermSupport

/-!
# The vertical coordinate and the power equation have no common local factor
-/

public section

open Function Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {z : ℂ} {f : E → ℂ} {m : ℕ}

variable [FiniteDimensional ℂ E]

theorem isRelPrime_snd_powerEquation (hf : AnalyticAt ℂ f x)
    (hn : ∃ᶠ y in 𝓝 x, f y ≠ 0) (hm : 0 < m) (z : ℂ) :
    IsRelPrime (ofAnalyticAt (Prod.snd : E × ℂ → ℂ) (x := (x, z)) analyticAt_snd)
      (ofAnalyticAt _ (analyticAt_powerEquation hf m z)) := by
  by_cases hz : z = 0
  · subst z
    have hder : fderiv ℂ (Prod.snd : E × ℂ → ℂ) (x, 0) ≠ 0 := by
      intro h
      have he := congrArg (fun L : (E × ℂ) →L[ℂ] ℂ ↦ L (0, 1)) h
      simp [fderiv_snd] at he
    have hp := prime_germ_of_fderiv_ne_zero
      (analyticAt_snd : AnalyticAt ℂ (Prod.snd : E × ℂ → ℂ) (x, 0)) rfl hder
    apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hdiv
    have hzero := (dvd_germ_iff_eventually_zero analyticAt_snd
      (analyticAt_powerEquation hf m 0) hp).mp hdiv
    have ht : Tendsto (fun y : E ↦ (y, (0 : ℂ))) (𝓝 x) (𝓝 (x, (0 : ℂ))) :=
      (continuous_id.prodMk continuous_const).tendsto x
    have hzero' := ht.eventually hzero
    apply hn
    filter_upwards [hzero'] with y hy
    have he := hy rfl
    simpa [powerEquation, zero_pow hm.ne'] using he
  · have hu : IsUnit (ofAnalyticAt (Prod.snd : E × ℂ → ℂ)
        (x := (x, z)) analyticAt_snd) := by
      apply (SeveralComplexVariables.AnalyticGerm.isUnit_iff _).mpr
      exact hz
    exact hu.isRelPrime_left

end ComplexGeometry
