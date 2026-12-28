module

public import TauCeti.Analysis.Contour.Residue.Basic
import Mathlib.Analysis.Calculus.DSlope

/-!
# Residue of a quotient with a simple zero in its denominator
-/

public section

open Filter
open scoped Topology

namespace ComplexGeometry

theorem residue_of_simple_denominator {f g h : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) (hg0 : g a = 0) (hd : deriv g a ≠ 0)
    (he : h =ᶠ[𝓝[≠] a] fun z ↦ f z / g z) :
    TauCeti.Contour.residue h a = f a / deriv g a := by
  have hh : AnalyticAt ℂ (fun z ↦ f z / dslope g a z) a :=
    hf.div (hg.dslope a) (by rwa [dslope_same])
  have he' : h =ᶠ[𝓝[≠] a] fun z ↦ (z - a) ^ (-1 : ℤ) • (f z / dslope g a z) := by
    filter_upwards [he] with z hz
    have hez := sub_smul_dslope g a z
    rw [hg0, sub_zero, smul_eq_mul] at hez
    rw [hz, zpow_neg_one, smul_eq_mul, ← hez, div_mul_eq_div_div_swap, inv_mul_eq_div]
  simpa [dslope_same] using TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul
    (le_refl (-1 : ℤ)) hh he'

end ComplexGeometry
