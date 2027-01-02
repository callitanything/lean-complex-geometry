module

import ComplexGeometry.Analysis.Hypersurface.Extremum.IsolatedDiscMaximum
import ComplexGeometry.Analysis.Hypersurface.Extremum.ImaginaryMinimum
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ComplexGeometry.Analysis.ZeroSet.LineZeros

/-!
# The minimum principle at singular points of a hypersurface
-/

public section

open Filter Function Set Metric
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ}

theorem eventually_eq_one_on_zeroSet (hf : AnalyticAt ℂ f x) (hx : f x = 0)
    (hn : ¬ f =ᶠ[𝓝 x] 0) (hg : AnalyticAt ℂ g x) (he : g x = 1)
    (hm : ∀ᶠ y in 𝓝 x, f y = 0 → ‖g y‖ ≤ 1) :
    ∀ᶠ y in 𝓝 x, f y = 0 → g y = 1 := by
  obtain ⟨Q, e, _, hi⟩ := exists_isolated_direction hf hx hn
  let l : Q × ℂ → E := fun q ↦ x + e q
  have hl0 : l (0, 0) = x := by simp [l]
  have hl : Continuous l := continuous_const.add e.continuous
  have hF : AnalyticAt ℂ (f ∘ l) (0, 0) :=
    hf.comp_of_eq (analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)) hl0
  have hG : AnalyticAt ℂ (g ∘ l) (0, 0) :=
    hg.comp_of_eq (analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)) hl0
  have hF0 : (f ∘ l) (0, 0) = 0 := by simpa only [Function.comp_apply, hl0] using hx
  have hG0 : (g ∘ l) (0, 0) = 1 := by simpa only [Function.comp_apply, hl0] using he
  have hM : ∀ᶠ q in 𝓝 ((0 : Q), (0 : ℂ)), (f ∘ l) q = 0 → ‖(g ∘ l) q‖ ≤ 1 := by
    have ht : Tendsto l (𝓝 ((0 : Q), (0 : ℂ))) (𝓝 x) := by
      simpa only [hl0] using hl.tendsto ((0 : Q), (0 : ℂ))
    exact ht.eventually hm
  have H := eventually_eq_one_of_isolated_slice hF hG hF0 hi hG0 hM
  have hback : Tendsto (fun y ↦ e.symm (y - x)) (𝓝 x) (𝓝 ((0 : Q), (0 : ℂ))) := by
    have hh := (e.symm.continuous.comp (continuous_id.sub continuous_const)).tendsto x
        (f := fun y ↦ e.symm (y - x))
    change Tendsto _ _ (𝓝 (0 : Q × ℂ))
    simpa only [sub_self, map_zero] using hh
  filter_upwards [hback.eventually H] with y hy hfy
  have hly : l (e.symm (y - x)) = y := by simp [l]
  exact (by simpa only [Function.comp_apply, hly] using hy (by simpa only [Function.comp_apply, hly] using hfy))

theorem eventually_eq_of_im_min_on_zeroSet (hf : AnalyticAt ℂ f x) (hx : f x = 0)
    (hn : ¬ f =ᶠ[𝓝 x] 0) (hg : AnalyticAt ℂ g x)
    (hm : ∀ᶠ y in 𝓝 x, f y = 0 → (g x).im ≤ (g y).im) :
    ∀ᶠ y in 𝓝 x, f y = 0 → g y = g x := by
  exact eventually_eq_of_im_min_of_norm
    (Z := {y | f y = 0}) (fun k hk hkx hb ↦ eventually_eq_one_on_zeroSet hf hx hn hk hkx hb)
    hg hm

end ComplexGeometry
