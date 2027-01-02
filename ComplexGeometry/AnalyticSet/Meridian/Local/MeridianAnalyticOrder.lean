module

import ComplexGeometry.AnalyticSet.Meridian.Local.MeridianWinding
public import ComplexGeometry.AnalyticSet.Meridian.Local.Basic
public import ComplexGeometry.Topology.Winding.Period
public import Mathlib.Analysis.Analytic.Order

/-!
# The winding of a positive meridian for an analytic germ
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Singular

variable {X : Type} [TopologicalSpace X] (g : C(X, ℂ)) (hg : ∀ x, g x ≠ 0)
  (j : C(UpperDisc.disc, X)) {w : ℂ → ℂ}

theorem Singular.Winding.periods_meridian_eq_order
    (hw : AnalyticAt ℂ w 0) (ht : analyticOrderAt w 0 ≠ ⊤)
    (he : ∀ z, g (j z) = w z.val) :
    Winding.periods g hg (UpperDisc.meridian j) = (analyticOrderNatAt w 0 : ℤ) := by
  have hev := Winding.eventually_turn_eq_order hw ht
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, ⟨_, _, hturn⟩, hrlt, hrpos⟩ := (hev.and (hlt.and hpos)).exists
  let p : Path (1 : Circle) 1 := {
    toFun := fun u ↦ Circle.exp (2 * Real.pi * u)
    continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)
    source' := by simp
    target' := by
      apply Subtype.ext
      simp [Circle.coe_exp, Complex.exp_two_pi_mul_I] }
  have hp : ∀ u, p u = Circle.exp (2 * Real.pi * u) := fun _ ↦ rfl
  rw [UpperDisc.meridian_eq_map_circleAt hrpos hrlt j p hp, Winding.periods_map,
    Winding.periods_hurewicz]
  have hfun : ((g.comp (j.comp (UpperDisc.circleAt hrpos hrlt))) ∘ p) =
      (fun t : unitInterval ↦ w (Winding.roundMap 0 r (Circle.exp (2 * Real.pi * t)))) := by
    funext t
    change g (j (UpperDisc.circleAt hrpos hrlt (p t))) = _
    rw [he, hp t]
    rfl
  rw [hfun]
  exact hturn

end ComplexGeometry
