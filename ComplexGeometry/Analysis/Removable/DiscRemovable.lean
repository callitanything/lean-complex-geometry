module

public import ComplexGeometry.Analysis.Preparation.DiscCauchy
public import ComplexGeometry.Analysis.Disc.Trace.DiscZeros
public import ComplexGeometry.Analysis.Removable.RemovableQuotient
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Recovering a bounded analytic function off the zeros of a disk

The disk may contain any finite number of exceptional points.
The continuous values used in the Cauchy integral are prescribed
only on its boundary.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open Metric

variable {g f : ℂ → ℂ} {x c : ℂ} {r C : ℝ}

theorem analyticAt_fill_of_bounded
    (h : ∀ᶠ z in 𝓝[≠] x, AnalyticAt ℂ f z ∧ ‖f z‖ ≤ C) :
    AnalyticAt ℂ (fun y ↦ limUnder (𝓝[≠] y) f) x := by
  classical
  have hh : ∀ᶠ z in 𝓝 x, z ≠ x → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ C :=
    eventually_nhdsWithin_iff.mp h
  let S : Set ℂ := {z | z ≠ x → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ C}
  have hS : S ∈ 𝓝 x := hh
  have hd : DifferentiableOn ℂ f (S \ {x}) := by
    intro z hz
    exact ((hz.1 hz.2).1.differentiableAt).differentiableWithinAt
  have hb : BddAbove (norm ∘ f '' (S \ {x})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hz.1 hz.2).2
  have hdiff := Complex.differentiableOn_update_limUnder_of_bddAbove hS hd hb
  have ha : AnalyticAt ℂ (Function.update f x (limUnder (𝓝[≠] x) f)) x :=
    hdiff.analyticAt hS
  apply analyticAt_fill ha
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (Function.update_of_ne hz _ _).symm

theorem IsWeierstrassDisc.cauchy_eq_of_bounded (hg : IsWeierstrassDisc g c r)
    (hf : ∀ z ∈ closedBall c r, g z ≠ 0 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ C)
    (hx : x ∈ ball c r) (hn : g x ≠ 0) : discCauchy f c r x = f x := by
  let F : ℂ → ℂ := fun y ↦ limUnder (𝓝[≠] y) f
  have hF : AnalyticOnNhd ℂ F (closedBall c r) := by
    intro z hz
    by_cases hnz : g z ≠ 0
    · exact analyticAt_fill (hf z hz hnz).1 .rfl
    · have hz0 : g z = 0 := not_not.mp hnz
      have hzball : z ∈ ball c r := hg.mem_ball_of_mem_zeros (hg.mem_zeros.mpr ⟨hz, hz0⟩)
      have hne : ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 :=
        (hg.analytic z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
          (fun he ↦ hg.order_ne_top hz (analyticOrderAt_eq_top.mpr he))
      have hball : ∀ᶠ y in 𝓝[≠] z, y ∈ closedBall c r :=
        (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hzball))
      apply analyticAt_fill_of_bounded
      filter_upwards [hne, hball] with y hy hyball
      exact hf y hyball hy
  have hb : EqOn f F (sphere c r) := by
    intro z hz
    have ha := (hf z (sphere_subset_closedBall hz) (hg.boundary z hz)).1
    exact (eventuallyEq_fill ha (.rfl : f =ᶠ[𝓝[≠] z] f)).self_of_nhds
  rw [discCauchy_congr hg.pos.le hb x, discCauchy_eq hF hx]
  have ha := (hf x (ball_subset_closedBall hx) hn).1
  exact ((eventuallyEq_fill ha (.rfl : f =ᶠ[𝓝[≠] x] f)).self_of_nhds).symm

end ComplexGeometry
