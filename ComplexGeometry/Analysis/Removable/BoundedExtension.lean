module

import ComplexGeometry.Analysis.Removable.DiscRemovable
import ComplexGeometry.Analysis.Disc.Root.DiscStability
import ComplexGeometry.Analysis.ZeroSet.DirectionGerm
import ComplexGeometry.Analysis.Preparation.WeierstrassPreparation
import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Riemann extension across a local analytic hypersurface

Use a line on which the defining function is not identically zero.
The Cauchy integral on a fixed small circle varies analytically with
its center, even when zeros of the defining function split.
-/

public section

open Filter Set
open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {g f : E → ℂ} {x : E} {C : ℝ}

theorem exists_analyticAt_extension_of_bounded (hg : AnalyticAt ℂ g x)
    (hf : ∀ᶠ y in 𝓝 x, g y ≠ 0 → AnalyticAt ℂ f y ∧ ‖f y‖ ≤ C) :
    ∃ F : E → ℂ, AnalyticAt ℂ F x ∧ ∀ᶠ y in 𝓝 x, g y ≠ 0 → F y = f y := by
  by_cases hn : ¬ g =ᶠ[𝓝 x] 0
  · obtain ⟨v, hv⟩ := exists_line_ne_zero_of_germ hg ((ofAnalyticAt_ne_zero_iff hg).mpr hn)
    let k : E × ℂ → E := fun p ↦ p.1 + p.2 • v
    let G : E × ℂ → ℂ := fun p ↦ g (k p)
    have hk : AnalyticAt ℂ k (x,0) := analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
    have hk0 : k (x,0) = x := by simp [k]
    have hG : AnalyticAt ℂ G (x,0) := hg.comp_of_eq hk hk0
    have hne : analyticOrderAt (fun z ↦ G (x,z)) 0 ≠ ⊤ := by
      intro ht
      apply hv
      exact analyticOrderAt_eq_top.mp ht
    have hY : ∀ᶠ p in 𝓝 (x,0), g (k p) ≠ 0 →
        AnalyticAt ℂ f (k p) ∧ ‖f (k p)‖ ≤ C := by
      have ht : Tendsto k (𝓝 (x,0)) (𝓝 x) := by
        have ht0 : Tendsto k (𝓝 (x,0)) (𝓝 (k (x,0))) := hk.continuousAt
        simpa only [hk0] using ht0
      exact ht.eventually hf
    obtain ⟨r, h, ha, hzeros, hbound⟩ := exists_weierstrassDisc hG hne hY
    let F : E × ℂ → ℂ := fun p ↦ f (k p)
    have hFa : ∀ z ∈ sphere (0 : ℂ) r, AnalyticAt ℂ F (x,z) := by
      intro z hz
      have hboundary := h.boundary z hz
      have hprop := hbound.self_of_nhds z (sphere_subset_closedBall hz) hboundary
      have hkz : AnalyticAt ℂ k (x,z) := analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
      exact hprop.1.comp hkz
    let H : E → ℂ := fun b ↦ discCauchy (fun z ↦ F (b,z)) 0 r 0
    have hH : AnalyticAt ℂ H x := by
      have hh := analyticAt_discCauchy hFa (mem_ball_self h.pos)
      exact hh.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    refine ⟨H, hH, ?_⟩
    filter_upwards [h.eventually (fun _ ↦ rfl) ha, hbound] with b hb hboundb hbne
    have hb0 : G (b,0) ≠ 0 := by simpa [G, k] using hbne
    have hf' : ∀ z ∈ closedBall (0 : ℂ) r, G (b,z) ≠ 0 →
        AnalyticAt ℂ (fun z ↦ F (b,z)) z ∧ ‖F (b,z)‖ ≤ C := by
      intro z hz hz0
      have hh := hboundb z hz hz0
      have hl : AnalyticAt ℂ (fun z : ℂ ↦ b + z • v) z :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hfb : AnalyticAt ℂ f (b + z • v) := hh.1
      have han : AnalyticAt ℂ (fun z : ℂ ↦ f (b + z • v)) z := hfb.comp (f := fun t : ℂ ↦ b + t • v) hl
      exact ⟨han, hh.2⟩
    have hh := hb.cauchy_eq_of_bounded hf' (mem_ball_self hb.pos) hb0
    simpa [H, F, k] using hh
  · push Not at hn
    refine ⟨0, analyticAt_const, ?_⟩
    filter_upwards [hn] with y hy hne
    exact (hne hy).elim

end ComplexGeometry
