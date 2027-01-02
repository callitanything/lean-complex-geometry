module

import ComplexGeometry.Analysis.ZeroSet.DiscAvoidance
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Parallel displacement of a disk with isolated central intersection

The disk moves by varying its constant term. Approximation inside the
hypersurface lifts to the resulting family while keeping the disk
coordinate fixed.
-/

public section

open Filter Set
open scoped Topology

namespace ComplexGeometry

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {g : E → ℂ} {v x : E}

theorem frequently_translate_zeros_mem (hg : AnalyticAt ℂ g x)
    (hi : ∀ᶠ z : ℂ in 𝓝[≠] 0, g (z • v + x) ≠ 0)
    {G : Set E} (ho : IsOpen G)
    (hd : ∀ᶠ y in 𝓝 x, g y = 0 → y ∈ closure ({p | g p = 0} ∩ G)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ᶠ b in 𝓝 x,
      ∀ z ∈ ball (0 : ℂ) r, g (z • v + b) = 0 → z • v + b ∈ G := by
  have hl : Continuous (fun z : ℂ ↦ z • v + x) := by fun_prop
  have hl0 : Tendsto (fun z : ℂ ↦ z • v + x) (𝓝 0) (𝓝 x) := by
    have h := (hl.continuousAt : ContinuousAt (fun z : ℂ ↦ z • v + x) 0)
    change Tendsto (fun z : ℂ ↦ z • v + x) (𝓝 0) (𝓝 (0 • v + x)) at h
    simpa only [zero_smul, zero_add] using h
  have hi' : ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → g (z • v + x) ≠ 0 :=
    eventually_nhdsWithin_iff.mp hi
  have ha : ∀ᶠ z : ℂ in 𝓝 0, AnalyticAt ℂ g (z • v + x) := by
    exact hl0.eventually hg.eventually_analyticAt
  have hd' : ∀ᶠ z : ℂ in 𝓝 0, ∀ᶠ y in 𝓝 (z • v + x),
      g y = 0 → y ∈ closure ({p | g p = 0} ∩ G) :=
    hl0.eventually (eventually_eventually_nhds.mpr hd)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hi'.and (ha.and hd'))
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ)] with r hr hrδ
  let F : E × ℂ → ℂ := fun p ↦ g (p.2 • v + p.1)
  have hz (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : z ∈ ball (0 : ℂ) δ := by
    exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) hrδ)
  have hF (b : E) (z : ℂ) (hg' : AnalyticAt ℂ g (z • v + b)) :
      AnalyticAt ℂ F (b, z) := by
    exact hg'.comp_of_eq ((analyticAt_snd.smul analyticAt_const).add analyticAt_fst) rfl
  have hslice (z : ℂ) (hz' : z ∈ closedBall (0 : ℂ) r) :
      AnalyticAt ℂ (fun z ↦ F (x, z)) z := by
    exact (hball (hz z hz')).2.1.comp_of_eq
      ((analyticAt_id.smul analyticAt_const).add analyticAt_const) rfl
  have hdisc : IsWeierstrassDisc (fun z ↦ F (x,z)) 0 r := by
    refine ⟨hr, hslice, ?_⟩
    intro z hz'
    have hz0 : z ≠ 0 := sphere_disjoint_ball.ne_of_mem hz' (mem_ball_self hr)
    exact (hball (hz z (sphere_subset_closedBall hz'))).1 hz0
  have hfa : ∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ F (x,z) := by
    intro z hz'
    exact hF x z (hball (hz z hz')).2.1
  have hdb : ∀ᶠ b in 𝓝 x, ∀ z ∈ closedBall (0 : ℂ) r,
      g (z • v + b) = 0 → z • v + b ∈ closure ({p | g p = 0} ∩ G) := by
    apply (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually
    intro z hz'
    have hh := (hball (hz z hz')).2.2
    have hc : Continuous (fun p : E × ℂ ↦ p.2 • v + p.1) := by fun_prop
    exact (hc.continuousAt : ContinuousAt (fun p : E × ℂ ↦ p.2 • v + p.1) (x,z)).eventually hh
  let T : Set (E × ℂ) := {p | p.2 • v + p.1 ∈ G}
  have hT : IsOpen T := ho.preimage (by fun_prop)
  have hclose : ∀ᶠ b in 𝓝 x, ∀ z ∈ ball (0 : ℂ) r, F (b,z) = 0 →
      (b,z) ∈ closure ({p | F p = 0} ∩ T) := by
    filter_upwards [hdb] with b hb z hz' hz0
    let k : E → E × ℂ := fun y ↦ (y - z • v, z)
    have hk : Continuous k := by fun_prop
    have hm : MapsTo k ({p | g p = 0} ∩ G) ({p | F p = 0} ∩ T) := by
      intro y hy
      change g (z • v + (y - z • v)) = 0 ∧ z • v + (y - z • v) ∈ G
      simpa [add_comm] using hy
    have hh := map_mem_closure hk (hb z (ball_subset_closedBall hz') hz0) hm
    simpa [k, add_comm] using hh
  simpa [F, T] using hdisc.frequently_zeros_mem hfa hT hclose

end ComplexGeometry
