module

import ComplexGeometry.Analysis.ZeroSet.LineAvoidance
public import ComplexGeometry.Topology.Period.Path.LocalPeriodTest
import ComplexGeometry.Topology.FiberBundle.Transport.HomologyFamilies
import ComplexGeometry.AnalyticSet.Meridian.Local.MeridianWinding
public import ComplexGeometry.AnalyticSet.Meridian.Local.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Testing a period after displacing a straight disk

The initial disk may pass through a singular point. On a small circle
its homology map is unchanged by a small displacement. A displacement
can be chosen so that all intersections inside the circle lie where the
period already vanishes locally.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric
open Singular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {g : E → ℂ} {v x : E}

variable {X : Type} {R : Type*} [TopologicalSpace X] [AddCommGroup R] {U : Opens X}
  {L : FirstHomology U →+ R} {f : E → X} {W : Set E}

theorem HasPeriodPotential.zero_on_displaced_disk (hp : HasPeriodPotential L)
    (hw : W ∈ 𝓝 x) (hf : ContinuousOn f W)
    (hg : AnalyticAt ℂ g x) (he : ∀ᶠ y in 𝓝 x, f y ∈ U ↔ g y ≠ 0)
    {G : Set E} (ho : IsOpen G)
    (hd : ∀ᶠ y in 𝓝 x, g y = 0 → y ∈ closure ({p | g p = 0} ∩ G))
    (hs : ∀ y ∈ G, LocallyZeroPeriodAt (U : Set X) L (f y))
    (j : C(UpperDisc.disc, U)) (hj : ∀ z, (j z).val = f (z.val • v + x)) :
    L (UpperDisc.meridian j) = 0 := by
  have hl : Continuous (fun z : ℂ ↦ z • v + x) := by fun_prop
  have hl0 : Tendsto (fun z : ℂ ↦ z • v + x) (𝓝 0) (𝓝 x) := by
    have hh := (hl.continuousAt : ContinuousAt (fun z : ℂ ↦ z • v + x) 0)
    change Tendsto (fun z : ℂ ↦ z • v + x) (𝓝 0) (𝓝 (0 • v + x)) at hh
    simpa only [zero_smul, zero_add] using hh
  have hi : ∀ᶠ z : ℂ in 𝓝[≠] 0, g (z • v + x) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, (hl0.eventually he).filter_mono nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hz hez hzb
    apply hez.mp
    let w : UpperDisc.disc := ⟨z, hz, by simpa [mem_ball_zero_iff] using hzb⟩
    rw [← hj w]
    exact (j w).property
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hw (he.and hg.eventually_analyticAt))
  have hsmall := hl0.eventually (hOo.mem_nhds hxO)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  have hfreq := frequently_translate_zeros_mem hg hi ho hd
  have hrsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < δ ∧ r < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ),
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)] with r hr hrd hr1
    exact ⟨hr, hrd, hr1⟩
  obtain ⟨ρ, hρ, hρpos, hρδ, hρone⟩ := (hfreq.and hrsmall).exists
  let r : ℝ := ρ / 2
  have hr : 0 < r := half_pos hρpos
  have hrρ : r < ρ := half_lt_self hρpos
  have hrone : r < 1 := lt_trans hrρ hρone
  let q : C(Circle, ℂ) := Winding.roundMap 0 r
  have hq (z : Circle) : q z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball, Winding.dist_roundMap 0 hr]
    exact hrρ
  have hqO (z : Circle) : q z • v + x ∈ O := by
    apply hball
    rw [mem_ball, Winding.dist_roundMap 0 hr]
    exact lt_trans hrρ hρδ
  let K : Set (E × Circle) := {p | q p.2 • v + p.1 ∈ O}
  have hKopen : IsOpen K := hOo.preimage (by fun_prop)
  have hK (z : Circle) : K ∈ 𝓝 (x,z) := hKopen.mem_nhds (hqO z)
  let H : E × Circle → X := fun p ↦ f (q p.2 • v + p.1)
  have hH : ContinuousOn H K := by
    apply (hf.mono (fun y hy ↦ (hO hy).1)).comp
      (show ContinuousOn (fun p : E × Circle ↦ q p.2 • v + p.1) K from (by fun_prop : Continuous _).continuousOn)
    exact fun p hp ↦ hp
  let j0 : C(Circle, U) := j.comp (UpperDisc.circleAt hr hrone)
  have hj0 (z : Circle) : (j0 z).val = H (x,z) := by
    change (j (UpperDisc.circleAt hr hrone z)).val = f (q z • v + x)
    exact hj _
  have hfamily := FirstHomology.eventually_map_eq_of_compact hK hH j0 hj0
  have hdisk : ∀ᶠ b in 𝓝 x, ∀ z ∈ closedBall (0 : ℂ) ρ, z • v + b ∈ O := by
    apply (isCompact_closedBall (0 : ℂ) ρ).eventually_forall_of_forall_eventually
    intro z hz
    have hzO : z • v + x ∈ O := hball (by
      exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) hρδ))
    have hc : Continuous (fun p : E × ℂ ↦ p.2 • v + p.1) := by fun_prop
    exact (hc.continuousAt : ContinuousAt (fun p : E × ℂ ↦ p.2 • v + p.1) (x,z)).eventually
      (hOo.mem_nhds hzO)
  obtain ⟨b, hbzeros, ⟨j1, hj1, hjmap⟩, hbO⟩ := (hρ.and_eventually (hfamily.and hdisk)).exists
  let V : Opens ℂ := ⟨ball 0 ρ, isOpen_ball⟩
  let d : ℂ → X := fun z ↦ f (z • v + b)
  let gg : ℂ → ℂ := fun z ↦ g (z • v + b)
  have hdcont : ContinuousOn d V := by
    apply (hf.mono (fun y hy ↦ (hO hy).1)).comp
      (show ContinuousOn (fun z : ℂ ↦ z • v + b) V from (by fun_prop : Continuous _).continuousOn)
    exact fun z hz ↦ hbO z (ball_subset_closedBall hz)
  have hga : AnalyticOnNhd ℂ gg V := by
    intro z hz
    exact ((hO (hbO z (ball_subset_closedBall hz))).2.2).comp_of_eq
      ((analyticAt_id.smul analyticAt_const).add analyticAt_const) rfl
  have he' : ∀ z ∈ V, d z ∈ U ↔ gg z ≠ 0 := by
    intro z hz
    exact (hO (hbO z (ball_subset_closedBall hz))).2.1
  have hs' : ∀ z ∈ V, gg z = 0 → LocallyZeroPeriodAt (U : Set X) L (d z) := by
    intro z hz hz0
    exact hs _ (hbzeros z hz hz0)
  let p : Path (1 : Circle) 1 := {
    toFun := fun t ↦ Circle.exp (2 * Real.pi * t)
    continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)
    source' := by simp
    target' := by
      apply Subtype.ext
      simp [Circle.coe_exp, Complex.exp_two_pi_mul_I] }
  have hp' : ∀ t, p t = Circle.exp (2 * Real.pi * t) := fun _ ↦ rfl
  have hz := hp.zero_of_disk (convex_ball _ _) hdcont hga he' hs' j1 q hq hj1
    1 (.of (.mk p))
  rw [UpperDisc.meridian_eq_map_circleAt hr hrone j p hp', ← hjmap, hurewicz_map]
  exact hz

end ComplexGeometry
