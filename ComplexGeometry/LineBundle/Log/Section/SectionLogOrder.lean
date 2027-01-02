module

import ComplexGeometry.LineBundle.Log.Section.SectionMeridian
import ComplexGeometry.AnalyticSet.Meridian.Local.MeridianWinding
public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.AnalyticSet.Meridian.Local.Basic
public import ComplexGeometry.LineBundle.Log.Section.SectionLogWinding

/-!
# Orders and the meridians of holomorphic filling disks

Evaluate the class on the fixed generator of the punctured disk, even
if the original disk is larger than every coordinate neighborhood
supporting the logarithms. Record the effect of tensor powers.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.LogAtlas.SectionLogs

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}

open Metric

variable {V : Opens M} {d : ℂ → M} (hd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (ball 0 1))
  (j : C(UpperDisc.disc, V)) (hj : ∀ z, (j z).val = d z.val)
  {c : L.LogAtlas} {t : L.sections} (a : c.SectionLogs t.val V)

include hd hj

include a in
theorem orderAlong_ne_top : L.orderAlong t d ≠ ⊤ := by
  have hv : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → d z ∈ V := by
    intro z hz hn
    let w : UpperDisc.disc := ⟨z, hn, by simpa [mem_ball_zero_iff] using hz⟩
    rw [← hj w]
    exact (j w).property
  simpa [orderAlong, curveOrderAt_model] using
    a.disk_order_ne_top isOpen_ball (mem_ball_self zero_lt_one) hd hv

theorem periods_meridian :
    a.periods (UpperDisc.meridian j) = -((L.orderAlong t d).toNat : ℤ) := by
  have hv : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → d z ∈ V := by
    intro z hz hn
    let w : UpperDisc.disc := ⟨z, hn, by simpa [mem_ball_zero_iff] using hz⟩
    rw [← hj w]
    exact (j w).property
  have hev := a.eventually_periods_meridian isOpen_ball (mem_ball_self zero_lt_one) hd hv
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, ⟨g, hg, hperiod⟩, hrlt, hrpos⟩ := (hev.and (hlt.and hrpos)).exists
  let p : Path (1 : Circle) 1 := {
    toFun := fun u ↦ Circle.exp (2 * Real.pi * u)
    continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)
    source' := by simp
    target' := by
      apply Subtype.ext
      simp [Circle.coe_exp, Complex.exp_two_pi_mul_I] }
  have hp : ∀ u, p u = Circle.exp (2 * Real.pi * u) := fun _ ↦ rfl
  have hgj : g = j.comp (UpperDisc.circleAt hrpos hrlt) := by
    ext z
    change (g z).val = (j (UpperDisc.circleAt hrpos hrlt z)).val
    rw [hg z, hj]
    rfl
  rw [UpperDisc.meridian_eq_map_circleAt hrpos hrlt j p hp, ← hgj]
  simpa [orderAlong, curveOrderAt_model, analyticOrderNatAt] using hperiod p hp

theorem periods_meridian_of_nonzero (ht : t.val (d 0) ≠ 0) :
    a.periods (UpperDisc.meridian j) = 0 := by
  rw [a.periods_meridian hd j hj]
  rw [(L.orderAlong_eq_zero (hd.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))).mpr ht]
  simp

theorem periods_meridian_of_transverse (ht : L.orderAlong t d = 1) :
    a.periods (UpperDisc.meridian j) = -1 := by
  rw [a.periods_meridian hd j hj, ht]
  simp

theorem periods_meridian_pow {n : ℕ} {c' : (L.power n).LogAtlas}
    (b : c'.SectionLogs (L.powSection t n).val V) :
    b.periods (UpperDisc.meridian j) = -((n : ℤ) * (L.orderAlong t d).toNat) := by
  rw [b.periods_meridian hd j hj, L.orderAlong_powSection t n
    (hd.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))]
  simp [ENat.toNat_mul]

end ComplexGeometry.LineCocycle.LogAtlas.SectionLogs
