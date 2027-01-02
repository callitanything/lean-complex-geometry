module

import ComplexGeometry.LineBundle.Log.Section.SectionLogOrder
public import ComplexGeometry.AnalyticSet.Meridian.Local.Basic
public import ComplexGeometry.LineBundle.Continuous.ContinuousFrame

/-!
# A period detecting the image of a disc meeting a divisor
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric

namespace LineCocycle

variable {F ι : Type*} {B : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace B] [ChartedSpace F B] {L : LineCocycle F B ι} {s : L.sections}
  {V : Opens B} {d : ℂ → B}

theorem exists_period_ne_zero_meridian
    (ht : L.IsContinuouslyTrivial) (hv : ∀ y ∈ V, s.val y ≠ 0)
    (hd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, F) ∞ d (ball 0 1)) (hz : s.val (d 0) = 0)
    (j : C(UpperDisc.disc, V)) (hj : ∀ z, (j z).val = d z.val) :
    ∃ l : FirstHomology V →ₗ[ℤ] ℤ, l (UpperDisc.meridian j) ≠ 0 := by
  obtain ⟨c⟩ := ht.nonempty_logAtlas
  obtain ⟨a⟩ := c.nonempty_sectionLogs_of_section s hv
  refine ⟨a.periods, ?_⟩
  rw [a.periods_meridian hd j hj]
  have htopp : L.orderAlong s d ≠ ⊤ := a.orderAlong_ne_top hd j hj
  have hzero : L.orderAlong s d ≠ 0 := by
    intro ho
    exact ((L.orderAlong_eq_zero (hd.contMDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))).mp ho) hz
  have hn : (L.orderAlong s d).toNat ≠ 0 := by
    intro h
    rcases ENat.toNat_eq_zero.mp h with h | h
    · exact hzero h
    · exact htopp h
  exact neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr hn)

end LineCocycle

end ComplexGeometry
