module

import ComplexGeometry.Analysis.Disc.Trace.ArgumentPrinciple
import Mathlib.Topology.Instances.Nat
public import ComplexGeometry.Analysis.Disc.Trace.DiscZeros
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Persistence of zeros and conservation of their total multiplicity
-/

public section

open Filter Metric Set
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : E × ℂ → ℂ} {a : E} {c : ℂ} {r : ℝ}

theorem eventually_analytic_slices {K : Set ℂ} (hk : IsCompact K)
    (h : ∀ z ∈ K, AnalyticAt ℂ F (a, z)) :
    ∀ᶠ x in 𝓝 a, AnalyticOnNhd ℂ (fun z ↦ F (x, z)) K := by
  have he : ∀ᶠ x in 𝓝 a, ∀ z ∈ K, AnalyticAt ℂ F (x, z) :=
    hk.eventually_forall_of_forall_eventually fun z hz ↦ (h z hz).eventually_analyticAt
  filter_upwards [he] with x hx z hz
  exact (hx z hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem IsWeierstrassDisc.eventually {f : ℂ → ℂ}
    (h : IsWeierstrassDisc f c r) (he : ∀ z, F (a, z) = f z)
    (ha : ∀ z ∈ closedBall c r, AnalyticAt ℂ F (a, z)) :
    ∀ᶠ x in 𝓝 a, IsWeierstrassDisc (fun z ↦ F (x, z)) c r := by
  have hn : ∀ᶠ x in 𝓝 a, ∀ z ∈ sphere c r, F (x, z) ≠ 0 :=
    (isCompact_sphere c r).eventually_forall_of_forall_eventually
      (fun z hz ↦ (ha z (sphere_subset_closedBall hz)).continuousAt.eventually_ne
        (show F (a, z) ≠ 0 by rw [he]; exact h.boundary z hz))
  filter_upwards [eventually_analytic_slices (isCompact_closedBall c r) ha, hn] with x hx hn'
  exact ⟨h.pos, hx, hn'⟩

variable [FiniteDimensional ℂ E]

private theorem eq_nat_of_dist_lt_one {n m : ℕ} (h : dist (n : ℂ) (m : ℂ) < 1) : n = m := by
  have he : dist (n : ℂ) (m : ℂ) = dist n m := by
    rw [← Nat.dist_cast_real, dist_eq_norm, dist_eq_norm, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real]
  exact of_not_not fun hn ↦ (Nat.pairwise_one_le_dist hn).not_gt (he ▸ h)

theorem IsWeierstrassDisc.eventually_degree_eq
    (h : IsWeierstrassDisc (fun z ↦ F (a, z)) c r)
    (ha : ∀ z ∈ closedBall c r, AnalyticAt ℂ F (a, z)) :
    ∀ᶠ x in 𝓝 a, ∃ h' : IsWeierstrassDisc (fun z ↦ F (x, z)) c r, h'.degree = h.degree := by
  have hc := (analyticAt_discTrace (F := F) (G := fun _ ↦ 1) (a := a) (c := c)
    h.pos (fun z hz ↦ ha z (sphere_subset_closedBall hz)) h.boundary
    (fun _ _ ↦ analyticAt_const)).continuousAt
  filter_upwards [h.eventually (fun _ ↦ rfl) ha, hc.preimage_mem_nhds
    (ball_mem_nhds _ zero_lt_one)] with x hx hh
  refine ⟨hx, eq_nat_of_dist_lt_one ?_⟩
  rw [← hx.trace_one, ← h.trace_one]
  exact hh

/-- Each zero has a nearby zero on every sufficiently close slice.
There is no simplicity condition on the chosen zero. -/
theorem eventually_exists_zero_snd {z : ℂ}
    (h : AnalyticAt ℂ F (a, z)) (hz : F (a, z) = 0)
    (hi : ∀ᶠ w in 𝓝[≠] z, F (a, w) ≠ 0)
    {V : Set (E × ℂ)} (hv : V ∈ 𝓝 (a, z)) :
    ∀ᶠ x in 𝓝 a, ∃ w : ℂ, (x, w) ∈ V ∧ F (x, w) = 0 := by
  have hzi : ∀ᶠ t in 𝓝 z, t ≠ z → F (a, t) ≠ 0 := eventually_nhdsWithin_iff.mp hi
  have hh : ∀ᶠ p : E × ℂ in 𝓝 (a, z), p ∈ V ∧ AnalyticAt ℂ F p ∧
      (p.2 ≠ z → F (a, p.2) ≠ 0) :=
    (eventually_mem_set.mpr hv).and (h.eventually_analyticAt.and
      ((show Tendsto Prod.snd (𝓝 (a, z)) (𝓝 z) from continuousAt_snd).eventually
        (p := fun t ↦ t ≠ z → F (a, t) ≠ 0) hzi))
  obtain ⟨s, hs, hb⟩ := nhds_basis_closedBall.mem_iff.mp hh
  rw [← closedBall_prod_same] at hb
  have h₀ := mem_closedBall_self (x := a) hs.le
  have ha (w) (hw : w ∈ closedBall z s) : AnalyticAt ℂ F (a, w) := (hb ⟨h₀, hw⟩).2.1
  have hd : IsWeierstrassDisc (fun w ↦ F (a, w)) z s := by
    refine ⟨hs, fun w hw ↦ (ha w hw).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
      fun w hw ↦ ?_⟩
    exact (hb (show (a, w) ∈ closedBall a s ×ˢ closedBall z s from
      ⟨h₀, sphere_subset_closedBall hw⟩)).2.2
      (sphere_disjoint_ball.ne_of_mem hw (mem_ball_self hs))
  have hp : 0 < hd.degree :=
    lt_of_lt_of_le (Finset.card_pos.mpr
      ⟨z, hd.mem_zeros.mpr ⟨mem_closedBall_self hs.le, hz⟩⟩) hd.card_le_degree
  filter_upwards [hd.eventually_degree_eq ha, closedBall_mem_nhds a hs] with x hdx hx
  obtain ⟨d, he⟩ := hdx
  have hne : d.zeros.Nonempty := by
    by_contra! hzero
    rw [← he, IsWeierstrassDisc.degree, hzero, Finset.sum_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hw', hw''⟩ := d.mem_zeros.mp hw
  exact ⟨w, (hb ⟨hx, hw'⟩).1, hw''⟩

end ComplexGeometry
