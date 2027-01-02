module

import ComplexGeometry.Analysis.Disc.Trace.ArgumentPrinciple
public import ComplexGeometry.Analysis.Disc.Trace.DiscZeros
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ComplexGeometry.Analysis.Disc.Root.DiscStability

/-!
# Holomorphic position of an isolated cluster with one distinct root

The zero is allowed to have higher multiplicity. Its position is the
first moment divided by the total multiplicity on a smaller disk.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F G : E × ℂ → ℂ} {a : E} {z c : ℂ} {r : ℝ}
  [FiniteDimensional ℂ E]

theorem exists_analyticAt_of_unique_nearby_zero
    (hF : AnalyticAt ℂ F (a, z)) (hz : F (a, z) = 0)
    (hi : ∀ᶠ w in 𝓝[≠] z, F (a, w) ≠ 0)
    {V : Set ℂ} (hv : V ∈ 𝓝 z)
    (hu : ∀ᶠ x in 𝓝 a, ({w | F (x, w) = 0} ∩ V).Subsingleton) :
    ∃ f : E → ℂ, AnalyticAt ℂ f a ∧ f a = z ∧ ∀ᶠ x in 𝓝 a, F (x, f x) = 0 := by
  have hzi : ∀ᶠ w in 𝓝 z, w ≠ z → F (a, w) ≠ 0 := eventually_nhdsWithin_iff.mp hi
  have hv' : ∀ᶠ p : E × ℂ in 𝓝 (a, z), p.2 ∈ V :=
    (show Tendsto Prod.snd (𝓝 (a, z)) (𝓝 z) from continuousAt_snd).eventually hv
  have hh : ∀ᶠ p : E × ℂ in 𝓝 (a, z), p.2 ∈ V ∧ AnalyticAt ℂ F p ∧
      (p.2 ≠ z → F (a, p.2) ≠ 0) :=
    hv'.and (hF.eventually_analyticAt.and
      ((show Tendsto Prod.snd (𝓝 (a, z)) (𝓝 z) from continuousAt_snd).eventually hzi))
  obtain ⟨s, hs, hb⟩ := nhds_basis_closedBall.mem_iff.mp hh
  rw [← closedBall_prod_same] at hb
  have h₀ : a ∈ closedBall a s := mem_closedBall_self hs.le
  have ha (w) (hw : w ∈ closedBall z s) : AnalyticAt ℂ F (a, w) := (hb ⟨h₀, hw⟩).2.1
  have hV (w) (hw : w ∈ closedBall z s) : w ∈ V :=
    (hb (show (a, w) ∈ closedBall a s ×ˢ closedBall z s from ⟨h₀, hw⟩)).1
  have hd : IsWeierstrassDisc (fun w ↦ F (a, w)) z s := by
    refine ⟨hs, fun w hw ↦ (ha w hw).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl, ?_⟩
    intro w hw
    exact (hb (show (a, w) ∈ closedBall a s ×ˢ closedBall z s from
      ⟨h₀, sphere_subset_closedBall hw⟩)).2.2
      (sphere_disjoint_ball.ne_of_mem hw (mem_ball_self hs))
  have hp : 0 < hd.degree :=
    lt_of_lt_of_le (Finset.card_pos.mpr
      ⟨z, hd.mem_zeros.mpr ⟨mem_closedBall_self hs.le, hz⟩⟩) hd.card_le_degree
  let f : E → ℂ := fun x ↦ discTrace (fun w ↦ F (x, w)) id z s / (hd.degree : ℂ)
  have hf : AnalyticAt ℂ f a := by
    apply AnalyticAt.div_const
    exact analyticAt_discTrace (F := F) (G := fun p : E × ℂ ↦ p.2) hs
      (fun w hw ↦ ha w (sphere_subset_closedBall hw)) hd.boundary
      (fun _ _ ↦ analyticAt_snd)
  have hn : (hd.degree : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have he : ∀ᶠ x in 𝓝 a, ∃ w ∈ V, F (x, w) = 0 ∧ f x = w := by
    filter_upwards [hd.eventually_degree_eq ha, hu] with x hx huniq
    obtain ⟨H, hdeg⟩ := hx
    have hnonempty : H.zeros.Nonempty := by
      by_contra hh
      rw [← hdeg, IsWeierstrassDisc.degree, Finset.not_nonempty_iff_eq_empty.mp hh,
        Finset.sum_empty] at hp
      exact lt_irrefl _ hp
    obtain ⟨w, hw⟩ := hnonempty
    have hwF := (H.mem_zeros.mp hw).2
    have hwV := hV w (H.mem_zeros.mp hw).1
    have hsingle : H.zeros = {w} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hw, ?_⟩
      intro q hq
      exact huniq ⟨(H.mem_zeros.mp hq).2, hV q (H.mem_zeros.mp hq).1⟩ ⟨hwF, hwV⟩
    have hord : analyticOrderNatAt (fun t ↦ F (x, t)) w = hd.degree := by
      simpa [IsWeierstrassDisc.degree, hsingle] using hdeg
    refine ⟨w, hwV, hwF, ?_⟩
    dsimp [f]
    rw [H.trace_eq_sum (fun _ _ ↦ analyticAt_id), hsingle, Finset.sum_singleton]
    simp only [id_eq, hord]
    exact mul_div_cancel_left₀ _ hn
  obtain ⟨w, hwV, hwF, hfw⟩ := he.self_of_nhds
  have hwz : w = z := (hu.self_of_nhds) ⟨hwF, hwV⟩ ⟨hz, mem_of_mem_nhds hv⟩
  refine ⟨f, hf, hfw.trans hwz, ?_⟩
  filter_upwards [he] with x hx
  obtain ⟨w, _, hwF, hfw⟩ := hx
  simpa only [hfw] using hwF

end ComplexGeometry
