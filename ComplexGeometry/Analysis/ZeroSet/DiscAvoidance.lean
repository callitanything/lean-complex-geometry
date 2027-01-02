module

import ComplexGeometry.Topology.Map.Finite.PersistentFibers
import ComplexGeometry.Analysis.Disc.Root.DiscStability
public import ComplexGeometry.Analysis.Disc.Trace.DiscZeros
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Moving all zeros into a dense open subset of the zero locus

Conservation of the total multiplicity bounds the number of distinct
zeros. Each of these persists on nearby slices. Thus a slice with
the maximal number of good zeros has no bad zeros.
-/

public section

open Filter Set
open scoped Topology

namespace ComplexGeometry

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} {a : E} {c : ℂ} {r : ℝ}

theorem IsWeierstrassDisc.frequently_zeros_mem
    (h : IsWeierstrassDisc (fun z ↦ F (a, z)) c r)
    (ha : ∀ z ∈ closedBall c r, AnalyticAt ℂ F (a, z))
    {G : Set (E × ℂ)} (hg : IsOpen G)
    (hd : ∀ᶠ x in 𝓝 a, ∀ z ∈ ball c r, F (x, z) = 0 →
      (x, z) ∈ closure ({p | F p = 0} ∩ G)) :
    ∃ᶠ x in 𝓝 a, ∀ z ∈ ball c r, F (x, z) = 0 → (x, z) ∈ G := by
  classical
  have he : ∀ᶠ x in 𝓝 a, ∀ z ∈ closedBall c r, AnalyticAt ℂ F (x, z) :=
    (isCompact_closedBall c r).eventually_forall_of_forall_eventually
      (fun z hz ↦ (ha z hz).eventually_analyticAt)
  apply Filter.frequently_iff.mpr
  intro N hN
  obtain ⟨U, hUN, hUo, haU⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hN ((h.eventually_degree_eq ha).and (he.and hd)))
  let Z : Set (E × ℂ) := {p | p.2 ∈ ball c r ∧ F p = 0}
  have hUall (x : E) (hx : x ∈ U) := hUN hx
  obtain ⟨x, hx, hxgood⟩ := exists_fiber_subset_of_persistence (U := U) (Z := Z) (G := G)
    (n := h.degree) hUo ⟨a, haU⟩ hg (by
      intro x hx t ht
      obtain ⟨hxN, ⟨hdisc, hdeg⟩, hxa, hxd⟩ := hUall x hx
      have hsub : t ⊆ hdisc.zeros := by
        intro z hz
        exact hdisc.mem_zeros.mpr ⟨ball_subset_closedBall (ht z hz).1, (ht z hz).2⟩
      exact (Finset.card_le_card hsub).trans (hdeg ▸ hdisc.card_le_degree)) (by
      intro x hx z hz V hV
      obtain ⟨hxN, ⟨hdisc, hdeg⟩, hxa, hxd⟩ := hUall x hx
      have hz' : z ∈ closedBall c r := ball_subset_closedBall hz.1
      have hi : ∀ᶠ w in 𝓝[≠] z, F (x, w) ≠ 0 :=
        (hdisc.analytic z hz').eventually_eq_zero_or_eventually_ne_zero.resolve_left
          (fun he ↦ hdisc.order_ne_top hz' (analyticOrderAt_eq_top.mpr he))
      have hV' : V ∩ (Set.univ ×ˢ ball c r) ∈ 𝓝 (x, z) :=
        inter_mem hV (prod_mem_nhds univ_mem (isOpen_ball.mem_nhds hz.1))
      filter_upwards [eventually_exists_zero_snd (hxa z hz') hz.2 hi hV'] with u hu
      obtain ⟨w, hw, hwzero⟩ := hu
      exact ⟨w, hw.1, hw.2.2, hwzero⟩) (by
      intro x hx z hz
      obtain ⟨hxN, ⟨hdisc, hdeg⟩, hxa, hxd⟩ := hUall x hx
      apply mem_closure_iff_nhds.mpr
      intro V hV
      have hV' : V ∩ (Set.univ ×ˢ ball c r) ∈ 𝓝 (x,z) :=
        inter_mem hV (prod_mem_nhds univ_mem (isOpen_ball.mem_nhds hz.1))
      obtain ⟨p, hpV, hpZ, hpG⟩ := mem_closure_iff_nhds.mp (hxd z hz.1 hz.2) _ hV'
      exact ⟨p, hpV.1, ⟨hpV.2.2, hpZ⟩, hpG⟩)
  refine ⟨x, (hUall x hx).1, ?_⟩
  intro z hz hz0
  exact hxgood z ⟨hz, hz0⟩

end ComplexGeometry
