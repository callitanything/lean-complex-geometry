module

import ComplexGeometry.Analysis.Disc.Trace.DiscRootBranch
import ComplexGeometry.Topology.Map.Finite.SeparatedRoots
public import ComplexGeometry.Analysis.Hypersurface.Branches.GenericRoots
import ComplexGeometry.Analysis.Disc.Root.DiscStability

/-!
# Holomorphic branches among the roots avoiding a second equation

A second nonvanishing test is open near each selected root. If the
number of such roots stays constant, each persists by itself, so that
its position varies holomorphically.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F G : E × ℂ → ℂ} {a : E} {z c : ℂ} {r : ℝ}

namespace IsWeierstrassDisc

variable [FiniteDimensional ℂ E] (h : IsWeierstrassDisc (fun z ↦ F (a, z)) c r)
  (hF : ∀ z ∈ closedBall c r, AnalyticAt ℂ F (a, z))
  (hG : ∀ z ∈ closedBall c r, AnalyticAt ℂ G (a, z))

include h hF hG

theorem persistent_discRoots (hz : z ∈ discRoots F G c r a)
    {V : Set (E × ℂ)} (hv : V ∈ 𝓝 (a, z)) :
    ∀ᶠ b in 𝓝 a, ∃ w ∈ discRoots F G c r b, (b, w) ∈ V := by
  obtain ⟨hzball, hz0, hzG⟩ := h.mem_discRoots.mp hz
  have hzclosed : z ∈ closedBall c r := ball_subset_closedBall hzball
  have hi : ∀ᶠ w in 𝓝[≠] z, F (a,w) ≠ 0 :=
    (h.analytic z hzclosed).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he ↦ h.order_ne_top hzclosed (analyticOrderAt_eq_top.mpr he))
  have hV : V ∩ (Set.univ ×ˢ ball c r) ∩ {p | G p ≠ 0} ∈ 𝓝 (a,z) :=
    inter_mem (inter_mem hv (prod_mem_nhds univ_mem (isOpen_ball.mem_nhds hzball)))
      ((hG z hzclosed).continuousAt.eventually_ne hzG)
  filter_upwards [eventually_exists_zero_snd (hF z hzclosed) hz0 hi hV,
    h.eventually (fun _ ↦ rfl) hF] with b hb hdisc
  obtain ⟨w, hw, hw0⟩ := hb
  exact ⟨w, hdisc.mem_discRoots.mpr ⟨hw.1.2.2, hw0, hw.2⟩, hw.1.1⟩

theorem exists_analyticAt_discRoot
    (hc : ∀ᶠ b in 𝓝 a, (discRoots F G c r b).card = (discRoots F G c r a).card)
    (hz : z ∈ discRoots F G c r a) :
    ∃ f : E → ℂ, AnalyticAt ℂ f a ∧ f a = z ∧
      ∀ᶠ b in 𝓝 a, f b ∈ discRoots F G c r b := by
  obtain ⟨hzball, hz0, hzG⟩ := h.mem_discRoots.mp hz
  have hzclosed : z ∈ closedBall c r := ball_subset_closedBall hzball
  have hi : ∀ᶠ w in 𝓝[≠] z, F (a,w) ≠ 0 :=
    (h.analytic z hzclosed).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he ↦ h.order_ne_top hzclosed (analyticOrderAt_eq_top.mpr he))
  have hp : ∀ y ∈ discRoots F G c r a, ∀ V ∈ 𝓝 y,
      ∀ᶠ b in 𝓝 a, ∃ w ∈ discRoots F G c r b, w ∈ V := by
    intro y hy V hV
    have hprod : Set.univ ×ˢ V ∈ 𝓝 (a,y) := prod_mem_nhds univ_mem hV
    filter_upwards [h.persistent_discRoots hF hG hy hprod] with b hb
    obtain ⟨w, hw, hwV⟩ := hb
    exact ⟨w, hw, hwV.2⟩
  obtain ⟨V, hV, huniq⟩ := exists_isolating_neighborhoods_of_persistence hp hc
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp
    ((hG z hzclosed).continuousAt.eventually_ne hzG)
  let Q : Set ℂ := V z ∩ ball c r ∩ B
  have hQ : Q ∈ 𝓝 z := inter_mem (inter_mem (hV z hz) (isOpen_ball.mem_nhds hzball)) hB
  have hsub : ∀ᶠ b in 𝓝 a, ({w | F (b,w) = 0} ∩ Q).Subsingleton := by
    filter_upwards [huniq, hA, h.eventually (fun _ ↦ rfl) hF] with b hb hbA hdisc
    obtain ⟨w, hw, hwuniq⟩ := hb z hz
    intro u hu v hv
    have huRoot : u ∈ discRoots F G c r b :=
      hdisc.mem_discRoots.mpr ⟨hu.2.1.2, hu.1, hAB ⟨hbA, hu.2.2⟩⟩
    have hvRoot : v ∈ discRoots F G c r b :=
      hdisc.mem_discRoots.mpr ⟨hv.2.1.2, hv.1, hAB ⟨hbA, hv.2.2⟩⟩
    exact (hwuniq u ⟨huRoot, hu.2.1.1⟩).trans (hwuniq v ⟨hvRoot, hv.2.1.1⟩).symm
  obtain ⟨f, hf, hfz, hzero⟩ := exists_analyticAt_of_unique_nearby_zero (hF z hzclosed) hz0 hi hQ hsub
  refine ⟨f, hf, hfz, ?_⟩
  have hfQ : ∀ᶠ b in 𝓝 a, f b ∈ Q := hf.continuousAt (by simpa [hfz] using hQ)
  filter_upwards [hfQ, hzero, hA, h.eventually (fun _ ↦ rfl) hF] with b hb hb0 hbA hdisc
  exact hdisc.mem_discRoots.mpr ⟨hb.1.2, hb0, hAB ⟨hbA, hb.2⟩⟩

end IsWeierstrassDisc

end ComplexGeometry
