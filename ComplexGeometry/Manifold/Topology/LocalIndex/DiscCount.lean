module

public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import TauCeti.Analysis.Analytic.IsolatedCriticalPoints

/-!
# Counting nearby values on a neighbourhood between two discs
-/

public noncomputable section

open Filter Function Metric Module Set TauCeti Topology
namespace ComplexGeometry

namespace SurfaceIndex

variable {g : ℂ → ℂ} {m : ℕ}

open scoped ENat

/-- Choose a disc on which every noncentral preimage is regular.
The same count holds on every smaller neighbourhood of the centre. -/
theorem exists_disc_count (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0)
    (hm : analyticOrderAt g 0 = (m : ℕ∞)) :
    ∃ R > 0, (∀ z ∈ ball (0 : ℂ) R, g z = 0 → z = 0) ∧
      (∀ z ∈ ball (0 : ℂ) R, AnalyticAt ℂ g z ∧ (z ≠ 0 → deriv g z ≠ 0)) ∧
      ∀ s ∈ 𝓝 (0 : ℂ), s ⊆ ball 0 R →
        ∀ᶠ w in 𝓝[≠] (0 : ℂ), {z ∈ s | g z = w}.ncard = m := by
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ≠ g 0 := by
    rw [hg₀]
    apply (hg.eventually_eq_or_eventually_ne (analyticAt_const (v := (0 : ℂ)))).resolve_left
    intro he
    exact ENat.natCast_ne_top m (hm.symm.trans (analyticOrderAt_eq_top.mpr he))
  have hd := hg.eventually_analyticOnNhd_closedBall_and_ne_and_deriv_ne_zero hn
  obtain ⟨R, ⟨ha, hi, hd'⟩, hr⟩ := (hd.and self_mem_nhdsWithin).exists
  refine ⟨R, hr, ?_, fun z hz ↦ ⟨ha z (ball_subset_closedBall hz), hd' z hz⟩, ?_⟩
  · exact fun z hz he ↦ by_contra fun hz0 ↦
      hi z (ball_subset_closedBall hz) hz0 (he.trans hg₀.symm)
  intro s hs hsR
  obtain ⟨r, hpos, hsub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨ρ, ⟨⟨haρ, hiρ, hdρ⟩, hρ⟩, hρr⟩ :=
    ((hd.and self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hpos))).exists
  obtain ⟨δ, hδ, hc⟩ := localDegree_card hr ha hi hd'
  obtain ⟨ε, hε, hcρ⟩ := localDegree_card hρ haρ hiρ hdρ
  have horder : analyticOrderNatAt (fun z ↦ g z - g 0) 0 = m := by
    simp [hg₀, analyticOrderNatAt, hm]
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (lt_min hδ hε))] with w hw hdist
  have hw' : w ≠ g 0 := by rw [hg₀]; exact hw
  rw [Metric.mem_ball, dist_eq_norm, ← hg₀] at hdist
  obtain ⟨hfin, hcR, -⟩ := hc w hw' (lt_min_iff.mp hdist).1
  obtain ⟨-, hcr, -⟩ := hcρ w hw' (lt_min_iff.mp hdist).2
  have hbig : {z ∈ s | g z = w} ⊆ {z ∈ ball 0 R | g z = w} :=
    fun z hz ↦ ⟨hsR hz.1, hz.2⟩
  have hsmall : {z ∈ ball 0 ρ | g z = w} ⊆ {z ∈ s | g z = w} :=
    fun z hz ↦ ⟨hsub (ball_subset_ball hρr.le hz.1), hz.2⟩
  exact le_antisymm ((ncard_le_ncard hbig hfin).trans_eq (hcR.trans horder))
    ((hcr.trans horder).symm.trans_le (ncard_le_ncard hsmall (hfin.subset hbig)))

end SurfaceIndex
end ComplexGeometry
