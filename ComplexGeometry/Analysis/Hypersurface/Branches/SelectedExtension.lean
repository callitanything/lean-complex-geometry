module

import ComplexGeometry.Analysis.Hypersurface.Branches.AnalyticRoots
public import ComplexGeometry.Analysis.Hypersurface.Branches.SelectedRoots
import ComplexGeometry.Analysis.Removable.BoundedExtension
public import ComplexGeometry.Analysis.Hypersurface.Branches.GenericRoots
import ComplexGeometry.Analysis.Disc.Root.DiscStability
import ComplexGeometry.Analysis.Disc.Trace.DiscRootBranch

/-!
# Extending products of selected roots across exceptional parameters

A uniform bound on a fixed disk follows from the total multiplicity.
Riemann extension gives an analytic germ with the specified zeros over
the parameters where the root count is generic.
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

include h

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem norm_selectedRootProduct_le (G : E × ℂ → ℂ) (A : Set (E × ℂ))
    (hz : z ∈ ball c r) :
    ‖selectedRootProduct (discRoots F G c r) A (a, z)‖ ≤ (max 1 (2 * r)) ^ h.degree := by
  have hcard : (discRoots F G c r a).card ≤ h.degree := by
    rw [h.card_discRoots]
    exact h.countNonzero_le_degree _
  have hbase : 1 ≤ max 1 (2 * r) := le_max_left _ _
  calc
    ‖selectedRootProduct (discRoots F G c r) A (a, z)‖ =
        ∏ w ∈ discRoots F G c r a, ‖if (a, w) ∈ A then z - w else (1 : ℂ)‖ := by
          simp only [selectedRootProduct, norm_prod]
    _ ≤ ∏ _w ∈ discRoots F G c r a, max 1 (2 * r) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      intro w hw
      by_cases ha : (a, w) ∈ A
      · simp only [ite_eq_left ha]
        have hw' := (h.mem_discRoots.mp hw).1
        have hdist : ‖z - w‖ ≤ dist z c + dist c w := by
          simpa only [dist_eq_norm] using dist_triangle z c w
        have hz' : dist z c < r := mem_ball.mp hz
        have hw'' : dist c w < r := by simpa [dist_comm] using mem_ball.mp hw'
        exact le_trans (by linarith) (le_max_right _ _)
      · simp [ha, hbase]
    _ = (max 1 (2 * r)) ^ (discRoots F G c r a).card := Finset.prod_const _
    _ ≤ (max 1 (2 * r)) ^ h.degree := pow_le_pow_right₀ hbase hcard

include hF hG

theorem exists_selected_extension {D : E → ℂ} {d : ℕ} (hD : AnalyticAt ℂ D a)
    (hc : ∀ᶠ b in 𝓝 a, D b ≠ 0 → (discRoots F G c r b).card = d)
    {A : Set (E × ℂ)}
    (hs : ∀ᶠ b in 𝓝 a, ∀ w ∈ discRoots F G c r b, ∀ᶠ q : E × ℂ in 𝓝 (b, w),
      q.2 ∈ discRoots F G c r q.1 → (q ∈ A ↔ (b, w) ∈ A)) :
    ∃ H : E × ℂ → ℂ, AnalyticAt ℂ H (a, c) ∧
      ∀ᶠ p in 𝓝 (a, c), D p.1 ≠ 0 →
        (H p = 0 ↔ p.2 ∈ discRoots F G c r p.1 ∧ p ∈ A) := by
  let P := selectedRootProduct (discRoots F G c r) A
  let Q : E × ℂ → ℂ := fun p ↦ D p.1
  have hQ : AnalyticAt ℂ Q (a, c) := hD.comp analyticAt_fst
  have hF' : ∀ᶠ b in 𝓝 a, ∀ w ∈ closedBall c r, AnalyticAt ℂ F (b, w) :=
    (isCompact_closedBall c r).eventually_forall_of_forall_eventually
      (fun w hw ↦ (hF w hw).eventually_analyticAt)
  have hG' : ∀ᶠ b in 𝓝 a, ∀ w ∈ closedBall c r, AnalyticAt ℂ G (b, w) :=
    (isCompact_closedBall c r).eventually_forall_of_forall_eventually
      (fun w hw ↦ (hG w hw).eventually_analyticAt)
  have hbnd : ∀ᶠ p : E × ℂ in 𝓝 (a, c), Q p ≠ 0 →
      AnalyticAt ℂ P p ∧ ‖P p‖ ≤ (max 1 (2 * r)) ^ h.degree := by
    filter_upwards [continuous_fst.continuousAt.eventually (h.eventually_degree_eq hF),
      continuous_fst.continuousAt.eventually hF', continuous_fst.continuousAt.eventually hG',
      continuous_fst.continuousAt.eventually (eventually_eventually_nhds.mpr hc),
      continuous_fst.continuousAt.eventually hs,
      continuous_fst.continuousAt.eventually hD.eventually_analyticAt,
      continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self h.pos))]
      with p hp hFp hGp hcp hsp hDp hpball hne
    obtain ⟨hb, hdeg⟩ := hp
    have hDne : ∀ᶠ b in 𝓝 p.1, D b ≠ 0 := hDp.continuousAt.eventually_ne hne
    have hcard0 : (discRoots F G c r p.1).card = d := hcp.self_of_nhds hne
    have hcard : ∀ᶠ b in 𝓝 p.1, (discRoots F G c r b).card =
        (discRoots F G c r p.1).card := by
      filter_upwards [hcp, hDne] with b hb hbD
      exact (hb hbD).trans hcard0.symm
    constructor
    · apply analyticAt_selectedRootProduct _ hcard hsp
      intro w hw
      exact hb.exists_analyticAt_discRoot hFp hGp hcard hw
    · have hn := hb.norm_selectedRootProduct_le G A hpball
      simpa only [hdeg] using hn
  obtain ⟨H, hH, hHP⟩ := exists_analyticAt_extension_of_bounded hQ hbnd
  refine ⟨H, hH, ?_⟩
  filter_upwards [hHP] with p hp hpD
  rw [hp hpD, selectedRootProduct_eq_zero_iff]

end IsWeierstrassDisc

end ComplexGeometry
