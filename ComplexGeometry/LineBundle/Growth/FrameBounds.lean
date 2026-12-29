module

public import ComplexGeometry.LineBundle.Growth.FramedBall

/-!
# Bounds on the changes of frame and a maximum over the inner balls
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.FramedBall

open Metric

variable {E X α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X α}
  {d : ℕ} {I : Type*} [Fintype I] (P : I → L.FramedBall d)

private theorem compact_image (Q : L.FramedBall d) :
    IsCompact (Q.param '' closedBall 0 (2 * Q.radius)) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (fun z hz ↦ (Q.regular z hz).continuousAt.continuousWithinAt)

private theorem factor_bound [T2Space X] (A B : L.FramedBall d) :
    ∃ D : ℝ, ∀ z ∈ closedBall 0 (2 * A.radius), ∀ w ∈ closedBall 0 B.radius,
      B.param w = A.param z → ‖L.factor B.index A.index (A.param z)‖ ≤ D := by
  have hc := (compact_image A).inter (compact_image B)
  have hsub : A.param '' closedBall 0 (2 * A.radius) ∩ B.param '' closedBall 0 (2 * B.radius)
      ⊆ (L.domain B.index : Set X) ∩ (L.domain A.index : Set X) := by
    rintro x ⟨⟨z, hz, rfl⟩, w, hw, he⟩
    exact ⟨he ▸ B.mem w hw, A.mem z hz⟩
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn
    ((L.regular B.index A.index).continuousOn.mono hsub)
  exact ⟨D, fun z hz w hw he ↦ hD _ ⟨⟨z, hz, rfl⟩,
    ⟨w, closedBall_subset_closedBall (by linarith [B.pos]) hw, he⟩⟩⟩

/-- One bound on the changes of frame, independent of the tensor power. -/
theorem exists_factor_bound [T2Space X] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i j, ∀ z ∈ closedBall 0 (2 * (P i).radius),
      ∀ w ∈ closedBall 0 (P j).radius, (P j).param w = (P i).param z →
      ‖L.factor (P j).index (P i).index ((P i).param z)‖ ≤ B := by
  choose D hD using fun i j ↦ factor_bound (P i) (P j)
  obtain ⟨B, hB⟩ := (Set.finite_range (uncurry D)).bddAbove
  refine ⟨max 1 B, le_max_left _ _, fun i j z hz w hw he ↦ ?_⟩
  exact (hD i j z hz w hw he).trans ((hB (mem_range_self (i, j))).trans (le_max_right _ _))

theorem exists_inner_max (hcov : ∀ x, ∃ i, x ∈ (P i).param '' closedBall 0 (P i).radius)
    {m : ℕ} (s : (L.power m).sections) (hs : s ≠ 0) :
    ∃ i z, z ∈ closedBall 0 (P i).radius ∧ 0 < ‖(P i).localMap m s z‖ ∧
      ∀ j w, w ∈ closedBall 0 (P j).radius →
        ‖(P j).localMap m s w‖ ≤ ‖(P i).localMap m s z‖ := by
  have hx : ∃ x, s.val x ≠ 0 := by
    by_contra! he
    exact hs (Subtype.ext (funext he))
  obtain ⟨x, hx⟩ := hx
  obtain ⟨i₀, z₀, hz₀, rfl⟩ := hcov x
  have hp : (P i₀).localMap m s z₀ ≠ 0 := by
    exact mt ((L.power m).coeff_eq_zero_iff _ ((P i₀).maps_inner hz₀)).mp hx
  have hm (i : I) := (isCompact_closedBall (0 : Fin d → ℂ) (P i).radius).exists_isMaxOn
    ⟨0, mem_closedBall_self (P i).pos.le⟩
    (((P i).analytic_localMap m s).continuousOn.norm.mono
      (closedBall_subset_closedBall (by linarith [(P i).pos])))
  choose z hz hmax using hm
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image
    (fun j ↦ ‖(P j).localMap m s (z j)‖) ⟨i₀, Finset.mem_univ _⟩
  have h (j w) (hw : w ∈ closedBall 0 (P j).radius) :
      ‖(P j).localMap m s w‖ ≤ ‖(P i).localMap m s (z i)‖ :=
    (hmax j hw).trans (hi j (Finset.mem_univ _))
  exact ⟨i, z i, hz i, (norm_pos_iff.mpr hp).trans_le (h _ _ hz₀), h⟩

end ComplexGeometry.LineCocycle.FramedBall
