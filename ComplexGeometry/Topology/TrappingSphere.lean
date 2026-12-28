module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A trapping ball for a homeomorphism fixing the origin
-/

public section

open Metric Function Set Module

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mapsTo_ball_of_sphere_lt (g : E ≃ₜ E)
    (h : ∀ x, ‖x‖ = 1 → ‖g x‖ < 1) :
    MapsTo g (closedBall 0 1) (ball 0 1) := by
  intro x hx
  by_contra hfail
  have hlarge : 1 ≤ ‖g x‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hfail
  obtain ⟨z, hz, hzmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨0, by simp⟩ ((continuous_norm.comp g.continuous).continuousOn)
  have hzlarge : 1 ≤ ‖g z‖ := hlarge.trans (hzmax hx)
  have hzpos : 0 < ‖g z‖ := lt_of_lt_of_le zero_lt_one hzlarge
  have hzle : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
  have hzlt : ‖z‖ < 1 := by
    refine lt_of_le_of_ne hzle ?_
    intro he
    exact (not_lt_of_ge hzlarge) (h z he)
  have hzball : z ∈ ball (0 : E) 1 := by simpa [mem_ball, dist_zero_right] using hzlt
  have hu : IsOpen (g '' ball (0 : E) 1) := g.isOpenMap _ isOpen_ball
  have hsub : g '' ball (0 : E) 1 ⊆ closedBall 0 ‖g z‖ := by
    rintro _ ⟨y, hy, rfl⟩
    have hyle : y ∈ closedBall (0 : E) 1 := ball_subset_closedBall hy
    simpa [mem_closedBall, dist_zero_right] using hzmax hyle
  have hinside : g z ∈ interior (closedBall (0 : E) ‖g z‖) :=
    interior_maximal hsub hu ⟨z, hzball, rfl⟩
  rw [interior_closedBall 0 (ne_of_gt hzpos)] at hinside
  simp [mem_ball, dist_zero_right] at hinside

/-- If the unit sphere is disjoint from its image, either the map or its
inverse sends the closed ball strictly inside the open ball. -/
theorem mapsTo_ball_or_inverse_of_disjoint_sphere (hd : 2 ≤ finrank ℝ E)
    (g : E ≃ₜ E) (hg : g 0 = 0) (hs : ∀ x, ‖x‖ = 1 → ‖g x‖ ≠ 1) :
    MapsTo g (closedBall 0 1) (ball 0 1) ∨ MapsTo g.symm (closedBall 0 1) (ball 0 1) := by
  have hrank : 1 < Module.rank ℝ E := Module.one_lt_rank_of_one_lt_finrank (by omega)
  have hconn := isPreconnected_sphere hrank (0 : E) 1
  have hsep := hconn.mapsTo_Ioi_or_Iio ((continuous_norm.comp g.continuous).continuousOn)
    (by intro x hx; exact hs x (by simpa [mem_sphere, dist_zero_right] using hx))
  rcases hsep with hout | hin
  · right
    intro x hx
    by_contra hfail
    have hlarge : 1 ≤ ‖g.symm x‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hfail
    have hzero : g.symm 0 = 0 := g.injective (by simp [hg])
    have hcont : ContinuousOn (fun y ↦ ‖g.symm y‖) (closedBall (0 : E) 1) :=
      (continuous_norm.comp g.symm.continuous).continuousOn
    have hmid := isPreconnected_closedBall.intermediate_value (show (0 : E) ∈ closedBall 0 1 by simp)
      hx hcont (show (1 : ℝ) ∈ Set.Icc ‖g.symm 0‖ ‖g.symm x‖ by simp [hzero, hlarge])
    obtain ⟨y, hy, hnorm⟩ := hmid
    have hw : g.symm y ∈ sphere (0 : E) 1 := by simpa [mem_sphere, dist_zero_right] using hnorm
    have hout' : 1 < ‖y‖ := by simpa using hout hw
    have hyle : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
    linarith
  · left
    apply mapsTo_ball_of_sphere_lt g
    intro x hx
    exact hin (by simpa [mem_sphere, dist_zero_right] using hx)

end ComplexGeometry
