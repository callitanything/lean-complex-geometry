module

import ComplexGeometry.LineBundle.Growth.FrameBounds
import ComplexGeometry.Analysis.Jet.Schwarz
public import ComplexGeometry.Analysis.Jet.Homogeneous
public import ComplexGeometry.LineBundle.Growth.FramedBall

/-!
# Detection of sections by Taylor coefficients of linearly bounded order
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.FramedBall

open Metric Radial

variable {E X α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X α}
  {d : ℕ} {I : Type*} [Fintype I] (P : I → L.FramedBall d)

private theorem local_norm (A B : L.FramedBall d) {m : ℕ} (s : (L.power m).sections)
    {z w : Fin d → ℂ} (hz : z ∈ closedBall 0 (2 * A.radius))
    (hw : w ∈ closedBall 0 B.radius) (he : B.param w = A.param z) :
    ‖A.localMap m s z‖ =
      ‖L.factor B.index A.index (A.param z)‖ ^ m * ‖B.localMap m s w‖ := by
  change ‖(L.power m).coeff s.val A.index (A.param z)‖ =
    _ * ‖(L.power m).coeff s.val B.index (B.param w)‖
  rw [he, (L.power m).coeff_change s.val (show A.param z ∈ L.domain B.index from
    he ▸ B.maps_inner hw) (A.mem z hz), norm_mul]
  simp [power]

/-- A single cutoff constant works for every nonnegative power, including
degree zero. We use the maximum over all the inner balls. -/
theorem exists_jet_cutoff [T2Space X]
    (hcov : ∀ x, ∃ i, x ∈ (P i).param '' closedBall 0 (P i).radius) :
    ∃ C : ℕ, ∀ (m : ℕ) (s : (L.power m).sections),
      (∀ i, ∀ n ≤ C * m, jet ((P i).localMap m s) n = 0) → s = 0 := by
  obtain ⟨B, hB, hb⟩ := exists_factor_bound P
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  refine ⟨C, fun m s h ↦ ?_⟩
  by_contra hs
  obtain ⟨i, z, hz, hz0, hmax⟩ := exists_inner_max P hcov s hs
  have hbound (v) (hv : v ∈ closedBall 0 (2 * (P i).radius)) :
      ‖(P i).localMap m s v‖ ≤ B ^ m * ‖(P i).localMap m s z‖ := by
    obtain ⟨j, w, hw, he⟩ := hcov ((P i).param v)
    rw [local_norm (P i) (P j) s hv hw he]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb i j v hv w hw he) m)
      (hmax j w hw) (norm_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)
  have hle := norm_le_of_jet_eq_zero (n := C * m + 1) (P i).pos
    ((P i).analytic_localMap m s) hbound (fun k hk ↦ h i k (Nat.le_of_lt_succ hk)) hz
  have hlt : B ^ m < (2 : ℝ) ^ (C * m + 1) := by
    refine lt_of_le_of_lt (pow_le_pow_left₀ (zero_le_one.trans hB) hC.le m) ?_
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_right hlt hz0)

end ComplexGeometry.LineCocycle.FramedBall
