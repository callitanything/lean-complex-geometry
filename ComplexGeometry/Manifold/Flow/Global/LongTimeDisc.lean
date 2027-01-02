module

import ComplexGeometry.Manifold.Flow.Local.DoubleTimeDisc
public import ComplexGeometry.Manifold.Flow.Local.FiberFlowAt
import ComplexGeometry.Manifold.Flow.Local.CommonFiberFlow

/-!
# Solutions on arbitrarily large time discs
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B : Type*} {p : X → B} {V : X → E} {F G : ℂ → X → X} {x : X} {t : ℂ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace D B]
  [T2Space X] {U : Set B} {r : ℝ}
  (h : ∀ x, p x ∈ U → HasFiberTimeCoordinate D p V x)
  (hF : ∀ x, p x ∈ U → ∀ t ∈ ball (0 : ℂ) r, IsFiberFlowAt p V F t x)

include h hF in
theorem exists_flow_any_disc (hr : 0 < r) (R : ℝ) :
    ∃ G : ℂ → X → X, ∀ x, p x ∈ U → ∀ t ∈ ball (0 : ℂ) R, IsFiberFlowAt p V G t x := by
  have aux (n : ℕ) : ∃ G : ℂ → X → X, ∀ x, p x ∈ U → ∀ t ∈ ball (0 : ℂ) (2 ^ n * r),
      IsFiberFlowAt p V G t x := by
    induction n with
    | zero => exact ⟨F,by simpa using hF⟩
    | succ n ih =>
      obtain ⟨G,hG⟩ := ih
      rw [pow_succ',mul_assoc]
      exact ⟨fun t x ↦ G (t / 2) (G (t / 2) x),fun x hx _ ht ↦
        fiber_flow_double_time h hG hx ht⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R / r) one_lt_two
  obtain ⟨G,hG⟩ := aux n
  exact ⟨G,fun x hx t ht ↦ hG x hx t (ball_subset_ball ((div_lt_iff₀ hr).mp hn).le ht)⟩

include h in
theorem exists_local_flow_any_disc (hp : IsProperMap p) (ho : IsOpen U) (hx : p x ∈ U)
    (R : ℝ) : ∃ G : ℂ → X → X, ∀ᶠ y in 𝓝 x, ∀ t ∈ ball (0 : ℂ) R,
      IsFiberFlowAt p V G t y := by
  obtain ⟨W,hw,hxw,hwu,r,hr,G,hG⟩ := exists_common_fiber_flow hp ho h hx
  obtain ⟨H,hH⟩ := exists_flow_any_disc (fun y hy ↦ h y (hwu hy)) hG hr R
  exact ⟨H,(hp.continuous.continuousAt.eventually (hw.eventually_mem hxw)).mono hH⟩

include h in
theorem flow_eq_of_common_time (hx : p x ∈ U) (ht : t ∈ ball (0 : ℂ) r)
    (h₁ : ∀ z ∈ ball (0 : ℂ) r, IsFiberFlowAt p V F z x)
    {s : ℝ} (hs : t ∈ ball (0 : ℂ) s)
    (hG : ∀ z ∈ ball (0 : ℂ) s, IsFiberFlowAt p V G z x) : F t x = G t x := by
  have hm : t ∈ ball (0 : ℂ) (min r s) := mem_ball.mpr
    (lt_min (mem_ball.mp ht) (mem_ball.mp hs))
  exact eqOn_flow_disc (F := F) (G := G) (x := x) (dist_nonneg.trans_lt hm)
    (fun y hy ↦ h y (hy ▸ hx))
    (fun z hz ↦ h₁ z (ball_subset_ball (min_le_left _ _) hz))
    (fun z hz ↦ hG z (ball_subset_ball (min_le_right _ _) hz)) hm

end ComplexGeometry
