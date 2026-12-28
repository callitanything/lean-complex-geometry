module

public import ComplexGeometry.Manifold.Flow.Local.CommonFibreFlow

/-!
# The addition law for trajectories on a time disc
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
  (h : ∀ x, p x ∈ U → HasFibreTimeCoordinate D p V x)
  (hF : ∀ x, p x ∈ U → ∀ t ∈ ball (0 : ℂ) r, IsFibreFlowAt p V F t x)

include h hF

theorem flow_add_of_mem_ball (hx : p x ∈ U) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) r)
    (hb : b ∈ ball (0 : ℂ) r) (hab : a + b ∈ ball (0 : ℂ) r) :
    F a (F b x) = F (a + b) x := by
  let S := ball (0 : ℂ) r ∩ ball (-b) r
  have hS (z : ℂ) : z ∈ S ↔ z ∈ ball (0 : ℂ) r ∧ z + b ∈ ball (0 : ℂ) r := by
    simp only [S,mem_inter_iff,mem_ball,dist_eq_norm,sub_neg_eq_add,sub_zero]
  have h₀ : (0 : ℂ) ∈ S :=
    (hS 0).mpr ⟨mem_ball_self (dist_nonneg.trans_lt hb),by simpa using hb⟩
  have hy : p (F b x) ∈ U := by rw [(hF x hx b hb).projection]; exact hx
  have he : EqOn (fun t ↦ F t (F b x)) (fun t ↦ F (t + b) x) S := by
    refine eqOn_trajectory_of_time_coordinates (D := D) (p := p) (V := V)
      (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      ?_ ?_ ?_ h₀ ?_
    · exact fun t ht ↦ (hF _ hy t ht.1).trajectory
    · exact fun t ht ↦ (hF _ hx (t + b) ((hS t).mp ht).2).trajectory.translate
    · intro t ht
      apply h
      rw [(hF _ hy t ht.1).projection]
      exact hy
    · simpa only [zero_add] using (hF _ hy 0 h₀.1).initial
  exact he ((hS a).mpr ⟨ha,hab⟩)

theorem flow_double_eq_translate (hx : p x ∈ U) {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) r) (hb : b ∈ ball (0 : ℂ) r) (hd : a - b ∈ ball (0 : ℂ) r)
    (hc : a + (a - b) ∈ ball (0 : ℂ) r) :
    F a (F a x) = F (a + (a - b)) (F b x) := by
  have hy : p (F b x) ∈ U := by rw [(hF x hx b hb).projection]; exact hx
  rw [← flow_add_of_mem_ball h hF hy ha hd hc,
    flow_add_of_mem_ball h hF hx hd hb (by simpa using ha),sub_add_cancel]

end ComplexGeometry
