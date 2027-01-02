module

import ComplexGeometry.Manifold.Flow.Global.LongTimeDisc
public import ComplexGeometry.Manifold.Flow.Local.FiberFlowAt
import ComplexGeometry.Manifold.Flow.Global.TimeDiscAddition

/-!
# Complete holomorphic flows on compact fibers
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B : Type*} {p : X → B} {V : X → E} {F G : ℂ → X → X} {x : X} {t : ℂ}

/-- A complex additive action on the fibers above `U`, holomorphic in
time and space, with infinitesimal generator `V`. Values outside the
tube over `U` are immaterial. -/
structure IsEntireFiberFlow (p : X → B) (V : X → E) (U : Set B) (F : ℂ → X → X) : Prop where
  solution : ∀ x, p x ∈ U → ∀ t, IsFiberFlowAt p V F t x
  add : ∀ x, p x ∈ U → ∀ a b, F a (F b x) = F (a + b) x

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace D B] [T2Space X] {U : Set B}
  (h : ∀ x, p x ∈ U → HasFiberTimeCoordinate D p V x)

include h

theorem isEntireFiberFlow_of_solution
    (hF : ∀ x, p x ∈ U → ∀ t, IsFiberFlowAt p V F t x) :
    IsEntireFiberFlow p V U F := by
  refine ⟨hF,?_⟩
  intro x hx a b
  let r := max (max ‖a‖ ‖b‖) ‖a + b‖ + 1
  refine flow_add_of_mem_ball h (r := r) (fun y hy t _ ↦ hF y hy t) hx ?_ ?_ ?_
  all_goals
    simp only [mem_ball,dist_zero_right,r]
    apply lt_add_of_le_of_pos _ zero_lt_one
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem exists_entire_fiber_flow (hp : IsProperMap p) (ho : IsOpen U) :
    ∃ F, IsEntireFiberFlow p V U F := by
  classical
  let : Nonempty (ℂ → X → X) := ⟨fun _ ↦ id⟩
  choose! H hH using fun (R : ℝ) (x : X) (hx : p x ∈ U) ↦
    exists_local_flow_any_disc h hp ho hx R
  let r (s : ℂ) := ‖s‖ + 1
  have hr (s : ℂ) : s ∈ ball (0 : ℂ) (r s) := by simp [r]
  let G (s : ℂ) (y : X) := H (r s) y s y
  refine ⟨G,isEntireFiberFlow_of_solution h ?_⟩
  intro x hx t
  have ht := hH (r t) x hx
  have h₀ : G 0 x = x := ((hH _ x hx).self_of_nhds 0 (hr 0)).initial
  refine (ht.self_of_nhds t (hr t)).congr (h₀.trans (ht.self_of_nhds t (hr t)).initial.symm) ?_
  have hn : Tendsto Prod.snd (𝓝 (t,x)) (𝓝 x) := continuousAt_snd
  filter_upwards [continuousAt_fst.eventually (isOpen_ball.eventually_mem (hr t)),
    hn.eventually ht,hn.eventually (hp.continuous.continuousAt.eventually (ho.eventually_mem hx))]
      with z hz hy hyU
  exact flow_eq_of_common_time (F := H (r z.1) z.2) h hyU (hr z.1) (hH _ z.2 hyU).self_of_nhds hz hy

end ComplexGeometry
