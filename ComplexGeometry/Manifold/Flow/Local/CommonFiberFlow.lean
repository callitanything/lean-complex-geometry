module

import ComplexGeometry.Manifold.Flow.Local.CompactFiberFlow
public import ComplexGeometry.Manifold.Flow.Local.FiberFlowAt

/-!
# Gluing local flows over an open set of the base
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

theorem eqOn_flow_disc (hr : 0 < r)
    (h : ∀ y, p y = p x → HasFiberTimeCoordinate D p V y)
    (hF : ∀ t ∈ ball (0 : ℂ) r, IsFiberFlowAt p V F t x)
    (hG : ∀ t ∈ ball (0 : ℂ) r, IsFiberFlowAt p V G t x) :
    EqOn (fun t ↦ F t x) (fun t ↦ G t x) (ball 0 r) := by
  have h₀ := mem_ball_self (x := (0 : ℂ)) hr
  exact eqOn_trajectory_of_time_coordinates isOpen_ball (convex_ball _ _).isPreconnected
    (fun t ht ↦ (hF t ht).trajectory) (fun t ht ↦ (hG t ht).trajectory)
    (fun t ht ↦ h _ (hF t ht).projection) h₀
    ((hF 0 h₀).initial.trans (hG 0 h₀).initial.symm)

theorem glue_flow_disc (hp : Continuous p) (ho : IsOpen U)
    (h : ∀ x, p x ∈ U → HasFiberTimeCoordinate D p V x) (hr : 0 < r)
    (hl : ∀ x, p x ∈ U → ∃ F : ℂ → X → X, ∀ᶠ y in 𝓝 x, ∀ t ∈ ball (0 : ℂ) r,
      IsFiberFlowAt p V F t y) :
    ∃ G : ℂ → X → X, ∀ x, p x ∈ U → ∀ t ∈ ball (0 : ℂ) r, IsFiberFlowAt p V G t x := by
  classical
  let : Nonempty (ℂ → X → X) := ⟨fun _ ↦ id⟩
  choose! F hF using hl
  let G := fun t x ↦ F x t x
  refine ⟨G,?_⟩
  intro x hx t ht
  have hFx := hF x hx
  refine (hFx.self_of_nhds t ht).congr rfl ?_
  have hn : Tendsto Prod.snd (𝓝 (t,x)) (𝓝 x) := continuousAt_snd
  filter_upwards [continuousAt_fst.eventually (isOpen_ball.eventually_mem ht),
    hn.eventually hFx,hn.eventually (hp.continuousAt.eventually (ho.eventually_mem hx))]
      with z hz hy hyU
  exact eqOn_flow_disc hr (fun a ha ↦ h a (ha ▸ hyU))
    (hF z.2 hyU).self_of_nhds hy hz

theorem exists_common_fiber_flow (hp : IsProperMap p) (ho : IsOpen U)
    (h : ∀ x, p x ∈ U → HasFiberTimeCoordinate D p V x) {b : B} (hb : b ∈ U) :
    ∃ W : Set B, IsOpen W ∧ b ∈ W ∧ W ⊆ U ∧ ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → X → X,
      ∀ x, p x ∈ W → ∀ t ∈ ball (0 : ℂ) r, IsFiberFlowAt p V F t x := by
  obtain ⟨r,hr,hl⟩ := exists_flow_disc_of_proper hp (b := b) (fun x hx ↦ h x (hx ▸ hb))
  obtain ⟨W,hW,hw,hb⟩ := _root_.mem_nhds_iff.mp ((ho.eventually_mem hb).and hl)
  have hs : W ⊆ U := fun _ hc ↦ (hW hc).1
  exact ⟨W,hw,hb,hs,r,hr,glue_flow_disc hp.continuous hw
    (fun x hx ↦ h x (hs hx)) hr (fun x hx ↦ (hW hx).2 x rfl)⟩

end ComplexGeometry
