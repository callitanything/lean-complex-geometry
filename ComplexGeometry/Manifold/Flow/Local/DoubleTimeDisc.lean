module

import ComplexGeometry.Manifold.Flow.Global.TimeDiscAddition
public import ComplexGeometry.Manifold.Flow.Local.FiberFlowAt

/-!
# Doubling the time disc of a fiberwise flow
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

include h hF

theorem isTrajectoryAt_double_time (hx : p x ∈ U) (ht : t / 2 ∈ ball (0 : ℂ) r) :
    IsTrajectoryAt V (fun s ↦ F (s / 2) (F (s / 2) x)) t := by
  let b := t / 2
  have hb : b ∈ ball (0 : ℂ) r := ht
  have hr : 0 < r := dist_nonneg.trans_lt ht
  have hy : p (F b x) ∈ U := by rw [(hF x hx b hb).projection]; exact hx
  have he : t + -b = b := by dsimp [b]; ring
  have htr := (hF _ hy _ (show t + -b ∈ ball (0 : ℂ) r by rw [he]; exact hb)).trajectory.translate
  refine htr.congr ?_
  have ha : ContinuousAt (fun s : ℂ ↦ s / 2) t := by fun_prop
  have hd : t / 2 - b ∈ ball (0 : ℂ) r := by rw [show t / 2 = b from rfl,sub_self]; exact mem_ball_self hr
  have hc : t / 2 + (t / 2 - b) ∈ ball (0 : ℂ) r := by simpa [b] using ht
  filter_upwards [ha.eventually (isOpen_ball.eventually_mem ht),
    (ha.sub continuousAt_const).eventually (isOpen_ball.eventually_mem hd),
    (ha.add (ha.sub continuousAt_const)).eventually (isOpen_ball.eventually_mem hc)]
    with s hs hs' hs''
  have hs₁ : s + -b = s / 2 + (s / 2 - b) := by ring
  exact (flow_double_eq_translate h hF hx hs hb hs' hs'').trans
    (congrArg (fun u ↦ F u (F b x)) hs₁.symm)

theorem fiber_flow_double_time (hx : p x ∈ U) (ht : t ∈ ball (0 : ℂ) (2 * r)) :
    IsFiberFlowAt p V (fun s y ↦ F (s / 2) (F (s / 2) y)) t x := by
  have hs : t / 2 ∈ ball (0 : ℂ) r := by
    rw [mem_ball,dist_zero_right,norm_div,Complex.norm_ofNat,div_lt_iff₀ (by norm_num),mul_comm]
    simpa only [mem_ball,dist_zero_right] using ht
  have h₁ := hF x hx _ hs
  have hy : p (F (t / 2) x) ∈ U := h₁.projection ▸ hx
  have h₂ := hF _ hy _ hs
  have ha : ContMDiffAt ((𝓘(ℂ)).prod 𝓘(ℂ,E)) 𝓘(ℂ) ∞
      (fun z : ℂ × X ↦ z.1 / 2) (t,x) :=
    (show ContDiffAt ℂ ∞ (fun s : ℂ ↦ s / 2) t from
      contDiffAt_id.div_const _).contMDiffAt.comp (t,x) contMDiff_fst.contMDiffAt
  have hc : ContMDiffAt ((𝓘(ℂ)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) ∞
      (fun z : ℂ × X ↦ F (z.1 / 2) z.2) (t,x) :=
    h₁.holomorphic.comp (f := fun z ↦ (z.1 / 2,z.2)) (t,x)
      (ha.prodMk contMDiff_snd.contMDiffAt)
  refine ⟨by simp only [zero_div,h₁.initial],h₂.projection.trans h₁.projection,
    ?_,isTrajectoryAt_double_time h hF hx hs⟩
  exact h₂.holomorphic.comp (f := fun z ↦ (z.1 / 2,F (z.1 / 2) z.2)) (t,x) (ha.prodMk hc)

end ComplexGeometry
