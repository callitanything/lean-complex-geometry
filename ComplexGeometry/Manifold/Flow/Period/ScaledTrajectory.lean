module

public import ComplexGeometry.Manifold.Flow.Global.Basic
import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Change of time under a rescaling of the velocity
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {V : X → E} {γ η : ℂ → X} {z : ℂ}

theorem IsHolomorphicTrajectory.mul_time (hg : IsHolomorphicTrajectory V γ) {c : ℂ}
    {W : X → E} (hv : ∀ t, c • V (γ t) = W (γ t)) :
    IsHolomorphicTrajectory W (fun t ↦ γ (c * t)) := by
  let f := fun t : ℂ ↦ c * t
  have hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f := (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨hg.holomorphic.comp hf,?_⟩
  intro t
  change modelDifferential ℂ E (γ ∘ f) t 1 = W (γ (f t))
  unfold modelDifferential
  rw [mfderiv_comp _ (hg.holomorphic.contMDiffAt.mdifferentiableAt (by simp))
    (hf.contMDiffAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  change modelDifferential ℂ E γ (f t) (fderiv ℂ f t 1) = W (γ (f t))
  have h₁ : fderiv ℂ f t 1 = c := by
    exact ((hasDerivAt_id' t).const_mul c).deriv.trans (mul_one c)
  rw [h₁,← hv,← hg.velocity,← map_smul,smul_eq_mul,mul_one]

variable [T2Space X] {B D : Type*} [TopologicalSpace B] [NormedAddCommGroup D]
  [NormedSpace ℂ D] [ChartedSpace D B] {p : X → B}
  {W : X → E} {F G : ℂ → X → X} {U T : Set B} {b : B}

theorem IsEntireFiberFlow.scale (hF : IsEntireFiberFlow p V U F)
    (hG : IsEntireFiberFlow p W T G) (hb : b ∈ U) (hb' : b ∈ T) {c : ℂ}
    (h : ∀ x, p x = b → HasFiberTimeCoordinate D p V x)
    (hs : ∀ x, p x = b → c • W x = V x) {x : X} (hx : p x = b) (t : ℂ) :
    F t x = G (c * t) x := by
  have hu : p x ∈ U := hx ▸ hb
  have ht : p x ∈ T := hx ▸ hb'
  have hg := (hG.trajectory ht).mul_time
    (fun z ↦ hs _ ((hG.projection ht z).trans hx))
  have he : F 0 x = G (c * 0) x := by rw [mul_zero,hF.initial hu,hG.initial ht]
  exact eqOn_trajectory_of_time_coordinates isOpen_univ isPreconnected_univ
    (fun z _ ↦ (hF.solution x hu z).trajectory)
    (fun z _ ↦ isHolomorphicTrajectory_iff_forall.mp hg z)
    (fun z _ ↦ h _ ((hF.projection hu z).trans hx)) (mem_univ 0) he (mem_univ t)

end ComplexGeometry
