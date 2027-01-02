module

import ComplexGeometry.Manifold.Submersion.FiberParameterDifferential
public import ComplexGeometry.Manifold.Flow.Global.Basic
import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction
import ComplexGeometry.Manifold.Flow.Global.FiberOrbit

/-!
# Local coordinates from the orbit of a holomorphic section
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B D : Type*} [TopologicalSpace B] [NormedAddCommGroup D]
  [NormedSpace ℂ D] [ChartedSpace D B]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
  [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,D) ∞ B]
  {p : X → B} {V : X → E} {U : Set B} {F : ℂ → X → X} {b : B}
  {σ : B → X} {t : ℂ}
  (e : E ≃ₗ[ℂ] ℂ × D) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ p)
  (hF : IsEntireFiberFlow p V U F) (ho : IsOpen U) (hb : b ∈ U)

variable (hσ : ∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ σ c ∧ p (σ c) = c)

include hF ho hb hσ

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,E) ∞ X]
    [IsManifold 𝓘(ℂ,D) ∞ B] in
theorem orbit_coordinate_properties (t : ℂ) :
    ∀ᶠ z in 𝓝 (t,b), ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ,D)) 𝓘(ℂ,E) ∞
      (fun w : ℂ × B ↦ F w.1 (σ w.2)) z ∧ p (F z.1 (σ z.2)) = z.2 := by
  have ha : Tendsto Prod.snd (𝓝 (t,b)) (𝓝 b) := continuousAt_snd
  filter_upwards [ha.eventually hσ,ha.eventually (ho.eventually_mem hb)] with z hz hz'
  have hx : p (σ z.2) ∈ U := by rw [hz.2]; exact hz'
  refine ⟨?_,(hF.projection hx z.1).trans hz.2⟩
  exact (hF.holomorphic hx z.1).comp (f := fun w ↦ (w.1,σ w.2)) z
    (contMDiff_fst.contMDiffAt.prodMk (hz.1.comp z contMDiff_snd.contMDiffAt))

include e hp in
theorem isLocalDiffeomorphAt_orbit_coordinate (hn : V (F t (σ b)) ≠ 0) :
    IsLocalDiffeomorphAt (𝓘(ℂ).prod 𝓘(ℂ,D)) 𝓘(ℂ,E) ∞
      (fun w : ℂ × B ↦ F w.1 (σ w.2)) (t,b) := by
  have h := orbit_coordinate_properties hF ho hb hσ t
  have hx : p (σ b) ∈ U := by rw [hσ.self_of_nhds.2]; exact hb
  apply isLocalDiffeomorphAt_of_fiber_parameter e (hp _) (h.mono fun _ hz ↦ hz.1)
    (h.mono fun _ hz ↦ hz.2)
  exact IsEntireFiberFlow.injective_trajectory (hF.trajectory hx) hn

end ComplexGeometry
