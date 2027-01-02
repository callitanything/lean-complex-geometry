module

import ComplexGeometry.Manifold.Flow.Local.ProductTimeCoordinate
import ComplexGeometry.Manifold.VectorField.VelocityCoordinates
import ComplexGeometry.Manifold.Submersion.SubmersionChart
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Embedding.SliceCoordinates

/-!
# Time coordinates adapted to a holomorphic submersion
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {x : X} {V : X → E}
  {B : Type*} [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ,D) ∞ B]
  {p : X → B}

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem modelDifferential_snd_of_vertical {q : X → ℂ × D} (hq : ContMDiffAt 𝓘(ℂ,E)
    𝓘(ℂ,ℂ × D) ∞ q x) (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ p x)
    {b : B} (hb : p x ∈ (chartAt D b).source) (he : ∀ y, (q y).2 = chartAt D b (p y))
    {v : E} (ht : modelDifferential E D p x v = 0) :
    (modelDifferential E (ℂ × D) q x v).2 = 0 := by
  have hd := modelDifferential_vector_comp hq (g := Prod.snd) differentiableAt_snd v
  rw [hasFDerivAt_snd.fderiv] at hd
  change ContinuousLinearMap.snd ℂ ℂ D _ = _
  rw [← hd,show Prod.snd ∘ q = chartAt D b ∘ p from funext he]
  have hc : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,D) ∞ (chartAt D b) (p x) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hb
  unfold modelDifferential
  rw [mfderiv_comp x (hc.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))]
  change modelDifferential D D (chartAt D b) (p x) (modelDifferential E D p x v) = 0
  rw [ht,map_zero]

theorem exists_fiber_time_coordinate [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
    (e : E ≃ₗ[ℂ] ℂ × D) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ p)
    (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) p x))
    (hv : ∀ᶠ y in 𝓝 x, IsHolomorphicVectorFieldAt V y) (hn : V x ≠ 0)
    (ht : ∀ᶠ y in 𝓝 x, modelDifferential E D p y (V y) = 0) :
    ∃ φ : X → ℂ × D, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × D) ∞ φ x ∧
      (∀ y, (φ y).2 = chartAt D (p x) (p y)) ∧
      ∀ᶠ y in 𝓝 x, modelDifferential E (ℂ × D) φ y (V y) = (1,0) := by
  obtain ⟨u,hq⟩ := exists_local_coordinates e hp hd
  let q : X → ℂ × D := fun y ↦ (u (chartAt E x y), chartAt D (p x) (p y))
  change IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × D) ∞ q x at hq
  let f := fun z ↦ (modelDifferential E (ℂ × D) q (hq.localInverse z)
    (V (hq.localInverse z))).1
  have hf : ∀ᶠ z in 𝓝 (q x), ContDiffAt ℂ ∞ f z :=
    (IsHolomorphicVectorFieldAt.in_coordinates hv hq).mono fun _ hz ↦ hz.fst
  have hq' := eventually_isLocalDiffeomorphAt hq
  have he : ∀ᶠ y in 𝓝 x, modelDifferential E (ℂ × D) q y (V y) = (f (q y),0) := by
    filter_upwards [ht,hq',hq.localInverse.open_target.mem_nhds hq.localInverse_mem_target,
      hp.continuous.continuousAt.preimage_mem_nhds
        ((chartAt D (p x)).open_source.mem_nhds (mem_chart_source D (p x)))] with y hy hyq hyl hyp
    refine Prod.ext ?_ (modelDifferential_snd_of_vertical hyq.contMDiffAt (hp y) hyp
      (fun _ ↦ rfl) hy)
    simp only [f,hq.localInverse_left_inv hyl]
  have hf₀ : f (q x) ≠ 0 := by
    have hi : Injective (modelDifferential E (ℂ × D) q x) :=
      (hq.mfderivToContinuousLinearEquiv (by simp)).injective
    intro h
    apply hn
    exact hi (by rw [map_zero,he.self_of_nhds,h]; rfl)
  obtain ⟨G,hG,h₂,h₁⟩ := exists_product_time_coordinate hf hf₀
  refine ⟨G ∘ q,hq.comp _ _ hG,fun y ↦ h₂ (q y),?_⟩
  filter_upwards [he,hq',hq.contMDiffAt.continuousAt.eventually
    (h₁.and (eventually_isLocalDiffeomorphAt hG))] with y hy hyq hyg
  rw [modelDifferential_vector_comp hyq.contMDiffAt
    (hyg.2.contMDiffAt.contDiffAt.differentiableAt (by simp)),hy,hyg.1]

end ComplexGeometry
