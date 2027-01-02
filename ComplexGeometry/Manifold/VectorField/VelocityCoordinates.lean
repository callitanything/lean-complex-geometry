module

import ComplexGeometry.Manifold.VectorField.VelocityDifferential
import ComplexGeometry.Manifold.Embedding.SliceCoordinates
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The velocity in an arbitrary holomorphic coordinate system
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {x : X} {V : X → E}

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem modelDifferential_vector_comp {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : X → D} {g : D → F}
    (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ p x)
    (hg : DifferentiableAt ℂ g (p x)) (v : E) :
    modelDifferential E F (g ∘ p) x v = fderiv ℂ g (p x) (modelDifferential E D p x v) := by
  unfold modelDifferential
  rw [mfderiv_comp x hg.mdifferentiableAt (hp.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  rfl

theorem IsHolomorphicVectorFieldAt.contMDiffAt_modelDifferential {q : X → D}
    (hv : IsHolomorphicVectorFieldAt V x) (hq : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ q x) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ (fun y ↦ modelDifferential E D q y (V y)) x := by
  apply (hv.differential hq).congr_of_eventuallyEq
  filter_upwards [] with y
  exact (tangentCoordChange_self (I := 𝓘(ℂ,D)) (mem_extChartAt_source (q y))
    (v := modelDifferential E D q y (V y))).symm

theorem IsHolomorphicVectorFieldAt.in_coordinates {q : X → D}
    (hv : ∀ᶠ y in 𝓝 x, IsHolomorphicVectorFieldAt V y)
    (hq : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ q x) :
    ∀ᶠ z in 𝓝 (q x), ContDiffAt ℂ ∞
      ((fun y ↦ modelDifferential E D q y (V y)) ∘ hq.localInverse) z := by
  have he : hq.localInverse (q x) = x := hq.localInverse_left_inv hq.localInverse_mem_target
  have ht := hq.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt.tendsto
  rw [he] at ht
  filter_upwards [ht.eventually (hv.and (eventually_isLocalDiffeomorphAt hq)),
    eventually_isLocalDiffeomorphAt hq.localInverse_isLocalDiffeomorphAt] with z hz hz'
  exact ((hz.1.contMDiffAt_modelDifferential hz.2.contMDiffAt).comp z hz'.contMDiffAt).contDiffAt

end ComplexGeometry
