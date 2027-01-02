module

import ComplexGeometry.Manifold.VectorField.VelocityDifferential
import ComplexGeometry.Manifold.Extension.RootRegularity
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity

/-!
# Tangency to a power implies tangency to the root parameter
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {p : X → Y} {V : X → E}

theorem velocity_zero_of_dense (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    (hv : ∀ y, IsHolomorphicVectorFieldAt V y) {S : Set X} (hs : Dense S)
    (ht : ∀ z ∈ S, modelDifferential E F p z (V z) = 0) (x : X) :
    modelDifferential E F p x (V x) = 0 := by
  have hd := ((hv x).differential (hp x)).continuousAt
  have he : tangentCoordChange 𝓘(ℂ,F) (p x) (p x) (p x)
      (modelDifferential E F p x (V x)) = 0 := by
    apply tendsto_nhds_unique_of_frequently_eq hd.tendsto tendsto_const_nhds
    apply (mem_closure_iff_frequently.mp (hs x)).mono
    intro y hy
    rw [ht y hy,map_zero]
  rw [tangentCoordChange_self (by simp)] at he
  exact he

omit [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem velocity_zero_of_pow {u : X → ℂ} {m : ℕ} (hm : 0 < m)
    (hu : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ u) (ho : IsOpenMap u)
    (hv : ∀ y, IsHolomorphicVectorFieldAt V y)
    (ht : ∀ z, modelDifferential E ℂ (fun y ↦ u y ^ m) z (V z) = 0) (x : X) :
    modelDifferential E ℂ u x (V x) = 0 := by
  apply velocity_zero_of_dense hu hv ((dense_compl_singleton (0 : ℂ)).preimage ho) _ x
  intro z hz
  have h := isLocalDiffeomorphAt_pow (show u z ≠ 0 from hz) hm
  let e : ℂ ≃L[ℂ] ℂ := h.mfderivToContinuousLinearEquiv (by simp)
  apply e.injective
  rw [map_zero]
  exact (DFunLike.congr_fun (mfderiv_comp z (h.mdifferentiableAt (by simp))
    (hu.mdifferentiableAt (by simp))) (V z)).symm.trans (ht z)

end ComplexGeometry
