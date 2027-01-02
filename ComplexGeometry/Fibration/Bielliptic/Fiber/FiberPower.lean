module

import ComplexGeometry.Surface.Bielliptic.Presentation.Torus
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.Surface.Classification.Basic

/-!
# The twelfth canonical power along a regular bi-elliptic fiber
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

theorem bielliptic_regularFiber (a : B) (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hF : let A := regularFiberAtlas e hp a hd
          letI := A.chartedSpace
          IsBiellipticSurface F ↥(p ⁻¹' {a})) :
    IsConnected (p ⁻¹' {a}) ∧ bettiNumber ↥(p ⁻¹' {a}) 1 = 2 ∧
      ((canonicalLine E X).power 12).IsTrivialOnRegularFiber e hp a hd := by
  let A := regularFiberAtlas e hp a hd
  let := A.chartedSpace
  let := A.isManifold
  let := hF.1.hausdorff
  let := hF.1.compact
  let := hF.1.connected
  refine ⟨isConnected_iff_connectedSpace.mpr inferInstance, hF.2.1, ?_⟩
  apply (LineCocycle.isTrivialOnRegularFiber_canonicalPower_iff e hp a hd 12).mpr
  change (canonicalOrder F ↥(p ⁻¹' {a}) : ℤ) ∣ 12
  exact (mem_trivialDegrees_iff_order_dvd F ↥(p ⁻¹' {a}) 12).mp
    (hF.hasTorusCover.twelve_mem_trivialDegrees hF.1.dimension)

end ComplexGeometry
