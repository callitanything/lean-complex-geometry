module

import ComplexGeometry.Surface.Bielliptic.Albanese.Surjection
import ComplexGeometry.Manifold.Submersion.FiberPairDifferential
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.EllipticBundle.Coordinates

/-!
# Joint submersion along a regular bi-elliptic fiber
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
  {U : Opens B} {K : Submodule ℤ ℂ} [DiscreteTopology K] [IsZLattice ℝ K]
  {f : fiberTube hp.continuous U → EllipticQuotient K}
  (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)

include hf in
theorem surjective_mfderiv_pair_of_biellipticFiber (a : U)
    (hd : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hF : let A := regularFiberAtlas e hp a.val hd
          letI := A.chartedSpace
          IsBiellipticSurface F ↥(p ⁻¹' {a.val}))
    (hs : Surjective (f ∘ fiberToTube hp a)) (x : fiberTube hp.continuous U)
    (hx : tubeProjection hp.continuous U x = a) :
    Surjective (mfderiv 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ))
      (fun y ↦ (f y, tubeProjection hp.continuous U y)) x) := by
  let A := regularFiberAtlas e hp a.val hd
  let := A.chartedSpace
  let := A.isManifold
  obtain ⟨z, rfl⟩ : x ∈ range (fiberToTube hp a) := by
    rw [range_fiberToTube hp a]
    exact hx
  apply surjective_mfderiv_pair_of_fiber (contMDiff_tubeProjection hp U) hf
    (contMDiff_fiberToTube hp a A.contMDiff_val)
    (tubeProjection_fiberToTube hp a) z
  · exact surjective_mfderiv_tubeProjection hp _ (hd z.val z.property)
  · exact hF.surjective_mfderiv_of_surjective
      (hf.comp (contMDiff_fiberToTube hp a A.contMDiff_val)) hs z

end ComplexGeometry
