module

import ComplexGeometry.LineBundle.Root.Presentation.Projection
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
import ComplexGeometry.Manifold.Submersion.PairTransport
import ComplexGeometry.Manifold.Extension.RootRegularity
public import ComplexGeometry.LineBundle.Root.Presentation.Basic

/-!
# Joint submersion on a root cover away from the central fiber
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X : Type} {B T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [TopologicalSpace T] [ChartedSpace ℂ T]

theorem RootPresentation.surjective_mfderiv_pair
    {p : X → B} {f : X → T} {a : B → ℂ}
    (D : RootPresentation E (a ∘ p))
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
    {r : D.Cover} (hr : D.parameter r ≠ 0)
    (ha : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ a (p (D.projection r)))
    (hd : Surjective (mfderiv 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ)) (fun x ↦ (f x, p x)) (D.projection r))) :
    Surjective (mfderiv 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ))
      (fun y ↦ (f (D.projection y), D.parameter y)) r) := by
  exact surjective_mfderiv_pair_of_localDiffeomorph hp hf D.contMDiff_parameter
    (D.isLocalDiffeomorph_projection r) ha (isLocalDiffeomorphAt_pow hr D.positive)
    (fun y ↦ (D.parameter_pow y).symm) hd

end ComplexGeometry
