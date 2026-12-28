module

public import ComplexGeometry.Surface.Fibration.Divisor.FibreGenus
public import ComplexGeometry.Fibration.Connected.SingleRegularFibre

/-!
# The regular genus from one connected fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c}))

include hc in
theorem genus_regularFibre_eq (hb : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFibreAtlas e hp b hb).genus = (regularFibreAtlas e hp c hd).genus := by
  have hall := fun z ↦
    (isPathConnected_fibre_of_one_regularFibre hp hp.continuous.isProperMap hd hc z).isConnected
  rw [← finrank_divisorStructure_regular hp b e hb]
  exact finrank_divisorStructure_fibre_eq_genus hp c hall e hd b

end ComplexGeometry
