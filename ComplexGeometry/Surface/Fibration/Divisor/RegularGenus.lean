module

import ComplexGeometry.Surface.Fibration.Divisor.FiberGenus
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The regular genus from one connected fiber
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
theorem genus_regularFiber_eq (hb : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFiberAtlas e hp b hb).genus = (regularFiberAtlas e hp c hd).genus := by
  have hall := fun z ↦
    (isPathConnected_fiber_of_one_regularFiber hp hp.continuous.isProperMap hd hc z).isConnected
  rw [← finrank_divisorStructure_regular hp b e hb]
  exact finrank_divisorStructure_fiber_eq_genus hp c hall e hd b

end ComplexGeometry
