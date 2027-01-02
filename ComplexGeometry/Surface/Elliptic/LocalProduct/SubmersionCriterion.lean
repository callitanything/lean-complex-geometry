module

import ComplexGeometry.Surface.Elliptic.Discriminant.EulerSmoothSupport
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberEquality
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveFiberDifferential

/-!
# Regularity of every fiber via the Euler characteristic and multiplicities
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

include f hm

theorem euler_eq_zero_of_submersion (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    structureEulerChar E X = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := f.base_properties
  apply (f.euler_eq_zero_iff_primitiveFiber hm).mpr
  exact fun b ↦ ((regularValue_iff_primitiveFiber f.holomorphic f.surjective b).mp
    (fun x _ ↦ hd x)).2

theorem submersion_iff_euler_eq_zero [CompactSpace B] [ConnectedSpace B] [Nontrivial B] :
    (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ↔
      structureEulerChar E X = 0 ∧ ∀ b, fiberMultiplicity f.holomorphic f.surjective b = 1 := by
  refine ⟨fun hd ↦ ⟨f.euler_eq_zero_of_submersion hm hd,fun b ↦ ?_⟩,
    fun h ↦ f.submersion_of_euler_eq_zero hm h.1 h.2⟩
  exact ((regularValue_iff_primitiveFiber f.holomorphic f.surjective b).mp (fun x _ ↦ hd x)).1

end ComplexGeometry.IsEllipticFibration
