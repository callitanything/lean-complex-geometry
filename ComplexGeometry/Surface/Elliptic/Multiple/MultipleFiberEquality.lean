module

import ComplexGeometry.Surface.Elliptic.Equality.SimplePrimitiveEquality
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveFiberDifferential
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity

/-!
# The critical values in the case of equality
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
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hχ : structureEulerChar E X = 0)

include hm hχ

theorem regularValue_iff_multiplicity_one_of_euler_eq_zero (b : B) :
    (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ↔
      fiberMultiplicity f.holomorphic f.surjective b = 1 := by
  rw [regularValue_iff_primitiveFiber f.holomorphic f.surjective b]
  exact and_iff_left (f.isDefiningSection_of_euler_eq_zero hm hχ b)

theorem regularPoint_iff_multiplicity_one_of_euler_eq_zero (x : X) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) ↔
      fiberMultiplicity f.holomorphic f.surjective (p x) = 1 := by
  refine ⟨fun h ↦ ((surjective_mfderiv_iff_primitiveFiber f.holomorphic f.surjective
    (x := x) rfl).mp h).1,fun h ↦ ?_⟩
  exact (f.regularValue_iff_multiplicity_one_of_euler_eq_zero hm hχ (p x)).mpr h x rfl

theorem submersion_of_euler_eq_zero
    (h : ∀ b, fiberMultiplicity f.holomorphic f.surjective b = 1) :
    ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
  fun x ↦ (f.regularPoint_iff_multiplicity_one_of_euler_eq_zero hm hχ x).mpr (h (p x))

end ComplexGeometry.IsEllipticFibration
