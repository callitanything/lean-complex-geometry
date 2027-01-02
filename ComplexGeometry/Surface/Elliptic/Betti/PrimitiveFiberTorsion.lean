module

import ComplexGeometry.Surface.Elliptic.Classification.GenusZeroEulerCases
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
import ComplexGeometry.LineBundle.Picard.Chern

/-!
# The primitive fiber line also has torsion Chern class
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hb : curveGenus B = 0)
  (ha : algebraicDimension E X ≤ 1)
  (hχ : structureEulerChar E X = 0)

include f hb ha hχ

theorem exists_primitiveFiber_exponent_of_genus_zero [Nontrivial B] (b : B) :
    ∃ n : ℕ, 0 < n ∧ n • (primitiveFiberLine f.holomorphic f.surjective b).firstChern = 0 := by
  obtain ⟨n,hn,h⟩ := f.exists_fiber_exponent_of_genus_zero hb ha hχ b
  obtain ⟨e,_⟩ := primitiveFiberLine_power f.holomorphic f.surjective b
  exact ⟨fiberMultiplicity f.holomorphic f.surjective b * n,
    Nat.mul_pos (fiberMultiplicity_pos _ _ _) hn,by
      rw [e.firstChern_eq,firstChern_power,natCast_zsmul,← mul_nsmul] at h
      exact h⟩

end ComplexGeometry.IsEllipticFibration
