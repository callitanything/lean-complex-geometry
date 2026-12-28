module

public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import TauCeti.Geometry.Manifold.Complex.EulerClass

/-!
# Euler numbers in positive complex dimension

Evaluation of the complex tangent Euler class on the canonical
fundamental class gives the topological Euler characteristic.
-/

public section

open TauCeti Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace ComplexGeometry

open Singular

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {r : ℕ} (hd : finrank ℂ E = r + 1)
  [CompactSpace M]

theorem eval_tangentEuler_eq_eulerChar :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M
    ((complexFundamentalOrientation M hd).evalFundamentalClass (real_dimension_of_complex hd)
      integerCoefficients.{0} (ContinuousMap.id M)
      (complexEulerClass E (TangentSpace 𝓘(ℂ,E) : M → Type) hd)).down =
      eulerChar M := by
  let := InnerProductSpace.rclikeToReal ℂ E
  rw [complexEulerClass_tangentSpace_eq_eulerClass, complexFundamentalOrientation]
  exact Manifold.Orientation.evalFundamentalClass_eulerClass_eq_eulerChar
    (n := 2 * r + 1) (real_dimension_of_complex hd)
    ((complexManifoldOrientation E M).reindex (finCongr (by rw [hd]; omega)))

theorem eulerChar_eq_zero_of_torsion_tangentEuler
    (ht : ∃ k : ℤ, k ≠ 0 ∧
      k • complexEulerClass E (TangentSpace 𝓘(ℂ,E) : M → Type) hd = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M
    eulerChar M = 0 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M
  obtain ⟨k,hk,h⟩ := ht
  let L := (complexFundamentalOrientation M hd).evalFundamentalClass
    (real_dimension_of_complex hd) integerCoefficients.{0} (ContinuousMap.id M)
  have hz := congrArg L h
  rw [map_zsmul, map_zero] at hz
  rw [← eval_tangentEuler_eq_eulerChar hd]
  exact congrArg ULift.down ((smul_eq_zero.mp hz).resolve_left hk)

end ComplexGeometry
