module

public import ComplexGeometry.Sheaf.HolomorphicDeRham.Euler
public import ComplexGeometry.LineBundle.Cohomology.SerreEuler

/-! # The Euler characteristic of a compact complex surface -/

@[expose] public noncomputable section

open Module IsManifold TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry.HolomorphicDeRham

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X]

/-- The outer terms of the holomorphic de Rham Euler sum agree on a surface. -/
theorem eulerChar_eq_two_structure (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    TauCeti.eulerChar X = 2 * structureEulerChar E X - moduleEulerChar (cotangent E X) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  have h := canonical_holomorphicEulerChar (E := E) (X := X)
  rw [d] at h
  norm_num at h
  rw [eulerChar_eq X d, h]
  ring

end ComplexGeometry.HolomorphicDeRham
