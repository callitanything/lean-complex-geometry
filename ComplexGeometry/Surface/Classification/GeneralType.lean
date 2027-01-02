module

public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Surface.MinimalModel.Invariants
public import ComplexGeometry.Surface.MinimalModel.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# General type and passage to a minimal model
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- A surface of general type, as in BHPV VI, p. 246.
Neither minimality nor a projective embedding is part of the definition. -/
def IsSurfaceOfGeneralType : Prop :=
  IsCompactComplexSurface E X ∧ kodairaDimension E X = 2

variable {E X}

theorem IsCompactComplexSurface.isSurfaceOfGeneralType_iff (h : IsCompactComplexSurface E X) :
    IsSurfaceOfGeneralType E X ↔ kodairaDimension E X = 2 :=
  and_iff_right h

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

theorem MinimalModel.isSurfaceOfGeneralType_iff (P : MinimalModel E X) :
    IsSurfaceOfGeneralType E P.Space ↔ IsSurfaceOfGeneralType E X := by
  have hx : IsCompactComplexSurface E X :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,P.finrank⟩
  have hy : IsCompactComplexSurface E P.Space :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,P.finrank⟩
  let := Module.finite_of_finrank_pos (R := ℂ) (M := E) (by rw [P.finrank]; decide)
  rw [hy.isSurfaceOfGeneralType_iff, hx.isSurfaceOfGeneralType_iff, P.kodairaDimension_eq]

end ComplexGeometry
