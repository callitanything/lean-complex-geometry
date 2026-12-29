module

public import ComplexGeometry.Surface.Classification.Table.EulerMinimality
public import ComplexGeometry.Surface.Classification.EnriquesKodaira

/-!
# Vanishing of the topological Euler characteristic in nonpositive Kodaira dimension
-/

@[expose] public noncomputable section

open TauCeti Module
open scoped ContDiff Manifold

namespace ComplexGeometry

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- Only the three numerical conditions on the original surface are used. -/
theorem zero_euler_iff (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X ≤ 0 ↔
    IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X ∨
      (IsClassVII E X ∧ bettiNumber X 2 = 0) :=
  zero_euler_iff_of_classes d MinimalModel.exists_hasClass

theorem zero_euler_kodaira_zero_iff (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ∧ kodairaDimension E X = 0 ↔
      IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X :=
  zero_euler_kodaira_zero_iff_of_classes d MinimalModel.exists_hasClass

theorem zero_euler_kodaira_bot_iff (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X = ⊥ ↔
      IsClassVII E X ∧ bettiNumber X 2 = 0 :=
  zero_euler_kodaira_bot_iff_of_classes d MinimalModel.exists_hasClass

theorem eulerChar_zero_iff_of_kodaira_zero (d : finrank ℂ E = 2)
    (hk : kodairaDimension E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ↔ IsMinimalSurface E X ∧ firstBettiNumber X ≠ 0 := by
  obtain ⟨M⟩ := nonempty_minimalModel (X := X) d
  obtain ⟨_,hc⟩ := M.exists_hasClass
  exact M.eulerChar_zero_iff_of_kodaira_zero_of_hasClass hc hk

end ComplexGeometry
