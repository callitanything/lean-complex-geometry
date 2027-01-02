module

import ComplexGeometry.Surface.MinimalModel.GeneralTypeEuler
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.GeneralType
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
import ComplexGeometry.Surface.MinimalModel.Cohomology
import ComplexGeometry.Surface.MinimalModel.Existence

/-!
# The possible minimal models when the Euler number is nonpositive
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem IsSurfaceOfGeneralType.model_of_eulerChar_nonpos (h : IsSurfaceOfGeneralType E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X ≤ 0 →
    (eulerChar X = 0 ∧ IsMinimalSurface E X ∧
      finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ firstBettiNumber X = 2 ∧ bettiNumber X 2 = 2) ∨
    ∃ (M : MinimalModel E X), IsSurfaceOfGeneralType E M.Space ∧
      2 ≤ finrank ℂ (holomorphicCohomology E M.Space 1) ∧
      (letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space; eulerChar M.Space ≤ 0) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  intro he
  rcases le_or_gt (finrank ℂ (holomorphicCohomology E X 1)) 1 with hq|hq
  · exact .inl ((h.small_irregularity_euler_alternative hq).resolve_left he.not_gt)
  obtain ⟨M⟩ := nonempty_minimalModel (X := X) h.1.dimension
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  have hχ := M.eulerChar_eq
  rw [topologicalEulerChar_eq_eulerChar X, topologicalEulerChar_eq_eulerChar M.Space] at hχ
  rw [M.finrank_holomorphicCohomology_eq 1] at hq
  exact .inr ⟨M,M.isSurfaceOfGeneralType_iff.mpr h,hq,by omega⟩

end ComplexGeometry
