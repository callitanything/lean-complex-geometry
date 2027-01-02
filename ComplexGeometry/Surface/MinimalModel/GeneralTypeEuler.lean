module

import ComplexGeometry.Surface.Classification.Table.GeneralTypeZero
import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
import ComplexGeometry.Surface.MinimalModel.Cohomology
import ComplexGeometry.Surface.MinimalModel.Existence
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.MinimalModel.Invariants

/-!
# Euler number and contractions for general type in small irregularity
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
  (M : MinimalModel E X)

theorem MinimalModel.steps_le_eulerChar_of_generalType
    (h : IsSurfaceOfGeneralType E X) (hq : Module.finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) ≤ eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  rw [M.finrank_holomorphicCohomology_eq 1] at hq
  have hn := M.minimal.eulerChar_nonneg_of_small_irregularity
    (M.isSurfaceOfGeneralType_iff.mpr h) hq
  have he := M.eulerChar_eq
  rw [topologicalEulerChar_eq_eulerChar X, topologicalEulerChar_eq_eulerChar M.Space] at he
  omega

theorem IsSurfaceOfGeneralType.small_irregularity_euler_alternative
    (h : IsSurfaceOfGeneralType E X) (hq : Module.finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X ∨ eulerChar X = 0 ∧ IsMinimalSurface E X ∧
      Module.finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ firstBettiNumber X = 2 ∧ bettiNumber X 2 = 2 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  by_cases he : 0 < eulerChar X
  · exact .inl he
  obtain ⟨P⟩ := nonempty_minimalModel (X := X) h.1.dimension
  have hl := P.steps_le_eulerChar_of_generalType h hq
  have hm := P.minimal_iff_steps_eq_zero.mpr (by omega)
  rcases hm.small_irregularity_euler_alternative h hq with ht|⟨ht,hq',ha,hb,_⟩
  · exact (he ht).elim
  · exact .inr ⟨ht,hm,hq',ha,hb⟩

end ComplexGeometry
