module

import ComplexGeometry.Surface.Cover.GeneralType
import ComplexGeometry.Surface.Cover.EulerSign
import ComplexGeometry.Surface.MinimalModel.GeneralTypeAlternative
public import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Topology.Covering.Quotient.CoverSeparation
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Manifold.Covering.FiniteCover

/-!
# Testing general type by connected finite topological covers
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

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y] {p : Y → X}

/-- Give the source of a compact connected covering its lifted complex structure.
Any failure of the small numerical case yields a minimal surface with
irregularity at least two and nonpositive Euler number. -/
theorem IsSurfaceOfGeneralType.model_of_cover (h : IsSurfaceOfGeneralType E X)
    (hp : IsCoveringMap p) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := t2Space_of_coveringMap hp
    letI := liftAtlas E hp.isLocalHomeomorph
    letI := isManifold_liftAtlas (F := E) (𝕜 := ℂ) hp.isLocalHomeomorph
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) Y
    eulerChar X ≤ 0 →
    (eulerChar Y = 0 ∧ IsMinimalSurface E Y ∧
      finrank ℂ (holomorphicCohomology E Y 1) = 1 ∧ firstBettiNumber Y = 2 ∧ bettiNumber Y 2 = 2) ∨
    ∃ (M : MinimalModel E Y), IsSurfaceOfGeneralType E M.Space ∧
      2 ≤ finrank ℂ (holomorphicCohomology E M.Space 1) ∧
      (letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space; eulerChar M.Space ≤ 0) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := t2Space_of_coveringMap hp
  let := liftAtlas E hp.isLocalHomeomorph
  let := isManifold_liftAtlas (F := E) (𝕜 := ℂ) hp.isLocalHomeomorph
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) Y
  intro he
  have ht := isLocalDiffeomorph_liftAtlas (F := E) (𝕜 := ℂ) hp.isLocalHomeomorph
  have hu := h.of_surjective ht.contMDiff (surjective_of_compact_localDiffeomorph ht)
  exact hu.model_of_eulerChar_nonpos ((eulerChar_nonpos_iff_of_localDiffeomorph ht).mpr he)

theorem IsSurfaceOfGeneralType.model_of_cover_betti_ne_two (h : IsSurfaceOfGeneralType E X)
    (hp : IsCoveringMap p) (hb : firstBettiNumber Y ≠ 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := t2Space_of_coveringMap hp
    letI := liftAtlas E hp.isLocalHomeomorph
    letI := isManifold_liftAtlas (F := E) (𝕜 := ℂ) hp.isLocalHomeomorph
    eulerChar X ≤ 0 → ∃ (M : MinimalModel E Y), IsSurfaceOfGeneralType E M.Space ∧
      2 ≤ finrank ℂ (holomorphicCohomology E M.Space 1) ∧
      (letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space; eulerChar M.Space ≤ 0) := by
  intro he
  exact (h.model_of_cover hp he).resolve_left (fun hx ↦ hb hx.2.2.2.1)

end ComplexGeometry
