module

import ComplexGeometry.Surface.Elliptic.Classification.GenusZeroCohomology
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# Vanishing criteria from the Euler characteristic over a genus zero base
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hb : curveGenus B = 0)

include f hb

theorem subsingleton_first_iff_of_genus_zero :
    Subsingleton (holomorphicCohomology E X 1) ↔ 1 ≤ structureEulerChar E X := by
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf E X).finiteDimensional_cohomology 1
  rw [← finrank_zero_iff (R := ℂ),(f.finrank_cohomology_of_genus_zero hb).1]
  omega

theorem subsingleton_second_iff_of_genus_zero :
    Subsingleton (holomorphicCohomology E X 2) ↔ structureEulerChar E X ≤ 1 := by
  let : FiniteDimensional ℂ (holomorphicCohomology E X 2) :=
    (isCoherent_structureSheaf E X).finiteDimensional_cohomology 2
  rw [← finrank_zero_iff (R := ℂ),(f.finrank_cohomology_of_genus_zero hb).2]
  omega

end ComplexGeometry.IsEllipticFibration
