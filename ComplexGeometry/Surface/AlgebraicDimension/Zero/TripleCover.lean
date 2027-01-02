module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.EulerCover
import ComplexGeometry.Surface.AlgebraicDimension.Zero.EulerBounds
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.Basic
public import Mathlib.Topology.Covering.Deck

/-!
# A three-sheeted test for the holomorphic Euler characteristic
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- Nonvanishing of the holomorphic Euler characteristic gives a
discrepancy on an actual connected cyclic triple cover. -/
theorem exists_triple_cover_of_structureEulerChar_ne_zero
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hb : 0 < firstBettiNumber X) (he : structureEulerChar E X ≠ 0) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 3) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicCohomology E Y 1) ∧
      structureEulerChar E Y = 3 * structureEulerChar E X ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (canonicalLine E Y).sections < finrank ℂ (holomorphicCohomology E Y 2) ∨
       finrank ℂ (holomorphicOneForms E Y) + 1 < finrank ℂ (holomorphicCohomology E Y 1)) := by
  obtain ⟨Y,t,c,m,k,p,hY,hcov,hs,hp,hcard,hcyc,haY,hbY,hqY,e⟩ :=
    exists_euler_cover_of_algebraicDimension_zero d ha hb (n := 3) (by decide)
  refine ⟨Y,t,c,m,k,p,hY,hcov,hs,hp,hcard,hcyc,haY,hbY,hqY,by simpa using e,?_⟩
  let : CompactSpace Y := hY.compact
  apply cohomology_obstruction_of_large_structureEulerChar d haY
  rw [e]
  have hx := abs_pos.mpr he
  norm_num
  omega

end ComplexGeometry
