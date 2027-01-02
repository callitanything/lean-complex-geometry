module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.BettiObstruction
import ComplexGeometry.Topology.Duality.FourManifold.FourEuler
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Topology.ComplexDuality
import ComplexGeometry.Topology.Betti.BettiDuality

/-!
# The topological Euler bound for the rank two obstruction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory HolomorphicModule TauCeti

variable {E : Type} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- For first Betti number three, even a topological Euler characteristic
of one is small enough for the rational cup argument. -/
theorem betti_two_le_five_of_eulerChar (h : finrank ℂ E = 2)
    (hb : firstBettiNumber X = 3)
    (he : letI := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
      eulerChar X ≤ 1) :
    bettiNumber X 2 ≤ 5 := by
  let := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
  change eulerChar X ≤ 1 at he
  rw [eulerChar_eq_bettiNumbers_four (complexFundamentalOrientation X (r := 1) h)
    (real_dimension_of_complex (r := 1) h),hb,bettiNumber_finiteCW] at he
  rw [bettiNumber_finiteCW]
  norm_num at he
  norm_cast

theorem exists_rank_two_of_eulerChar (h : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hz : Subsingleton (holomorphicCohomology E X 3))
    (hb : firstBettiNumber X = 3)
    (he : letI := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
      eulerChar X ≤ 1) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 * finrank ℂ (holomorphicCohomology E X 2) :=
  exists_rank_two_of_betti_bounds h ha hq hz hb (betti_two_le_five_of_eulerChar h hb he)

end ComplexGeometry
