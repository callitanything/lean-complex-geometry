module

import ComplexGeometry.Topology.Duality.FourManifold.RationalProducts
import ComplexGeometry.Manifold.Topology.ComplexDuality
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CupFunctional
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic

/-!
# Small second Betti number forces the rank two obstruction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory HolomorphicModule

variable {E : Type} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

theorem exists_rank_two_of_betti_bounds (h : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hz : Subsingleton (holomorphicCohomology E X 3))
    (hb : firstBettiNumber X = 3) (hd : bettiNumber X 2 ≤ 5) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 * finrank ℂ (holomorphicCohomology E X 2) := by
  obtain ⟨v,hv,hc⟩ := exists_pair_of_rationalCup_zero_of_betti_bounds
    (complexFundamentalOrientation X (r := 1) h)
    (real_dimension_of_complex (r := 1) h) hb hd
  exact exists_rank_two_of_rationalCup_zero ha hq hz hv hc

end ComplexGeometry
