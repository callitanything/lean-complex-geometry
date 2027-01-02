module

import ComplexGeometry.Surface.Period.Trace.ComparisonTheorem
import ComplexGeometry.Sheaf.Comparison.Real.CechCodimension
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SquareObstruction
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The first Betti bound and a rank two extension
-/

@[expose] public noncomputable section

open ComplexGeometry Module CategoryTheory TopologicalSpace ComplexGeometry.HolomorphicModule
open scoped ContDiff Manifold
namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem twice_irregularity_le (h : finrank ℂ E = 2) :
    ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1 :=
  twice_irregularity_le_of_imaginary_primitives fun _ hU _ _ hz hw ↦
    compare_closed h hU hz hw

theorem exists_rank_two_of_three (h : finrank ℂ E = 2)
    (ha : algebraicDimension E M = 0)
    (hb : firstBettiNumber M = 3) (hq : finrank ℂ (holomorphicCohomology E M 1) = 2)
    (hz : Subsingleton (holomorphicCohomology E M 3)) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E M)),
      (∀ p : M, ∃ (V : Opens M) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E M), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 * finrank ℂ (holomorphicCohomology E M 2) :=
  exists_rank_two_of_square_comparison ha hb hq (surface_square_comparison h) hz

end ComplexGeometry.SurfaceAnalysis.Potentials
