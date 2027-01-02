module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.SquareExtension
import ComplexGeometry.Sheaf.Module.RationalExtension.SecondDimension
import ComplexGeometry.Sheaf.Module.RationalExtension.DualMaps
import ComplexGeometry.Sheaf.Module.RationalExtension.LocalBasis
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# A rank two obstruction from the square comparison
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory Singular HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- This route uses no estimate on the topological Euler characteristic
or the second Betti number. The functional and the two local generators
refer to the module whose cohomology dimension is computed. -/
theorem exists_rank_two_of_square_comparison
    (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (h : HasSquareImaginaryComparison E X)
    (hz : Subsingleton (holomorphicCohomology E X 3)) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 * finrank ℂ (holomorphicCohomology E X 2) := by
  obtain ⟨T,hn,hs⟩ := exists_extension_of_square_comparison ha hb hq h
  let : FiniteDimensional ℂ (holomorphicCohomology E X 2) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 2
  exact ⟨T.moduleSheaf E,T.projection E,T.exists_isFreeTuple E,
    T.exists_scalar_factorization hn,T.finrank_two hs hz⟩

end ComplexGeometry
