module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.CupDimension
import ComplexGeometry.Sheaf.Module.RationalExtension.DualMaps
import ComplexGeometry.Sheaf.Module.RationalExtension.LocalBasis
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Cohomology.Rational.Cup

/-!
# A rank two obstruction to a vanishing rational product
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory Singular HolomorphicModule

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- The local frames, the fixed projection controlling every functional
and the computed second cohomology concern one and the same module. -/
theorem exists_rank_two_of_rationalCup_zero (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hz : Subsingleton (holomorphicCohomology E X 3))
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 * finrank ℂ (holomorphicCohomology E X 2) := by
  obtain ⟨T,hn,hd⟩ := exists_extension_double_of_rationalCup_zero ha hq hz hv hc
  exact ⟨T.moduleSheaf E,T.projection E,T.exists_isFreeTuple E,
    T.exists_scalar_factorization hn,hd⟩

end ComplexGeometry
