module

import ComplexGeometry.Sheaf.Module.RationalExtension.SecondDimension
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CupExtension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Module.RationalExtension.Sheaf
public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# The dimension forced by two independent rational classes of zero product
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module Singular

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- The short exact sequence forces the middle term to have twice the
second cohomology dimension of the structure sheaf. -/
theorem exists_extension_double_of_rationalCup_zero (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hz : Subsingleton (holomorphicCohomology E X 3))
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ T : RationalExtension X X, rationalCechClass E T.cover T.cocycle T.closed ≠ 0 ∧
      finrank ℂ (moduleCohomology (T.moduleSheaf E) 2) =
        2 * finrank ℂ (holomorphicCohomology E X 2) := by
  obtain ⟨T,hn,hs⟩ := exists_extension_of_rationalCup_zero ha hq hv hc
  let : FiniteDimensional ℂ (holomorphicCohomology E X 2) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 2
  exact ⟨T,hn,T.finrank_two hs hz⟩

end ComplexGeometry
