module

import ComplexGeometry.Sheaf.Module.RationalExtension.Surjectivity
import ComplexGeometry.Surface.AlgebraicDimension.Zero.TwistedBasis
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Module.RationalExtension.Arrows
public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
public import ComplexGeometry.Topology.Cohomology.Rational.Cup

/-!
# A nonsplit extension with surjective first cohomology from a vanishing cup product
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module Singular

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- The extension is given by one rational cocycle on a cover indexed by
points. The class and the quotient map belong to this same presentation. -/
theorem exists_extension_of_rationalCup_zero (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ T : RationalExtension X X, rationalCechClass E T.cover T.cocycle T.closed ≠ 0 ∧
      Surjective (moduleCohomologyMap 1 (T.projection E)) := by
  obtain ⟨U,hU,x,y,hx,hy,hi,hs,_,hc⟩ := exists_twisted_cech_basis ha hq hv hc
  let T : RationalExtension X X := ⟨U,hU,x,hx⟩
  exact ⟨T,hi.ne_zero 0,T.surjective_projection_one (E := E) (y := y) hy hc hs⟩

end ComplexGeometry
