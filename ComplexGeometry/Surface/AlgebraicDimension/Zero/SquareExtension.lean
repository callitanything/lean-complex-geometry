module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.SquareBasis
import ComplexGeometry.Sheaf.Module.RationalExtension.Surjectivity
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Sheaf.Module.RationalExtension.Arrows
public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
public import ComplexGeometry.Topology.Betti.Basic

/-!
# The extension associated to a square comparison in degree one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module Singular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X]

theorem exists_extension_of_square_comparison
    (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (h : HasSquareImaginaryComparison E X) :
    ∃ T : RationalExtension X X, rationalCechClass E T.cover T.cocycle T.closed ≠ 0 ∧
      Surjective (moduleCohomologyMap 1 (T.projection E)) := by
  obtain ⟨U,hu,x,y,hx,hy,hi,hs,_,hc⟩ := exists_twisted_basis_of_square_comparison ha hb hq h
  let T : RationalExtension X X := ⟨U,hu,x,hx⟩
  exact ⟨T,hi.ne_zero 0,T.surjective_projection_one (E := E) (y := y) hy hc hs⟩

end ComplexGeometry
