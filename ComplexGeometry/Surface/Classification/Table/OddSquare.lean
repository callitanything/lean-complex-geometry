module

import ComplexGeometry.Surface.Classification.Table.OddBetti
import ComplexGeometry.Surface.Intersection.Curvature.Periods
public import ComplexGeometry.Surface.Classification.Table.Membership
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.MinimalModel.Invariants
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Intersection squares on surfaces of odd first Betti number
-/

@[expose] public noncomputable section

open Module
open scoped ContDiff Manifold

namespace ComplexGeometry

open SurfaceAnalysis.Curvature
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem LineCocycle.self_nonpos_of_odd {ι : Type} (L : LineCocycle E X ι)
    {d : finrank ℂ E = 2} (ho : Odd (firstBettiNumber X).toNat) :
    L.intersectionNumber d L ≤ 0 :=
  L.self_nonpos_of_odd_of_periods ho (full_periods_of_positive_square L)

theorem IsClassVII.canonicalSquare_nonpos (h : IsClassVII E X) :
    canonicalSquare X h.1.dimension ≤ 0 :=
  h.canonicalSquare_nonpos_of_periods (full_periods_of_positive_square (canonicalLine E X))

theorem MinimalModel.canonicalSquare_le_neg_steps_of_classVII (M : MinimalModel E X)
    (hv : M.HasClass .classVII) :
    canonicalSquare X M.finrank ≤ -(M.steps : ℤ) :=
  M.canonicalSquare_le_neg_steps_of_classVII_of_periods hv
    (full_periods_of_positive_square (canonicalLine E M.Space))

end ComplexGeometry
