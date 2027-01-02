module

import ComplexGeometry.Surface.OneForm.Primitive.EulerNumber
import ComplexGeometry.Surface.OneForm.PeriodEuler
import ComplexGeometry.Surface.Classification.KodairaZero.Order
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.GeneralType
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.PositiveDimension
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The Euler number of a minimal surface of general type with irregularity at least two
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open LineCocycle
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {ι κ : Type*}
  {d : finrank ℂ E = 2} {K : LineCocycle E X κ} {L : LineCocycle E X ι}

open scoped ENat TauCeti.ComplexManifold

/-- For irregularity at least two the curve estimate is strict enough,
and a nonzero wedge instead gives a locally exact form with a zero. -/
theorem positive_of_irregularity (hm : IsMinimalSurface E X) (hg : IsSurfaceOfGeneralType E X)
    (hq : 2 ≤ finrank ℂ (holomorphicCohomology E X 1)) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let e := finBasisOfFinrankEq ℂ E hm.dimension
  let i : Fin (finrank ℂ (holomorphicCohomology E X 1)) := ⟨0, by omega⟩
  have hb := firstBetti_eq_twice_irregularity_of_algebraicDimension_two hm.dimension
    hg.algebraicDimension_eq_two
  rcases hm.period_euler_alternative hg e rfl i hb.ge with
    hc | ⟨P,D,_,j,a,b,γ,hz,hw⟩
  · omega
  · exact positive_of_wedge hm hg e
      (((period_hasLocalPrimitives D i).smul a).add ((period_hasLocalPrimitives D j).smul b))
      hz hw

end ComplexGeometry.SurfaceIndex
