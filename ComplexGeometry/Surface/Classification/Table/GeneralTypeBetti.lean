module

public import ComplexGeometry.Surface.MinimalModel.GeneralType
public import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.GeneralType
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Fibration.SurfaceFiber.SurfaceBetti
import ComplexGeometry.Surface.Intersection.Pairing.RationalVanishing
import ComplexGeometry.Topology.Betti.BettiDuality
public import ComplexGeometry.Surface.Classification.Table.EulerBetti
public import ComplexGeometry.Surface.Classification.Table.VanishingIntersection
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere

/-!
# Small first Betti numbers in general type
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)

include hm h in
theorem IsMinimalSurface.secondBetti_pos_of_generalType :
    0 < bettiNumber X 2 := by
  apply pos_of_ne_zero
  intro he
  have hp := hm.canonicalSquare_pos_of_kodairaDimension_two h.2
  exact hp.ne' (LineCocycle.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero _
    ((canonicalLine E X).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero he)
    hm.dimension (canonicalLine E X))

include hm h in
theorem IsMinimalSurface.eulerChar_lower_bound_of_generalType :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    3 - 2 * ((firstBettiNumber X).toNat : ℤ) ≤ eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  change _ ≤ eulerChar X
  have hp := ENat.toNat_pos (hm.secondBetti_pos_of_generalType h).ne'
    (bettiNumber_ne_top_of_finiteCW X 2)
  rw [← topologicalEulerChar_eq_eulerChar X, surface_eulerChar hm.dimension]
  omega

include hm h in
theorem IsMinimalSurface.three_le_eulerChar_of_irregularity_zero
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    3 ≤ eulerChar X := by
  have hu := firstBetti_le_twice_irregularity E X
  rw [hq,mul_zero,Nat.cast_zero] at hu
  have hb : firstBettiNumber X = 0 := le_bot_iff.mp hu
  simpa [hb] using hm.eulerChar_lower_bound_of_generalType h

omit [FiniteDimensional ℂ E] in
theorem eulerChar_eq_zero_iff_secondBetti_of_firstBetti_two (d : finrank ℂ E = 2)
    (hb : firstBettiNumber X = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ↔ bettiNumber X 2 = 2 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  change eulerChar X = 0 ↔ _
  rw [← topologicalEulerChar_eq_eulerChar X, surface_eulerChar d,hb,ENat.toNat_ofNat]
  constructor
  · intro he
    have hh : (bettiNumber X 2).toNat = 2 := by
      norm_num at he
      omega
    exact (ENat.natCast_toNat (bettiNumber_ne_top_of_finiteCW X 2)).symm.trans
      (by rw [hh]; norm_num)
  · intro he
    rw [he,ENat.toNat_ofNat]
    norm_num

end ComplexGeometry
