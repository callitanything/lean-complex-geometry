module

import ComplexGeometry.LineBundle.Exponential.Power
import ComplexGeometry.Curve.Divisor.Section.EffectivePullback
import ComplexGeometry.LineBundle.Log.Period.IntegralTubes
public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientLift
public import ComplexGeometry.Topology.Betti.Basic

/-!
# A nonzero locally integral class from the pullback of a point
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hb : bettiNumber X 2 = 0)

include hs hb

omit [T1Space B] in
/-- A lift of a positive multiple of the class of a point is nonzero on
the total space and comes from integral cohomology over small tubes. -/
theorem exists_nonzero_locallyIntegral_of_point (b : B) :
    ∃ (n : ℕ) (_ : 0 < n) (x : holomorphicCohomology E X 1),
      x ≠ 0 ∧
      PicardGroup.exponentialClass x =
        PicardGroup.pullback hp ((CurveDivisor.line (CurveDivisor.point b)).picardClass ^ n) ∧
      LocallyFromCoefficients (⟨p, hp.continuous⟩ : C(X, B))
        (Int.castRingHom ℂ).toAddMonoidHom x := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have ht := PicardGroup.not_isOfFinOrder_pullback_point hp hs b
  obtain ⟨n, hn, x, hx, he⟩ := PicardGroup.exists_nonzero_exponential_power hb ht
  have he' : PicardGroup.exponentialClass x =
      PicardGroup.pullback hp ((CurveDivisor.line (CurveDivisor.point b)).picardClass ^ n) := by
    rw [map_pow]
    exact he
  exact ⟨n, hn, x, hx, he', PicardGroup.locallyFromCoefficients_of_exponentialClass hp he'⟩

end ComplexGeometry
