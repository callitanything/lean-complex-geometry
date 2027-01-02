module

import ComplexGeometry.Surface.Adjunction.SmoothCurveEuler
import ComplexGeometry.Surface.Adjunction.MultipleDivisorGenus
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Adjunction.RiemannRochSubgroup
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Adjunction.DivisorRiemannRoch
import ComplexGeometry.Surface.Blowup.Numerical.Intersection
import ComplexGeometry.Surface.Blowup.Transform.TangentDivisor

/-!
# Arithmetic genus and Euler characteristics on thickenings of the exceptional line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι κ : Type*} (L : LineCocycle E X ι) (K : LineCocycle E X κ)

theorem exceptionalLine_mem_riemannRochSubgroup :
    (exceptionalLine e a).picardClass ∈ PicardGroup.riemannRochSubgroup (X := PointBlowup e a)
      (finrank_eq_two e) :=
  (isDefiningSection_exceptional e a).mem_riemannRochSubgroup (finrank_eq_two e)
    (contMDiff_exceptional e a) (isClosedEmbedding_exceptional e a).isEmbedding
    (injective_mfderiv_exceptional e a)

theorem arithmeticGenus_exceptionalSection : arithmeticGenus (exceptionalSection e a) = 0 := by
  have hg := arithmeticGenus_adjunction_of_mem (finrank_eq_two e)
    (isDefiningSection_exceptional e a).dense_ne_zero (exceptionalLine_mem_riemannRochSubgroup e a)
  rw [intersectionNumber_canonical_exceptional,intersectionNumber_exceptional_self] at hg
  omega

theorem arithmeticGenus_exceptionalSection_pow (n : ℕ) :
    2 * arithmeticGenus ((exceptionalLine e a).powSection (exceptionalSection e a) n) =
      2 - (n : ℤ) * (n + 1) := by
  rw [arithmeticGenus_powSection (finrank_eq_two e)
    (isDefiningSection_exceptional e a).dense_ne_zero (exceptionalLine_mem_riemannRochSubgroup e a),
    arithmeticGenus_exceptionalSection,intersectionNumber_exceptional_self]
  ring

theorem holomorphicEulerChar_transformLine (n : ℕ) :
    2 * (transformLine e a L n).holomorphicEulerChar =
      2 * (L.pullback (contMDiff_blowdown e a)).holomorphicEulerChar -
        (n : ℤ) * (n + 1) := by
  let p := L.pullback (contMDiff_blowdown e a)
  have hd := dense_nonzero_powSection (isDefiningSection_exceptional e a).dense_ne_zero n
  have hh : ((exceptionalLine e a).power n).picardClass ∈
      PicardGroup.riemannRochSubgroup (X := PointBlowup e a) (finrank_eq_two e) := by
    rw [picardClass_power]
    exact Subgroup.zpow_mem _ (exceptionalLine_mem_riemannRochSubgroup e a) _
  have he := moduleEulerChar_divisorModule_eq_intersection_of_mem (finrank_eq_two e) p hd hh
  unfold p at he
  rw [moduleEulerChar_divisorModule _ hd,intersectionNumber_power_right,
    intersectionNumber_pullback_exceptional,mul_zero] at he
  have hg := arithmeticGenus_exceptionalSection_pow e a n
  rw [transformLine]
  omega

end PointBlowup

end ComplexGeometry
