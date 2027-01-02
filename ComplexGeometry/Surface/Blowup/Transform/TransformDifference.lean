module

import ComplexGeometry.Surface.Blowup.Numerical.RiemannRoch
public import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Blowup.DirectImage.Cohomology
import ComplexGeometry.Surface.Exceptional.ExceptionalEuler

/-!
# Riemann–Roch differences for strict transforms and their duals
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

theorem holomorphicEulerChar_transformLine_eq (m : ℕ) :
    2 * (transformLine e a L m).holomorphicEulerChar =
      2 * L.holomorphicEulerChar - (m : ℤ) * (m+1) := by
  rw [holomorphicEulerChar_transformLine,holomorphicEulerChar_pullback]

theorem riemannRochDifference_transformLine (m : ℕ) :
    (transformLine e a L m).riemannRochDifference (finrank_eq_two e) =
      L.riemannRochDifference (finrank_eq_two e) := by
  unfold transformLine
  rw [riemannRochDifference_homLine,riemannRochDifference_pullback]
  rw [picardClass_power]
  exact Subgroup.zpow_mem _ (exceptionalLine_mem_riemannRochSubgroup e a) _

theorem riemannRochDifference_homLine_transformLine (m : ℕ) :
    ((transformLine e a L m).homLine
      (K.pullback (contMDiff_blowdown e a))).riemannRochDifference (finrank_eq_two e) =
      (L.homLine K).riemannRochDifference (finrank_eq_two e) := by
  let π := contMDiff_blowdown e a
  let d := (PicardGroup.pullback π) (L.homLine K).picardClass
  have h : ((transformLine e a L m).homLine (K.pullback π)).picardClass =
      (((exceptionalLine e a).picardClass ^ (m : ℤ))⁻¹)⁻¹ * d := by
    simp only [d,transformLine,homLine,picardClass_tensor,picardClass_power,zpow_neg_one,map_mul,map_inv]
    rw [PicardGroup.pullback_picardClass,PicardGroup.pullback_picardClass]
    rw [mul_inv_rev,mul_comm _ (((exceptionalLine e a).picardClass ^ (m : ℤ))⁻¹)⁻¹,mul_assoc]
  have hh := Subgroup.inv_mem _
    (Subgroup.zpow_mem _ (exceptionalLine_mem_riemannRochSubgroup e a) (m : ℤ))
  rw [← PicardGroup.riemannRochDifference_picardClass,h,← PicardGroup.riemannRochDifference_picardClass
    (finrank_eq_two e) (L.homLine K),← riemannRochDifference_picardPullback e a (L.homLine K).picardClass]
  exact hh d

end PointBlowup

end ComplexGeometry
