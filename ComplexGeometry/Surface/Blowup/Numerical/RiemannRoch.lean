module

import ComplexGeometry.Surface.Exceptional.ExceptionalEuler
import ComplexGeometry.Surface.Blowup.DirectImage.Cohomology
public import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Surface.Adjunction.RiemannRochSubgroup
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Blowup.Numerical.Intersection
import ComplexGeometry.Surface.Blowup.Transform.TangentDivisor

/-!
# Descent of Riemann–Roch identities through a point blow-up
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

theorem intersectionNumber_canonical_pullback :
    (canonicalLine E (PointBlowup e a)).intersectionNumber (finrank_eq_two e)
      (L.pullback (contMDiff_blowdown e a)) =
    (canonicalLine E X).intersectionNumber (finrank_eq_two e) L := by
  rw [← (canonicalIso e a).intersectionNumber_left,intersectionNumber_tensor_left,
    intersectionNumber_pullback,intersectionNumber_exceptional_pullback,add_zero]

theorem riemannRochDifference_pullback :
    (L.pullback (contMDiff_blowdown e a)).riemannRochDifference (finrank_eq_two e) =
      L.riemannRochDifference (finrank_eq_two e) := by
  rw [riemannRochDifference,riemannRochDifference,holomorphicEulerChar_pullback,
    structureEulerChar_eq,intersectionNumber_pullback,intersectionNumber_canonical_pullback]

theorem riemannRochDifference_picardPullback (d : PicardGroup E X) :
    PicardGroup.riemannRochDifference (finrank_eq_two e)
      (PicardGroup.pullback (contMDiff_blowdown e a) d) =
      PicardGroup.riemannRochDifference (finrank_eq_two e) d := by
  obtain ⟨L,rfl⟩ := PicardGroup.exists_presentation d
  rw [PicardGroup.pullback_picardClass,PicardGroup.riemannRochDifference_picardClass,
    PicardGroup.riemannRochDifference_picardClass,riemannRochDifference_pullback]

theorem mem_riemannRochSubgroup_of_pullback {d : PicardGroup E X}
    (h : PicardGroup.pullback (contMDiff_blowdown e a) d ∈
      PicardGroup.riemannRochSubgroup (finrank_eq_two e)) :
    d ∈ PicardGroup.riemannRochSubgroup (finrank_eq_two e) := by
  intro b
  rw [← riemannRochDifference_picardPullback e a (d⁻¹ * b),
    ← riemannRochDifference_picardPullback e a b,map_mul,map_inv]
  exact h _

theorem mem_riemannRochSubgroup_of_transformLine {n : ℕ}
    (h : (transformLine e a L n).picardClass ∈
      PicardGroup.riemannRochSubgroup (finrank_eq_two e)) :
    L.picardClass ∈ PicardGroup.riemannRochSubgroup (finrank_eq_two e) := by
  apply mem_riemannRochSubgroup_of_pullback e a
  rw [PicardGroup.pullback_picardClass]
  rw [transformLine,homLine,picardClass_tensor,picardClass_dual,picardClass_power] at h
  have he := Subgroup.zpow_mem _ (exceptionalLine_mem_riemannRochSubgroup e a) (n : ℤ)
  simpa only [← mul_assoc,mul_inv_cancel,one_mul] using Subgroup.mul_mem _ he h

end PointBlowup

end ComplexGeometry
