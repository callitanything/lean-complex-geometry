module

import ComplexGeometry.Surface.Blowup.Transform.TransformDifference
public import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# The Riemann–Roch difference of the transformed line and its inverse
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

namespace ComplexGeometry.SurfaceAnalysis
universe u
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι : Type u} (L : LineCocycle E X ι)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

theorem inverse_difference_transform (m : ℕ) :
    ((transformLine e a L m).power (-1)).riemannRochDifference (finrank_eq_two e) =
      (L.power (-1)).riemannRochDifference (finrank_eq_two e) := by
  have h := riemannRochDifference_homLine_transformLine e a L (trivial E X) m
  rw [← PicardGroup.riemannRochDifference_picardClass,
      ← PicardGroup.riemannRochDifference_picardClass (finrank_eq_two e)
        (L.homLine (trivial E X))] at h
  rw [← PicardGroup.riemannRochDifference_picardClass,
      ← PicardGroup.riemannRochDifference_picardClass (finrank_eq_two e) (L.power (-1))]
  simpa only [homLine, picardClass_tensor, ← PicardGroup.pullback_picardClass,
    picardClass_trivial, map_one, mul_one] using h

def pairDefect (h : finrank ℂ E = 2) (N : LineCocycle E X ι) : ℤ :=
  N.holomorphicEulerChar + (N.power (-1)).holomorphicEulerChar -
    2 * structureEulerChar E X - N.intersectionNumber h N

theorem twice_pairDefect (h : finrank ℂ E = 2) :
    2 * pairDefect h L =
      L.riemannRochDifference h + (L.power (-1)).riemannRochDifference h := by
  simp only [pairDefect,riemannRochDifference,intersectionNumber_power_left,
    intersectionNumber_power_right]
  ring

theorem pairDefect_transform (m : ℕ) :
    pairDefect (finrank_eq_two e) (transformLine e a L m) =
      pairDefect (finrank_eq_two e) L := by
  have hd := twice_pairDefect (transformLine e a L m) (finrank_eq_two e)
  rw [riemannRochDifference_transformLine, inverse_difference_transform,
      ← twice_pairDefect] at hd
  omega

end ComplexGeometry.SurfaceAnalysis
