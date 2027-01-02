module

import ComplexGeometry.Surface.LinePair.Modification.Vanishing
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.Surface.Blowup.Transform.TangentDivisor
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.Surface.Blowup.Transform.StrictCoefficient

/-!
# Preserving the four vanishing statements on a modification
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  [ConnectedSpace X] {ι κ : Type}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

open scoped RiemannSphere

def NoPairSections (L : LineCocycle E X ι) : Prop :=
  Subsingleton L.sections ∧ Subsingleton (L.power (-1)).sections ∧
  Subsingleton (L.homLine (canonicalLine E X)).sections ∧
  Subsingleton ((L.power (-1)).homLine (canonicalLine E X)).sections

variable (e : E ≃L[ℂ] ℂ × ℂ) (a : X) (L : LineCocycle E X ι)

omit [CompactSpace X] in
theorem transformed_empty (he : NoPairSections L) :
    NoPairSections (transformLine e a L 1) := by
  let E' := exceptionalLine e a
  let pull := contMDiff_blowdown e a
  let T := L.homLine (canonicalLine E X)
  have hdeg : (T.pullback pull).degreeOnCurve (contMDiff_exceptional e a) ≤ 0 :=
    (degreeOnCurve_pullback e a T).le
  have hb := down_empty e a T he.2.2.1
  have hc := plus_empty e a (T.pullback pull) hb hdeg
  have hd := plus_empty e a ((T.pullback pull).tensor E') hc (by
    rw [degreeOnCurve_tensor,degreeOnCurve_pullback,exceptionalLine_degree]
    norm_num)
  have hdual := plus_empty e a ((L.power (-1)).pullback pull)
    (down_empty e a (L.power (-1)) he.2.1) (degreeOnCurve_pullback e a _).le
  have ho := down_empty e a _ he.2.2.2
  have hcanon := (canonicalIso e a).picardClass_eq
  rw [picardClass_tensor] at hcanon
  have ht : transformLine e a L 1 = E'.homLine (L.pullback pull) := by
    unfold transformLine
    rw [Nat.cast_one,power_one]
  rw [ht]
  refine ⟨minus_empty e a _ (down_empty e a L he.1),transfer_empty ?_ hdual,
    transfer_empty ?_ hd,transfer_empty ?_ ho⟩
  · simp only [E',homLine,picardClass_dual,picardClass_tensor,pullback_power,mul_inv_rev,inv_inv]
  · simp only [T,homLine,picardClass_dual,picardClass_tensor,pullback_tensor,pullback_power,
      E',← hcanon,mul_inv_rev,inv_inv]
    ac_rfl
  · simp only [homLine,picardClass_dual,picardClass_tensor,pullback_tensor,pullback_power,
      E',← hcanon,mul_inv_rev,inv_inv]
    simp [mul_assoc,mul_left_comm,mul_comm]

end ComplexGeometry.SurfaceAnalysis
