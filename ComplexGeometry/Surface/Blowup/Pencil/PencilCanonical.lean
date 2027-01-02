module

import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.Curve.Sphere.LineBundle.Canonical
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
import ComplexGeometry.LineBundle.Meromorphic.PencilLine
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Blowup.Transform.TangentDivisor

/-!
# The canonical line of a resolved anticanonical pencil
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)

omit [ConnectedSpace M] [CompactSpace M] in
theorem verticalCanonicalIso (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) :
    Nonempty ((((hyperplane.power (-1)).homLine (canonicalLine ℂ RiemannSphere)).pullback
      D.holomorphic).Iso (canonicalLine E (PointBlowup e a))) := by
  obtain ⟨f,_⟩ := (existsUnique_pencilMap_iso D.numerator D.denominator D.free).exists
  have he : (transformLine e a H 1).picardClass =
      (hyperplane.pullback D.holomorphic).picardClass := f.picardClass_eq
  have hb : ((hyperplane.power (-1)).homLine (canonicalLine ℂ RiemannSphere)).picardClass =
      hyperplane.picardClass⁻¹ := by
    rw [homLine,picardClass_tensor,picardClass_dual,picardClass_dual,inv_inv,
      canonical_picardClass,show (-2 : ℤ) = -1 + -1 by decide,zpow_add,zpow_neg_one,
      ← mul_assoc,mul_inv_cancel,one_mul]
  rw [← picardClass_eq_iff,← PicardGroup.pullback_picardClass,hb,map_inv,
    PicardGroup.pullback_picardClass,← he,← (canonicalIso e a).picardClass_eq,
    transformLine,homLine,picardClass_tensor,picardClass_dual,picardClass_power,
    Nat.cast_one,zpow_one,picardClass_tensor,← PicardGroup.pullback_picardClass,
    ← PicardGroup.pullback_picardClass,(picardClass_eq_iff _ _).mpr hK,
    picardClass_dual,map_inv,mul_inv_rev,inv_inv]

end ComplexGeometry.PointBlowup.PencilResolution
