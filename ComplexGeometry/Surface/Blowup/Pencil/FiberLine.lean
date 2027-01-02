module

public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
import ComplexGeometry.Curve.Sphere.LineBundle.Picard
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
public import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.LineBundle.Meromorphic.PencilLine
import ComplexGeometry.Surface.Blowup.Transform.TransformIntersection

/-!
# Class and arithmetic genus of the full fiber divisor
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
variable (b : RiemannSphere)

omit [ConnectedSpace M] [CompactSpace M] in
theorem fiberLineIso :
    Nonempty ((transformLine e a H 1).Iso ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic)) := by
  obtain ⟨f,_⟩ := (existsUnique_pencilMap_iso D.numerator D.denominator D.free).exists
  obtain ⟨g⟩ := (picardClass_eq_iff hyperplane
    (CurveDivisor.line (CurveDivisor.point b))).mp (by
      rw [picardClass_eq_pow_degree (CurveDivisor.line _),degree_divisor,
        CurveDivisor.degree_point,zpow_one])
  exact ⟨f.trans (g.pullback D.holomorphic)⟩

omit [ConnectedSpace M] in
theorem intersection_fiber_exceptional :
    ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic).intersectionNumber (finrank_eq_two e)
      (exceptionalLine e a) = 1 := by
  obtain ⟨f⟩ := D.fiberLineIso b
  rw [← f.intersectionNumber_left,intersectionNumber_transformLine_exceptional]
  rfl

omit [ConnectedSpace M] [CompactSpace M] in
theorem fiberSection_ne : fiberDivisorSection D.holomorphic b ≠ 0 := by
  obtain ⟨c,hc⟩ := exists_ne b
  obtain ⟨x,rfl⟩ := D.surjective c
  exact fun hh ↦ hc ((fiberDivisorSection_zero_iff D.holomorphic b x).mp
    (congrFun (congrArg Subtype.val hh) x))

theorem arithmeticGenus_fiber (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1) :
    arithmeticGenus (fiberDivisorSection D.holomorphic b) = 1 := by
  have hg := arithmeticGenus_adjunction_of_ne_zero (finrank_eq_two e) (D.fiberSection_ne b)
  obtain ⟨f⟩ := D.fiberLineIso b
  rw [← f.intersectionNumber_right,← f.intersectionNumber_left,← f.intersectionNumber_right,
    intersectionNumber_canonical_transformLine,intersectionNumber_transformLine,hu,hk] at hg
  norm_num at hg
  omega

end ComplexGeometry.PointBlowup.PencilResolution
