module

import ComplexGeometry.Curve.Normalization.Defect.TorsionEqualValues
import ComplexGeometry.Surface.Elliptic.Multiple.ReducedMultipleFiber
public import ComplexGeometry.Curve.Normalization.Defect.EqualValues
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorFrameAlong
import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology
import ComplexGeometry.Surface.Elliptic.Equality.PrimitiveFiberGenus
import ComplexGeometry.Surface.Fibration.Divisor.FiberNormalOrder
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveGenus

/-!
# Extension of equal branch values on the support of a multiple elliptic fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)

variable [CompactSpace X] (hmin : IsRelativelyMinimal E p)
  (hk : D.degree d (canonicalLine E X) = 0) (hm : 1 < D.multiplicity)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y] {i : Y → X}
  (hi : IsCurveNormalization E (p ⁻¹' {b}) i)

include hc hk

include hm in
theorem subsingleton_normal_one :
    Subsingleton (moduleCohomology (divisorModule D.primitiveSection D.primitiveLine) 1) := by
  have he := D.finrank_normalPower_one hp b hp.continuous.isProperMap hc d (↑(1 : ℕ))
  have hd : ¬ (D.multiplicity : ℤ) ∣ (↑(1 : ℕ) : ℤ) := by
    rw [Int.natCast_dvd_natCast,Nat.dvd_one]
    exact hm.ne'
  rw [ite_eq_right hd,Nat.cast_one,power_one,
    D.primitive_arithmeticGenus_eq_one d (connected_fiber_support hp b (hc b)).nonempty
      (D.fiber_self_intersection hp b d) hk,sub_self,add_zero] at he
  let := D.primitiveDivisor.finiteDimensional_cohomology d D.primitiveLine 1
  have hz : finrank ℂ (moduleCohomology (divisorModule D.primitiveSection D.primitiveLine) 1) = 0 :=
    by omega
  exact finrank_zero_iff.mp hz

include hmin hm hi D in
theorem extendsEqualValues_of_multiple (x : X) :
    holomorphicGerms.ExtendsEqualValues hi.holomorphic x := by
  have hr := D.primitive_isReduced_of_multiple hp b hc d hmin hk hm
  have ht := (D.trivial_normalPower_iff hp b hp.continuous.isProperMap hc
    (D.multiplicity : ℤ)).mpr dvd_rfl
  obtain ⟨w,hw,hn⟩ := exists_isSectionAlong_of_trivial_divisorModule ht
  have hs : p ⁻¹' {b} ⊆ {x | D.primitiveSection.val x = 0} :=
    fun x hx ↦ (hr.eq_zero_iff x).mpr hx
  exact hi.extendsEqualValues_of_torsion d hr D.primitiveLine
    (D.subsingleton_normal_one hp b hc d hk hm) (lt_trans Nat.zero_lt_one hm)
    (hw.mono hs) (fun x hx ↦ hn x (hs hx)) x

end LineCocycle.IsCompactDivisor

end ComplexGeometry
