module

import ComplexGeometry.Fibration.Curve.ProjectedDisc
import ComplexGeometry.Topology.FiberBundle.Restriction.MeridianProjection
import ComplexGeometry.LineBundle.Continuous.ContractibleBase
import ComplexGeometry.AnalyticSet.Meridian.Local.DetectingMeridian
public import ComplexGeometry.AnalyticSet.Meridian.Kernel.MeridianClasses
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Curve.Point.Divisor

/-!
# A filling meridian that has nonzero image in the punctured base
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  [ParacompactSpace B] [ContractibleSpace B]
  {V : Opens B} (hv : ∀ y, y ∈ V ↔ y ≠ b)
  (hs : Surjective p) (a : V)

include hv hs a in
theorem exists_fillingMeridian_ne_zero :
    ∃ z ∈ fillingMeridians E (fiberTube hp.continuous V),
      RationalHomology.map ((⟨p, hp.continuous⟩ : C(M, B)).restrictPreimage V) 1
        (IntegralHomology.toRational (fiberTube hp.continuous V) 1 z) ≠ 0 := by
  obtain ⟨d, hd0, hd, j, hj⟩ := exists_disc_through_fiber hp b hv hs a
  let q : C(fiberTube hp.continuous V, V) :=
    (⟨p, hp.continuous⟩ : C(M, B)).restrictPreimage V
  let k : C(UpperDisc.disc, V) := q.comp j
  let L := CurveDivisor.line (CurveDivisor.point b)
  let s := CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b)
  have hsV : ∀ y ∈ V, s.val y ≠ 0 := by
    intro y hy
    exact (CurveDivisor.isPointSection b).away y ((hv y).mp hy)
  have hd' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ d) (ball 0 1) := hp.comp_contMDiffOn hd
  have hz : s.val ((p ∘ d) 0) = 0 := by
    rw [Function.comp_apply, hd0]
    exact (CurveDivisor.isPointSection b).at_point
  have hk : ∀ z, (k z).val = (p ∘ d) z.val := by
    intro z
    change p (j z).val = p (d z.val)
    rw [hj]
  obtain ⟨l, hl⟩ := LineCocycle.exists_period_ne_zero_meridian
    (L := L) (s := s) L.isContinuouslyTrivial_of_contractible hsV hd' hz k hk
  refine ⟨UpperDisc.meridian j, ⟨d, hd, ?_, j, hj, rfl⟩, ?_⟩
  · change p (d 0) ∉ V
    rw [hd0, hv]
    exact not_not.mpr rfl
  · exact UpperDisc.map_meridian_ne_zero_of_period q j l hl

end ComplexGeometry
