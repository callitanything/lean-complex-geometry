module

import ComplexGeometry.Surface.Intersection.Adjoint.Isotropic
import ComplexGeometry.Surface.Intersection.Adjoint.Threshold
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Intersection.Adjoint.RationalComponent
import ComplexGeometry.Surface.Normalization.Genus
import ComplexGeometry.Surface.Normalization.SmoothNormalization
import ComplexGeometry.Divisor.Component.NegativeRestriction

/-!
# A half-integral threshold from the strict determinant inequality
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
  (hm : IsMinimalSurface E M) (ha : algebraicDimension E M = 2) (h : H.IsNefOnCurves d)
  (hp : 0 < H.intersectionNumber d H)
  (hk : (canonicalLine E M).intersectionNumber d H < 0)
  (hi : H.intersectionNumber d H * canonicalSquare M d <
    ((canonicalLine E M).intersectionNumber d H) ^ 2)

include hm ha h hp hk hi in
/-- An embedded projective line of self-intersection zero computes
the upper endpoint of the curve inequalities. -/
theorem IsNefOnCurves.half_integral_threshold_or_excess :
    (∃ (f : RiemannSphere → M) (hf : IsEmbeddedRationalCurve E f),
      HasNormalDegree E f 0 ∧ 0 < H.degreeOnCurve hf.holomorphic ∧
      IsGreatest {u : ℝ | ∀ (T : Set M) (A : IsAnalyticHypersurface E T),
        IsIrreducibleAnalyticSubset E T →
          0 ≤ (H.intersectionNumber d A.reducedLine : ℝ) +
            u * (canonicalLine E M).intersectionNumber d A.reducedLine}
        (H.degreeOnCurve hf.holomorphic / (2 : ℝ))) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases h.exists_isotropic_adjoint_or_excess hm ha hp hk hi 0 0 with
    ⟨n,m,hn,hm',_,_,hk',hD,hz,hl⟩ | he
  · let D := (H.power n).tensor ((canonicalLine E M).power m)
    have := nontrivial_of_finrank_pos hl
    obtain ⟨s,hs⟩ := exists_ne (0 : D.sections)
    let B := IsCompactDivisor.of_dense (D.dense_nonzero hs)
    obtain ⟨i,ho,_,hc,f,hf,hfi,hN⟩ := hD.exists_rational_component hm hz hk' B
    obtain ⟨hr,hg⟩ := hD.isGreatest_adjoint_of_component hn (B.component i) i.property.1.1 ho hc
    have hred : (B.component i).reducedLine.IsReducedSection
        (B.component i).reducedSection (range f) := by
      rw [hfi]
      exact (B.component i).isReduced_reducedSection
    have hdeg : H.intersectionNumber d (B.component i).reducedLine =
        H.degreeOnCurve hf.holomorphic :=
      hf.isCurveNormalization.intersectionNumber_eq_degree d hred H
    rw [hdeg] at hr hg
    refine Or.inl ⟨f,hf,hN,?_,hg⟩
    have he : 0 < (H.degreeOnCurve hf.holomorphic : ℝ) / 2 := by
      rw [← hr]
      exact div_pos (by exact_mod_cast hm') (by exact_mod_cast hn)
    exact_mod_cast (show 0 < (H.degreeOnCurve hf.holomorphic : ℝ) by linarith)
  exact Or.inr he

end ComplexGeometry.LineCocycle
