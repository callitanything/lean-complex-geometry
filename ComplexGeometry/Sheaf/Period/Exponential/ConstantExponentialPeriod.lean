module

import ComplexGeometry.Sheaf.Period.Exponential.PeriodExponentialLocal
import ComplexGeometry.Fibration.IntegralFrame.PrescribedIntegralFrame
import ComplexGeometry.Curve.Removable.BoundedCurveConstant
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriods
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis
import ComplexGeometry.Sheaf.Period.Exponential.PositiveComplement

/-!
# Constancy of the exponential period on a compact curve
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [ChartedSpace ℂ B]
  {p : C(X, B)} {hp : IsProperMap p} {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

namespace IntegralPeriods

variable {P : IntegralPeriods p hp U} {s : integralFirstSections p U}
  (hP : P.IsNormalized s)

include hP

variable [LocallyCompactSpace X] [SecondCountableTopology X] [StronglyLocallyContractibleSpace X]
  (h : HasProductBasis p U)

include h

variable [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [PreconnectedSpace B]
  (hu : (U : Set B) ∈ codiscrete B)

include hu

theorem IsNormalized.exists_common_exponential (a : U) :
    ∃ τ : ℂ, 0 < τ.im ∧ ∀ (b : U) d,
      IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d →
      0 < (P.value b d).im → UpperDisc.q (P.value b d) = UpperDisc.q τ := by
  obtain ⟨q, hbound, hq⟩ := hP.exists_exponential
  have hdiff : ∀ b ∈ (U : Set B), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q b := by
    intro b hb
    obtain ⟨d, hd, hpos⟩ := hP.exists_positive ⟨b, hb⟩
    obtain ⟨V, e, hbV, t, ht, he⟩ := exists_integralFrame_of_basis_at h ⟨b, hb⟩ hd
    have hpos' : 0 < (P.period e t ⟨b, hbV⟩).im := by
      rw [P.period_apply, he]
      exact hpos
    exact mdifferentiableAt_of_frame hq ht hpos'
  obtain ⟨d, hd, hpos⟩ := hP.exists_positive a
  refine ⟨P.value a d, hpos, ?_⟩
  intro b d' hd' hpos'
  rw [hq b d' hd' hpos', hq a d hd hpos]
  exact eq_of_bounded_on_codiscrete_curve U.isOpen hu hdiff hbound b.property a.property

end IntegralPeriods

end ComplexGeometry
