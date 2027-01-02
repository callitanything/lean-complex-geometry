module

import ComplexGeometry.Fibration.IntegralFrame.IntegralPeriodFrame
import ComplexGeometry.Sheaf.Period.Exponential.ConstantExponentialPeriod
public import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriods
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis
import ComplexGeometry.Fibration.Period.Frame.UniqueComplement
import ComplexGeometry.Sheaf.Period.Exponential.PositiveComplement

/-!
# A global integral frame with constant periods over a compact curve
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

/-- The second generator may be prescribed at any point, with the
orientation fixed by the upper half plane. -/
theorem IsNormalized.existsUnique_frame_of_value (a : U) {d : fiberCohomology p a.val ℤ}
    (hd : IsIntegerBasisPair (integralFirstValue p hp a.val a.property s) d)
    (hpos : 0 < (P.value a d).im) :
    ∃! t : integralFirstSections p U, IsIntegralFrame p hp s t ∧
      integralFirstValue p hp a.val a.property t = d ∧
      ∀ b : U, P.period le_rfl t b = P.value a d := by
  obtain ⟨τ, hτ, hc⟩ := hP.exists_common_exponential h hu a
  have hc' : ∀ (b : U) d', IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d' →
      0 < (P.value b d').im → UpperDisc.q (P.value b d') = UpperDisc.q (P.value a d) := by
    intro b d' hd' hpos'
    exact (hc b d' hd' hpos').trans (hc a d hd hpos).symm
  obtain ⟨t, ht, htuniq⟩ := hP.existsUnique_frame_of_exponential h hpos hc'
  obtain ⟨d₀, hd₀, hdu⟩ := hP.existsUnique_complement hpos hc' a
  have htd : integralFirstValue p hp a.val a.property t = d := by
    apply (hdu _ ⟨ht.1 a, ?_⟩).trans (hdu d ⟨hd, rfl⟩).symm
    exact ht.2 a
  refine ⟨t, ⟨ht.1, htd, ht.2⟩, ?_⟩
  intro t' ht'
  exact htuniq t' ⟨ht'.1, ht'.2.2⟩

theorem IsNormalized.exists_frame (a : U) :
    ∃ (τ : ℂ) (_ : 0 < τ.im) (t : integralFirstSections p U),
      IsIntegralFrame p hp s t ∧ ∀ b : U, P.period le_rfl t b = τ := by
  obtain ⟨d, hd, hpos⟩ := hP.exists_positive a
  obtain ⟨t, ht, -⟩ := hP.existsUnique_frame_of_value h hu a hd hpos
  exact ⟨P.value a d, hpos, t, ht.1, ht.2.2⟩

end IntegralPeriods

end ComplexGeometry
