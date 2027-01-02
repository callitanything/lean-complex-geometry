module

import ComplexGeometry.Sheaf.Period.Gluing.IntegralGluingAt
import ComplexGeometry.Fibration.Period.Frame.LocalPeriodRatio
import ComplexGeometry.Fibration.Period.Frame.UniqueComplement
import ComplexGeometry.Fibration.IntegralFrame.PrescribedIntegralFrame
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriods
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis

/-!
# Gluing a second generator with a fixed upper half plane period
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

variable {τ : ℂ} (hτ : 0 < τ.im)
  (hc : ∀ (b : U) d, IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d →
    0 < (P.value b d).im → UpperDisc.q (P.value b d) = UpperDisc.q τ)

include hτ hc in
theorem IsNormalized.existsUnique_frame_of_exponential :
    ∃! t : integralFirstSections p U, IsIntegralFrame p hp s t ∧
      ∀ b : U, P.period le_rfl t b = τ := by
  let Q : ∀ b : U, fiberCohomology p b.val ℤ → Prop := fun b d ↦
    IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d ∧ P.value b d = τ
  have hu : ∀ b x y, Q b x → Q b y → x = y := by
    intro b x y hx hy
    obtain ⟨d, hd, huniq⟩ := hP.existsUnique_complement hτ hc b
    exact (huniq x hx).trans (huniq y hy).symm
  have hl : ∀ b : U, ∃ (V : Opens B) (e : V ≤ U) (hb : b.val ∈ V)
      (t : integralFirstSections p V), ∀ᶠ a in 𝓝 (⟨b.val, hb⟩ : V),
        Q ⟨a.val, e a.property⟩ (integralFirstValue p hp a.val a.property t) := by
    intro b
    obtain ⟨d, hd, _⟩ := hP.existsUnique_complement hτ hc b
    obtain ⟨V, e, hb, t, ht, htd⟩ := exists_integralFrame_of_basis_at h b hd.1
    have hper : P.period e t ⟨b.val, hb⟩ = τ := by
      rw [P.period_apply, htd]
      exact hd.2
    have he := eventually_period_eq hτ hc ht hper
    refine ⟨V, e, hb, t, ?_⟩
    filter_upwards [he] with a ha
    refine ⟨?_, ?_⟩
    · simpa only [integralFirstValue_restrict] using ht a
    · simpa only [P.period_apply] using ha
  obtain ⟨t, ht, htuniq⟩ := existsUnique_integralFirstSection_of_eventually p hp Q hu hl
  refine ⟨t, ?_, ?_⟩
  · exact ⟨fun b ↦ (ht b).1, fun b ↦ (ht b).2⟩
  · intro t' ht'
    apply htuniq t'
    intro b
    exact ⟨ht'.1 b, ht'.2 b⟩

end IntegralPeriods

end ComplexGeometry
