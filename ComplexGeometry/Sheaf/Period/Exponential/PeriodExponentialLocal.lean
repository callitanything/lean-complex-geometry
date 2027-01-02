module

public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriods

/-!
# A local formula for the exponential of a period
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

variable {q : B → ℂ} (hq : ∀ (b : U) d, IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d →
  0 < (P.value b d).im → UpperDisc.q (P.value b d) = q b.val)

include hq

variable {t : integralFirstSections p V} {e : V ≤ U}
  (ht : IsIntegralFrame p hp (integralFirstRestrict p e s) t)

include ht

theorem eventually_q_eq {b : V} (hb : 0 < (P.period e t b).im) :
    ∀ᶠ a in 𝓝 b, UpperDisc.q (P.period e t a) = q a.val := by
  have hpos : ∀ᶠ a in 𝓝 b, 0 < (P.period e t a).im := by
    have hh : ContinuousAt (fun a : V ↦ (P.period e t a).im) b :=
      Complex.continuous_im.continuousAt.comp (P.period e t).contMDiff.continuous.continuousAt
    exact hh (isOpen_lt continuous_const continuous_id |>.mem_nhds hb)
  filter_upwards [hpos] with a ha
  apply hq ⟨a.val, e a.property⟩ (integralFirstValue p hp a.val a.property t)
  · simpa only [integralFirstValue_restrict] using ht a
  · exact ha

theorem mdifferentiableAt_of_frame {b : V} (hb : 0 < (P.period e t b).im) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q b.val := by
  have hreg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun a : V ↦ UpperDisc.q (P.period e t a)) b := by
    change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞
      (fun a : V ↦ Complex.exp (P.period e t a * (2 * Real.pi * Complex.I))) b
    exact Complex.contDiff_exp.contMDiff.contMDiffAt.comp b
      ((P.period e t).contMDiff.contMDiffAt.mul contMDiffAt_const)
  have heq : (q ∘ (Subtype.val : V → B)) =ᶠ[𝓝 b] (fun a : V ↦ UpperDisc.q (P.period e t a)) := by
    filter_upwards [eventually_q_eq hq ht hb] with a ha
    exact ha.symm
  have hqreg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (q ∘ (Subtype.val : V → B)) b :=
    hreg.congr_of_eventuallyEq heq
  exact ((contMDiffAt_subtype_iff (f := q) (x := b)).mp hqreg).mdifferentiableAt (by simp)

end IntegralPeriods

end ComplexGeometry
