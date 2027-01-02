module

import ComplexGeometry.Sheaf.Period.Exponential.PeriodExponentialLocal
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriods
import ComplexGeometry.Analysis.HalfPlane.PeriodExponential

/-!
# A constant exponential makes the period locally constant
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

variable {τ : ℂ} (hτ : 0 < τ.im)
  (hc : ∀ (b : U) d, IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d →
    0 < (P.value b d).im → UpperDisc.q (P.value b d) = UpperDisc.q τ)

variable {t : integralFirstSections p V} {e : V ≤ U}
  (ht : IsIntegralFrame p hp (integralFirstRestrict p e s) t)

include ht

include hτ hc in
theorem eventually_period_eq {b : V} (hb : P.period e t b = τ) :
    ∀ᶠ a in 𝓝 b, P.period e t a = τ := by
  have hpos : 0 < (P.period e t b).im := by rw [hb]; exact hτ
  have he := eventually_q_eq (q := fun _ ↦ UpperDisc.q τ) hc ht hpos
  have he' : ∀ᶠ a in 𝓝 b, UpperDisc.q (P.period e t a) = UpperDisc.q (P.period e t b) := by
    simpa only [hb] using he
  have hf := UpperDisc.eventually_eq_of_q_eq (P.period e t).contMDiff.continuous.continuousAt hpos he'
  simpa only [hb] using hf

end IntegralPeriods

end ComplexGeometry
