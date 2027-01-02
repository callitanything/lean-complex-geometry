module

import ComplexGeometry.Sheaf.Period.Exponential.PositiveComplement
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriods
import ComplexGeometry.Analysis.HalfPlane.ComplementaryPeriod

/-!
# Fiberwise uniqueness of the complementary generator with a prescribed period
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

variable {τ : ℂ} (hτ : 0 < τ.im)
  (hc : ∀ (b : U) d, IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d →
    0 < (P.value b d).im → UpperDisc.q (P.value b d) = UpperDisc.q τ)

include hτ hc in
theorem IsNormalized.existsUnique_complement (b : U) :
    ∃! d, IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d ∧ P.value b d = τ := by
  obtain ⟨d, hd, hpos⟩ := hP.exists_positive b
  exact hd.existsUnique_of_q_eq (P.value b) (hP.one b) hpos hτ (hc b d hd hpos)

end IntegralPeriods

end ComplexGeometry
