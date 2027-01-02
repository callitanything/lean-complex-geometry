module

public import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriods
import ComplexGeometry.Analysis.HalfPlane.ComplementaryPeriod
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc

/-!
# The exponential period as a function on the base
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

theorem IsNormalized.exists_positive (b : U) :
    ∃ d, IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d ∧ 0 < (P.value b d).im := by
  obtain ⟨d, hd⟩ := hP.primitive b
  have hn := hP.nonreal b d hd
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · refine ⟨-d, hd.neg_right, ?_⟩
    simpa only [map_neg, Complex.neg_im] using neg_pos.mpr hneg
  · exact ⟨d, hd, hpos⟩

theorem IsNormalized.exists_exponential :
    ∃ q : B → ℂ, (∀ b ∈ U, ‖q b‖ ≤ 1) ∧
      ∀ (b : U) d, IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d → 0 < (P.value b d).im →
        UpperDisc.q (P.value b d) = q b.val := by
  classical
  choose d hd hpos using hP.exists_positive
  let q : B → ℂ := fun b ↦ if hb : b ∈ U then UpperDisc.q (P.value ⟨b, hb⟩ (d ⟨b, hb⟩)) else 0
  refine ⟨q, ?_, ?_⟩
  · intro b hb
    have hm := (UpperDisc.q_mem_iff _).2 (hpos ⟨b, hb⟩)
    have hlt : ‖UpperDisc.q (P.value ⟨b, hb⟩ (d ⟨b, hb⟩))‖ < 1 := hm.2
    simpa only [q, dite_eq_left hb] using hlt.le
  · intro b x hx hxp
    have he := (hd b).q_eq_of_im_pos (P.value b) (hP.one b) hx (hpos b) hxp
    simpa only [q, dite_eq_left b.property] using he.symm

end IntegralPeriods

end ComplexGeometry
