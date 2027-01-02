module

public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.AnalyticSet.Hypersurface.ContainedHypersurface
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree

/-!
# Positive self-intersection of every nonempty effective divisor in the rank one case
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}

omit [ConnectedSpace M] in
theorem IsCompactDivisor.intersection_neg_of_negative_curves {s : L.sections}
    (D : IsCompactDivisor s) (hc : (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      H.intersectionNumber d C.reducedLine < 0))
    {x : M} (hx : s.val x = 0) :
    H.intersectionNumber d L < 0 := by
  obtain ⟨T,hT,_⟩ := D.hypersurface.exists_component_subset D.hypersurface
    (Subset.refl _) ⟨x,hx⟩
  let i : ↥(divisorComponents s) := ⟨T,hT⟩
  let := D.finite.fintype
  rw [← D.degree_eq_intersectionNumber, D.degree_eq_sum_component]
  refine Finset.sum_neg (fun j _ ↦ ?_) ⟨i,Finset.mem_univ i⟩
  rw [IsCompactDivisor.degree_eq_intersectionNumber]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast D.weight_pos j)
    (hc (D.component j) j.property.1.1)

omit [ConnectedSpace M] in
theorem rank_one_pairing_of_centered (he : (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))
    (A : LineCocycle E M ι) (B : LineCocycle E M μ) :
    canonicalSquare M d * A.intersectionNumber d B =
      (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B := by
  have hi := he A.centered B.centered
  rwa [A.centeredIso.intersectionNumber_left, B.centeredIso.intersectionNumber_right,
    A.centeredIso.intersectionNumber_right, B.centeredIso.intersectionNumber_right] at hi

omit [ConnectedSpace M] in
theorem positive_square_of_rank_one (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    {s : L.sections} (hs : Dense {x | s.val x ≠ 0}) {x : M} (hx : s.val x = 0) :
    0 < L.intersectionNumber d L := by
  have hn := (IsCompactDivisor.of_dense hs).intersection_neg_of_negative_curves h.2.1 hx
  apply pos_of_mul_pos_right _ h.1.le
  rw [rank_one_pairing_of_centered h.2.2 L L]
  exact mul_pos_of_neg_of_neg hn hn

end ComplexGeometry.LineCocycle
