module

public import ComplexGeometry.Surface.Divisor.Tree.RationalTree
public import ComplexGeometry.Surface.Normalization.Euler
import ComplexGeometry.Divisor.Meridian.TransverseCount
import ComplexGeometry.Divisor.Reduced.ReducedDivision

/-!
# Intersections in a tree of rational curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] (d : finrank ℂ E = 2)

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E S) (A B : ↥(analyticComponents E S))

open LineCocycle

theorem transverse_inter_of_weight_le_one (hne : A ≠ B) (hw : h.componentWeight d A B ≤ 1)
    (hn : (A.val ∩ B.val).Nonempty) :
    ∃ x, A.val ∩ B.val = {x} ∧ Injective
      ((sectionDifferential (h.component A.property).reducedSection x).prod
       (sectionDifferential (h.component B.property).reducedSection x)) := by
  have hf := h.finite_inter_components d A B hne
  rw [h.componentWeight_of_ne d A B hne] at hw
  have hl := (h.component A.property).ncard_inter_le_intersectionNumber d
    (h.component B.property) hf
  have hp := (Set.ncard_pos hf).mpr hn
  have he : (A.val ∩ B.val).ncard = 1 := by omega
  obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp he
  have hc := (h.component A.property).commonZeros_reducedSection (h.component B.property)
  have hf' := hc.symm ▸ hf
  refine ⟨x,hx,(intersectionNumber_eq_ncard_iff d
    (h.component A.property).isReduced_reducedSection.dense_nonzero hf').mp ?_ x
      ((hc.trans hx).symm ▸ mem_singleton x)⟩
  rw [hc]
  change (h.component A.property).intersectionNumber d (h.component B.property) = _
  omega

theorem IsRationalTree.transverse (ht : h.IsRationalTree d)
    (hne : A ≠ B) (hn : (A.val ∩ B.val).Nonempty) :
    ∃ x, A.val ∩ B.val = {x} ∧ Injective
      ((sectionDifferential (h.component A.property).reducedSection x).prod
       (sectionDifferential (h.component B.property).reducedSection x)) :=
  h.transverse_inter_of_weight_le_one d A B hne ((h.isRationalTree_iff d).mp ht |>.2.2 A B) hn

end IsAnalyticHypersurface

namespace LineCocycle.IsReducedSection

variable {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (hr : L.IsReducedSection s S)

include hr d in
theorem arithmeticGenus_nonneg (hc : IsConnected S) : 0 ≤ arithmeticGenus s := by
  rw [← hr.isAnalyticHypersurface.arithmeticGenus_eq d hr]
  exact hr.isAnalyticHypersurface.arithmeticGenus_nonneg d hc

theorem arithmeticGenus_eq_zero_iff_tree (hc : IsConnected S) :
    arithmeticGenus s = 0 ↔ hr.isAnalyticHypersurface.IsRationalTree d := by
  rw [← hr.isAnalyticHypersurface.arithmeticGenus_eq d hr]
  exact hr.isAnalyticHypersurface.arithmeticGenus_eq_zero_iff d hc

end LineCocycle.IsReducedSection

end ComplexGeometry
