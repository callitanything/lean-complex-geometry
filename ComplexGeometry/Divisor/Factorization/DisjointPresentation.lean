module

import ComplexGeometry.LineBundle.Section.OnSubset.Association
public import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociation
public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import ComplexGeometry.LineBundle.Section.Ratio
import ComplexGeometry.Divisor.Equation.LocalPresentation
import ComplexGeometry.LineBundle.Section.AssociatedSections

/-!
# Combining factorizations with disjoint support
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [Fintype J] {ι : J → Type*}
  {L : ∀ j, LineCocycle E X (ι j)} {s : ∀ j, (L j).sections}
  {A : LineCocycle E X κ} {u : A.sections} {m : J → ℕ}

theorem associated_weighted_at_factor {j : J} {x : X}
    (h : ∀ i, i ≠ j → (s i).val x ≠ 0) (m : J → ℕ) :
    LocallyAssociatedAt E (fun y ↦ (L j).coeff (s j).val ((L j).indexAt x) y ^ m j)
      ((weightedTensor L m).coeff (weightedSection L s m).val
        ((weightedTensor L m).indexAt x)) x := by
  classical
  let g (i : J) (y : X) := (L i).coeff (s i).val ((L i).indexAt x) y ^ m i
  refine ⟨fun y ↦ ∏ i ∈ Finset.univ.erase j, g i y,?_,?_,?_⟩
  · apply ContMDiffAt.prod
    intro i hi
    exact ((L i).mem_sections_iff_at_index.mp (s i).property x).pow _
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact pow_ne_zero _ (by rw [coeff_indexAt]; exact h i (Finset.mem_erase.mp hi).1)
  · refine Eventually.of_forall fun y ↦ ?_
    exact (coeff_weightedTensor L s m (fun i ↦ (L i).indexAt x) y).trans
      (Finset.prod_erase_mul Finset.univ (fun i ↦ g i y) (Finset.mem_univ j)).symm

/-- Combine pointwise factorizations supported on disjoint divisors.
The list may be empty, and zero weights are allowed. -/
theorem presents_of_disjoint_factors (hd : ∀ j, Dense {x | (s j).val x ≠ 0})
    (hdis : ∀ j x, (s j).val x = 0 → ∀ k, k ≠ j → (s k).val x ≠ 0)
    (hu : ∀ x, (∀ j, (s j).val x ≠ 0) → u.val x ≠ 0)
    (hf : ∀ j, ∃ f : ((L j).power (m j)).Hom A,
      f.mapSections ((L j).powSection (s j) (m j)) = u ∧
        ∀ x, (s j).val x = 0 → f.val x ≠ 0) : Presents L s m u := by
  apply exists_iso_of_associated (dense_weightedSection m hd)
  intro x
  refine ⟨_,_,(weightedTensor L m).mem_domain x,A.mem_domain x,?_⟩
  by_cases hh : ∀ j, (s j).val x ≠ 0
  · apply associated_of_both_ne_zero _ (hu x hh)
    rw [weightedSection_apply]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hh j)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  obtain ⟨f,he,hn⟩ := hf j
  exact (associated_weighted_at_factor (hdis j x hj) m).symm.trans
    (associated_of_power_factor f he (hn x hj))

end LineCocycle

end ComplexGeometry
