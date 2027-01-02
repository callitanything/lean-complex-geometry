module

import ComplexGeometry.LineBundle.Section.AssociatedSections
public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociation
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Testing a weighted presentation in local frames

If the factors have dense nonvanishing loci, products of their local
equations can be compared up to units in any convenient frames.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype J] {ι : J → Type*}
  {L : ∀ j, LineCocycle E M (ι j)} {s : ∀ j, (L j).sections}
  {A : LineCocycle E M κ} {u : A.sections} {m : J → ℕ}

theorem dense_weightedSection (m : J → ℕ) (hs : ∀ j, Dense {x | (s j).val x ≠ 0}) :
    Dense {x | (weightedSection L s m).val x ≠ 0} := by
  classical
  have hd (S : Finset J) : Dense {x | ∀ j ∈ S, (s j).val x ≠ 0} := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      have h := (hs j).inter_of_isOpen_left ih ((L j).isOpen_nonzero (s j))
      simpa only [Finset.forall_mem_insert, mem_ofPred_eq, ofPred_and] using h
  apply (hd Finset.univ).mono
  intro x hx
  change (∏ j, (s j).val x ^ m j) ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact pow_ne_zero _ (hx j (Finset.mem_univ j))

theorem presents_of_local (hs : ∀ j, Dense {x | (s j).val x ≠ 0})
    (h : ∀ x, ∃ (i : ∀ j, ι j) (k : κ), (∀ j, x ∈ (L j).domain (i j)) ∧
      x ∈ A.domain k ∧ LocallyAssociatedAt E
        (fun y ↦ ∏ j, (L j).coeff (s j).val (i j) y ^ m j) (A.coeff u.val k) x) :
    Presents L s m u := by
  change ∃ e : (weightedTensor L m).Iso A, e.sectionsEquiv (weightedSection L s m) = u
  apply exists_iso_of_associated (dense_weightedSection m hs)
  intro x
  obtain ⟨i, k, hi, hk, hassoc⟩ := h x
  refine ⟨i, k, hi, hk, ?_⟩
  have heq : (weightedTensor L m).coeff (weightedSection L s m).val i =
      fun y ↦ ∏ j, (L j).coeff (s j).val (i j) y ^ m j := by
    funext y
    exact coeff_weightedTensor L s m i y
  rwa [heq]

end ComplexGeometry.LineCocycle
