module

import ComplexGeometry.Divisor.Reduced.ReducedRestrictionBound
import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorWeight

/-!
# A uniform bound by the sum of the component multiplicities
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι : Type u} {A : LineCocycle E X ι} {s : A.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)

namespace LineCocycle

namespace IsCompactDivisor

include D

/-- Peel off reduced factors. This counts every copy of each component
without testing sections on a thickening by point values. -/
theorem finrank_sub_le_sum_weight
    (h : ∀ j : ↥(divisorComponents s), ∀ {κ : Type u} (M : LineCocycle E X κ),
      ∀ v : M.sections, (∃ x ∈ j.val, v.val x ≠ 0) →
        ∀ u : M.sections, ∃ c : ℂ, ∀ x ∈ j.val, u.val x = c * v.val x)
    {κ : Type u} (M : LineCocycle E X κ) :
    (finrank ℂ M.sections : ℤ) - finrank ℂ (A.homLine M).sections ≤
      ∑ᶠ j : ↥(divisorComponents s), (D.weight j : ℤ) := by
  classical
  let := D.finite.fintype
  rw [finsum_eq_sum_of_fintype]
  refine D.induction (fun J t ↦ ∀ {ν : Type u} (K : LineCocycle E X ν),
    (finrank ℂ K.sections : ℤ) - finrank ℂ (J.homLine K).sections ≤
      ∑ j, ((J.orderAlong t (D.arc j)).toNat : ℤ)) ?_ ?_ M
  · intro μ J t ht ν K
    have ht' := J.picardClass_eq_one_iff.mpr ⟨t, ht⟩
    obtain ⟨e⟩ := (picardClass_eq_iff (J.homLine K) K).mp
      (by simp [homLine, picardClass_tensor, picardClass_dual, ht'])
    rw [(e.sectionsEquiv.restrictScalars ℂ).finrank_eq, sub_self]
    exact Finset.sum_nonneg (fun _ _ ↦ Int.natCast_nonneg _)
  · intro μ J t j g _ ht hg ih ν K
    let C := (D.component j).reducedLine
    have h₁ := (D.component j).isReduced_reducedSection.finrank_le_of_proportional K (h j K)
    have h₂ := ih (C.homLine K)
    obtain ⟨e⟩ := (picardClass_eq_iff ((C.homLine J).homLine (C.homLine K))
      (J.homLine K)).mp (by
        simp only [homLine, picardClass_tensor, picardClass_dual]
        group)
    rw [(e.sectionsEquiv.restrictScalars ℂ).finrank_eq] at h₂
    have he (i : ↥(divisorComponents s)) :
        ((J.orderAlong t (D.arc i)).toNat : ℤ) =
          (((C.homLine J).orderAlong g (D.arc i)).toNat : ℤ) +
          if i = j then 1 else 0 := by
      rw [D.order_remove i ht j g hg]
      split <;> simp [C]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp only [C] at h₂ ⊢
    omega

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
