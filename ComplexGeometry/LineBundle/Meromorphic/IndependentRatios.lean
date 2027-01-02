module

import ComplexGeometry.LineBundle.Meromorphic.NormalizedProducts
import ComplexGeometry.Algebra.Polynomial.MonomialTest
import ComplexGeometry.Algebra.Polynomial.HomogeneousBox
import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.LineBundle.Meromorphic.CommonDenominator
public import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
import ComplexGeometry.Algebra.Polynomial.IndependentMonomials
import ComplexGeometry.Divisor.Jet.QuotientValue

/-!
# Algebraically independent ratios and linear systems
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : ℕ} (s : Fin (k + 1) → L.sections) (ht : Dense {x | (s 0).val x ≠ 0})

/-- A homogeneous independence test only needs to hold one degree at a time. -/
theorem algebraicIndependent_of_homogeneousProducts
    (h : ∀ D : ℕ, LinearIndependent ℂ (fun u : {u : Fin (k + 1) → ℕ // ∑ i, u i = D} ↦
      homogeneousProduct s u.val u.property)) :
    AlgebraicIndependent ℂ (fun i : Fin k ↦ meromorphicQuotient (s i.succ) (s 0) ht) := by
  classical
  rw [algebraicIndependent_iff_independent_products, linearIndependent_iff_linearIndepOn_finset]
  intro S
  let D := S.sup fun u ↦ ∑ i, u i
  let p (u : ↥S) : {v : Fin (k + 1) → ℕ // ∑ i, v i = D} :=
    ⟨Fin.cons (D - ∑ i, u.val i) u.val, by
      have hD : ∑ i, u.val i ≤ D := Finset.le_sup (f := fun w ↦ ∑ i, w i) u.property
      rw [Fin.sum_univ_succ]
      simp [Nat.sub_add_cancel hD]⟩
  have hi : Injective p := by
    intro u v huv
    apply Subtype.ext
    funext i
    simpa [p] using congrFun (congrArg Subtype.val huv) i.succ
  have he := ((h D).comp p hi).map' _ (LinearMap.ker_eq_bot.mpr
    (injective_quotientLinear _ (dense_powSection ht D)))
  change LinearIndependent ℂ (fun u : ↥S ↦ ∏ i : Fin k,
    meromorphicQuotient (s i.succ) (s 0) ht ^ u.val i)
  convert he using 1
  funext u
  simpa only [Function.comp_apply, p, Fin.cons_succ] using! (quotientLinear_padded s ht (p u).val (p u).property).symm

theorem finrank_power_lower_of_independent_ratios [CompactSpace M] [T2Space M]
    (h : AlgebraicIndependent ℂ (fun i : Fin k ↦ meromorphicQuotient (s i.succ) (s 0) ht))
    (n D : ℕ) (hD : k * n ≤ D) :
    (n + 1) ^ k ≤ finrank ℂ (L.power D).sections := by
  obtain ⟨u, _, hu, he⟩ := exists_homogeneous_box_with_tail k n D hD
  have hl : LinearIndependent ℂ (fun w ↦ homogeneousProduct s (u w) (hu w)) := by
    apply LinearIndependent.of_comp (quotientLinear _ (dense_powSection ht D))
    convert linearIndependent_monomial_box h (n + 1) using 1
    funext w
    simpa only [Function.comp_apply, he] using! quotientLinear_padded s ht (u w) (hu w)
  have := (L.power D).finiteDimensional_sections
  simpa using hl.fintype_card_le_finrank

end ComplexGeometry.LineCocycle
