module

import ComplexGeometry.LineBundle.Meromorphic.GermProducts
import ComplexGeometry.Divisor.Jet.QuotientValue
public import ComplexGeometry.Divisor.Equation.LocalPresentation
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil

/-!
# Clearing the denominators of a finite family of meromorphic functions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open holomorphicGerms

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

/-- The linear embedding defined by a denominator nonzero as a germ everywhere. -/
def quotientLinear (t : L.sections) (ht : Dense {x | t.val x ≠ 0}) :
    L.sections →ₗ[ℂ] meromorphicFunctions E M where
  toFun s := meromorphicQuotient s t ht
  map_add' a b := by
    apply Subtype.ext
    funext x
    change toFraction E x (L.sectionGermLinear x (a + b)) / toFraction E x (sectionGerm t x) =
      (meromorphicQuotient a t ht).val x + (meromorphicQuotient b t ht).val x
    rw [map_add, map_add, add_div]
    rfl
  map_smul' c a := by
    apply Subtype.ext
    funext x
    change toFraction E x (L.sectionGermLinear x (c • a)) / toFraction E x (sectionGerm t x) =
      c • (meromorphicQuotient a t ht).val x
    rw [map_smul, map_smul, smul_div_assoc]
    rfl

theorem injective_quotientLinear (t : L.sections) (ht : Dense {x | t.val x ≠ 0}) :
    Injective (quotientLinear t ht) :=
  (injective_iff_map_eq_zero _).mpr fun s ↦ (meromorphicQuotient_eq_zero_iff s t ht).mp

/-- Change one factor in a tensor product of denominators. -/
theorem meromorphicQuotient_weighted_update {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} (A : ∀ i, LineCocycle E M (κ i)) (q : ∀ i, (A i).sections)
    (hq : ∀ i, Dense {x | (q i).val x ≠ 0}) (i : I) (p : (A i).sections) :
    meromorphicQuotient (weightedSection A (update q i p) (fun _ ↦ 1))
      (weightedSection A q (fun _ ↦ 1)) (dense_weightedSection _ hq) =
      meromorphicQuotient p (q i) (hq i) := by
  apply Subtype.ext
  funext x
  rw [meromorphicQuotient_apply, meromorphicQuotient_apply,
    sectionGerm_weightedSection, sectionGerm_weightedSection]
  simp only [pow_one, map_prod, ← Finset.prod_div_distrib]
  rw [Finset.prod_eq_single i]
  · rw [update_self]
  · intro j _ hji
    rw [update_of_ne hji]
    exact div_self (toFraction_eq_zero_iff.not.mpr (sectionGerm_ne_zero_of_dense (hq j) x))
  · simp

/-- Put a finite family in one linear system, allowing common zeros. -/
theorem exists_common_denominator {I : Type*} [Fintype I] (f : I → meromorphicFunctions E M) :
    ∃ (A : LineCocycle E M (I → M)) (t : A.sections) (ht : Dense {x | t.val x ≠ 0})
      (s : I → A.sections), ∀ i, meromorphicQuotient (s i) t ht = f i := by
  classical
  choose L p q hq hp hrel using fun i ↦ exists_reduced_sections (f i)
  let m : I → ℕ := fun _ ↦ 1
  refine ⟨weightedTensor L m, weightedSection L q m, dense_weightedSection m hq,
    fun i ↦ weightedSection L (update q i (p i)) m, fun i ↦ ?_⟩
  exact (meromorphicQuotient_weighted_update L q hq i (p i)).trans (hp i)

end ComplexGeometry.LineCocycle
