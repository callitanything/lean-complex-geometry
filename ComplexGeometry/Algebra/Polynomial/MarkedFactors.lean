module

public import ComplexGeometry.Algebra.Polynomial.MarkedProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Reconstructing products from their marked factors

The set of marks can contain unused pairs. This permits one finite list
to be used on several patches, even when the number of factors varies.
-/

public section

open Finset

namespace ComplexGeometry

variable {R A J : Type*} [CommMonoidWithZero R] [CommMonoidWithZero A] [Fintype J]
  {s : J → R} {m a : J → ℕ} {T u : R}

theorem prod_markedProduct_pow (s : J → R) {W : Finset (ℕ × ℕ)}
    (hw : ∀ i, (m i, a i) ∈ W) (b : ℕ × ℕ → ℕ) :
    (∏ w : W, (markedProduct s m a w.val) ^ b w.val) =
      ∏ i, (s i) ^ b (m i, a i) := by
  classical
  simp_rw [markedProduct, ← Finset.prod_pow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.prod_eq_single ⟨(m i, a i), hw i⟩]
  · simp
  · intro w hw' hne
    have hn : (m i, a i) ≠ w.val := by
      intro he
      apply hne
      exact Subtype.ext he.symm
    simp [hn]
  · simp

theorem map_markedProduct (e : R →* A) (s : J → R) (m a : J → ℕ) (w : ℕ × ℕ) :
    e (markedProduct s m a w) = markedProduct (e ∘ s) m a w := by
  classical
  simp only [markedProduct, map_prod, Function.comp_apply]
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs <;> simp

theorem markedProduct_ne_zero [IsCancelMulZero R] [Nontrivial R]
    (hw : ℕ × ℕ) (hne : ∀ i, (m i, a i) = hw → s i ≠ 0) :
    markedProduct s m a hw ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  by_cases hmark : (m i, a i) = hw
  · simpa [markedProduct, hmark] using hne i hmark
  · simp [hmark]

theorem IsReducedPair.map (h : IsReducedPair T u s m a) (e : R ≃* A) :
    IsReducedPair (e T) (e u) (e ∘ s) m a := by
  classical
  refine ⟨?_, ?_, h.positive, ?_, ?_⟩
  · simpa [Function.comp_def, ← map_pow, ← map_prod] using h.first.map e
  · simpa [Function.comp_def, ← map_pow, ← map_prod] using h.second.map e
  · intro i z hz
    have hz' : e.symm z * e.symm z ∣ s i := by
      have := map_dvd e.symm hz
      simpa using this
    have hu := h.reduced i (e.symm z) hz'
    simpa using hu.map e
  · intro i j hij
    apply IsRelPrime.of_map e.symm
    simpa [Function.comp_def] using h.separate hij

theorem IsReducedPair.congr (h : IsReducedPair T u s m a)
    {T' u' : R} (hT : Associated T T') (hu : Associated u u') :
    IsReducedPair T' u' s m a := by
  exact ⟨h.first.trans hT, h.second.trans hu, h.positive, h.reduced, h.separate⟩

end ComplexGeometry
