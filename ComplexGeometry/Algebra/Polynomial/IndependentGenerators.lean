module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Independent elements of a prescribed generating set
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Algebra

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [IsDomain A]

/-- The generating set need not be finite. -/
theorem exists_algebraicIndependent_in_generators {S : Set A} (hS : adjoin K S = ⊤)
    {n : ℕ} (hn : (n : Cardinal) ≤ trdeg K A) :
    ∃ x : Fin n → A, (∀ i, x i ∈ S) ∧ AlgebraicIndependent K x := by
  have : Algebra.IsIntegral (adjoin K S) A := by
    apply Algebra.isIntegral_of_surjective
    intro a
    exact ⟨⟨a, by rw [hS]; trivial⟩, rfl⟩
  have : Algebra.IsAlgebraic (adjoin K S) A := inferInstance
  obtain ⟨T, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := K) S
  rw [← hb.cardinalMk_eq_trdeg] at hn
  obtain ⟨f⟩ : Nonempty (Fin n ↪ T) :=
    Cardinal.lift_mk_le'.mp (by simpa [Cardinal.mk_fin] using hn)
  exact ⟨fun i ↦ (f i).val, fun i ↦ ht (f i).property, hb.1.comp f f.injective⟩

end ComplexGeometry
