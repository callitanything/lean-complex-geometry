module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Algebra.Pi

/-!
# Separating the factors of a finite product with a single tuple
-/

public section

open Function

namespace ComplexGeometry

namespace FiniteBranches

variable {R ι : Type*} [CommRing R] [IsDomain R] [Finite ι]
  {A : Subalgebra R (ι → R)}

theorem exists_pointSupported {v : ι → R} (hv : v ∈ A) (hi : Injective v) (i : ι) :
    ∃ b ∈ A, b i ≠ 0 ∧ ∀ j, j ≠ i → b j = 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let b : ι → R := ∏ j ∈ Finset.univ.erase i, (v - algebraMap R (ι → R) (v j))
  refine ⟨b, ?_, ?_, ?_⟩
  · exact A.prod_mem (fun j hj ↦ A.sub_mem hv (A.algebraMap_mem (v j)))
  · change (∏ j ∈ Finset.univ.erase i, (v - algebraMap R (ι → R) (v j))) i ≠ 0
    simp only [Finset.prod_apply, Pi.sub_apply, Pi.algebraMap_apply]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    intro he
    exact (Finset.ne_of_mem_erase hj) (hi he.symm)
  · intro j hji
    change (∏ k ∈ Finset.univ.erase i, (v - algebraMap R (ι → R) (v k))) j = 0
    simp only [Finset.prod_apply, Pi.sub_apply, Pi.algebraMap_apply]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
    simp

theorem exists_multiplier {v : ι → R} (hv : v ∈ A) (hi : Injective v) :
    ∃ b : ι → R, (∀ i, b i ≠ 0) ∧ ∀ a : ι → R, a * b ∈ A := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose c hc hcn hcz using fun i ↦ exists_pointSupported hv hi i
  let b : ι → R := ∑ i, c i
  have hb (i : ι) : b i = c i i := by
    simp only [b, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      exact hcz j i (Ne.symm hji)
    · simp
  refine ⟨b, fun i ↦ (hb i) ▸ hcn i, ?_⟩
  intro a
  have he : a * b = ∑ i, (a i) • c i := by
    funext j
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb]
    rw [Finset.sum_eq_single j]
    · intro i hi hij
      rw [hcz i j (Ne.symm hij), mul_zero]
    · simp
  rw [he]
  exact A.sum_mem (fun i hi ↦ A.smul_mem (hc i) (a i))

end FiniteBranches

end ComplexGeometry
