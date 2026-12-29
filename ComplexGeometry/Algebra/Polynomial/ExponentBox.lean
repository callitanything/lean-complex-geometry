module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting bounded exponent vectors by their affine dimension
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Radial

open Module Submodule

variable {ι : Type*} [Fintype ι]

/-- Some of the coordinate functionals separate the points of `W`. -/
theorem exists_separating_coordinates (W : Submodule ℚ (ι → ℚ)) :
    ∃ r ≤ finrank ℚ W, ∃ u : Fin r → ι,
      ∀ x ∈ W, (∀ i, x (u i) = 0) → x = 0 := by
  classical
  let c (i : ι) : W →ₗ[ℚ] ℚ := (LinearMap.proj i).comp W.subtype
  obtain ⟨f, hf, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (range c)
  choose u hu using hf
  refine ⟨_, (span ℚ (range c)).finrank_le.trans_eq (finrank_linearMap_self ℚ ℚ W),
    u, fun x hx hz ↦ ?_⟩
  let g : (W →ₗ[ℚ] ℚ) →ₗ[ℚ] ℚ := LinearMap.applyₗ (⟨x, hx⟩ : W)
  have h : span ℚ (range c) ≤ LinearMap.ker g := by
    rw [← hspan, span_le]
    rintro _ ⟨i, rfl⟩
    rw [← hu]
    exact hz i
  ext i
  exact h (subset_span (mem_range_self (f := c) i))

/-- View a monomial exponent as a vector over the rationals. -/
def exponentVector (a : ι →₀ ℕ) : ι → ℚ := fun i ↦ a i

/-- A bounded family of nonnegative integral exponents has at most
`(N + 1) ^ k` elements if no `k + 1` differences from a common base
are rationally independent. -/
theorem card_exponents_le {S : Set (ι →₀ ℕ)} {N k : ℕ}
    (hb : ∀ a ∈ S, ∀ i, a i ≤ N)
    (hd : ∀ a ∈ S, ∀ (n : ℕ) (b : Fin n → ι →₀ ℕ), (∀ j, b j ∈ S) →
      LinearIndependent ℚ (fun j ↦ exponentVector (b j) - exponentVector a) → n ≤ k) :
    Nat.card S ≤ (N + 1) ^ k := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  let v (b : ι →₀ ℕ) := exponentVector b - exponentVector a
  let W := span ℚ (v '' S)
  have hw : finrank ℚ W ≤ k := by
    obtain ⟨f, hf, _, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (v '' S)
    choose b hb' he using hf
    exact hd a ha _ b hb' ((funext he : (fun j ↦ v (b j)) = f).symm ▸ hi)
  obtain ⟨r, hr, u, hu⟩ := exists_separating_coordinates W
  let p (b : S) (i : Fin r) : Fin (N + 1) :=
    ⟨b.val (u i), Nat.lt_succ_of_le (hb _ b.property _)⟩
  have hp : Injective p := by
    intro b c h
    have hmem (y : S) : v y.val ∈ W := subset_span (mem_image_of_mem v y.property)
    have he : v b.val - v c.val = 0 := by
      apply hu _ (W.sub_mem (hmem b) (hmem c))
      intro i
      have hi : b.val (u i) = c.val (u i) := congrArg Fin.val (congrFun h i)
      simp [v, exponentVector, hi]
    have he' : exponentVector b.val = exponentVector c.val := sub_left_inj.mp (sub_eq_zero.mp he)
    refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
    exact Nat.cast_injective (R := ℚ) (congrFun he' i)
  refine (Nat.card_le_card_of_injective p hp).trans ?_
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using
    (Nat.pow_le_pow_right (Nat.succ_pos N) (hr.trans hw))

end ComplexGeometry.Radial
