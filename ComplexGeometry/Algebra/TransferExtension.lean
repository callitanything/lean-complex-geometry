module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Extension of invariant real characters from finite-index subgroups
-/

public section

namespace ComplexGeometry

variable {G : Type*} [Group G] {H : Subgroup G} [H.FiniteIndex]

private theorem transfer_restrict {A : Type*} [CommGroup A] (ψ : H →* A)
    (hinv : ∀ (x y : H) (g : G), g⁻¹ * x.val * g = y.val → ψ x = ψ y) (x : H) :
    ψ.transfer x.val = (ψ x) ^ H.index := by
  classical
  let : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  calc
    _ = ∏ q : Quotient (MulAction.orbitRel (Subgroup.zpowers x.val) (G ⧸ H)),
        (ψ x) ^ Function.minimalPeriod (x.val • ·) q.out := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [← map_pow]
      apply (hinv (x ^ Function.minimalPeriod (x.val • ·) q.out) _ q.out.out ?_).symm
      rfl
    _ = (ψ x) ^ H.index := by
      rw [Finset.prod_pow_eq_pow_sum, ← Subgroup.index_eq_sum_minimalPeriod]

/-- An additive character which agrees on conjugate elements of a finite-index
subgroup extends to an additive character on the ambient group. -/
theorem exists_extension_of_invariant_character (χ : Additive H →+ ℝ)
    (hi : ∀ (x y : H) (g : G), g⁻¹ * x.val * g = y.val →
      χ (Additive.ofMul x) = χ (Additive.ofMul y)) :
    ∃ φ : Additive G →+ ℝ, ∀ x : H, φ (Additive.ofMul x.val) = χ (Additive.ofMul x) := by
  let ψ : H →* Multiplicative ℝ := χ.toMultiplicative
  have hψ : ∀ (x y : H) (g : G), g⁻¹ * x.val * g = y.val → ψ x = ψ y := by
    intro x y g hg
    exact congrArg Multiplicative.ofAdd (hi x y g hg)
  let τ : Additive G →+ ℝ := ψ.transfer.toAdditive
  have hindex : (H.index : ℝ) ≠ 0 := by exact_mod_cast H.index_ne_zero
  let φ : Additive G →+ ℝ :=
    { toFun := fun g ↦ τ g / H.index
      map_zero' := by simp
      map_add' := by intro a b; simp [add_div] }
  refine ⟨φ, ?_⟩
  intro x
  have h := transfer_restrict ψ hψ x
  have hτ : τ (Additive.ofMul x.val) = (H.index : ℝ) * χ (Additive.ofMul x) := by
    have hh := congrArg Multiplicative.toAdd h
    change Multiplicative.toAdd (ψ.transfer x.val) = (H.index : ℝ) * Multiplicative.toAdd (ψ x)
    change Multiplicative.toAdd (ψ.transfer x.val) = H.index • Multiplicative.toAdd (ψ x) at hh
    simpa only [nsmul_eq_mul] using hh
  change τ (Additive.ofMul x.val) / H.index = χ (Additive.ofMul x)
  rw [hτ, mul_comm, mul_div_cancel_right₀ _ hindex]

end ComplexGeometry
