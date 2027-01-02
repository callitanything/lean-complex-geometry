module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealCharacters
public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Data.EReal.Operations
import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Restricting real characters to a central subgroup in a finite tower
-/

public section

open Function

namespace ComplexGeometry

private theorem transfer_restrict_central {G A : Type*} [Group G] [CommGroup A]
    {H : Subgroup G} [H.FiniteIndex] (ψ : H →* A) (x : H)
    (hx : x.val ∈ Subgroup.center G) :
    ψ.transfer x.val = (ψ x) ^ H.index := by
  have key : ∀ (k : ℕ) (g : G), g⁻¹ * x.val ^ k * g ∈ H →
      g⁻¹ * x.val ^ k * g = x.val ^ k := by
    intro k g _
    have hcomm : Commute (x.val ^ k) g :=
      (show Commute x.val g from (Subgroup.mem_center_iff.mp hx g).symm).pow_left k
    rw [mul_assoc, hcomm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [MonoidHom.transfer_eq_pow ψ x.val key, ← map_pow]
  congr 1

theorem range_characterPullback_of_central_finiteIndex
    {G H F : Type*} [Group G] [Group H] [Group F] (i : H →* G) (j : F →* H)
    (hi : Injective i) (hf : i.range.FiniteIndex)
    (hc : ∀ x, i (j x) ∈ Subgroup.center G) :
    LinearMap.range (characterPullback (i.comp j)) =
      LinearMap.range (characterPullback j) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨φ, rfl⟩
    exact ⟨characterPullback i φ, rfl⟩
  · rintro _ ⟨χ, rfl⟩
    let e := MonoidHom.ofInjective hi
    let ψ : i.range →* Multiplicative ℝ :=
      (characterPullback e.symm.toMonoidHom χ).toMultiplicative
    let τ : Additive G →+ ℝ := ψ.transfer.toAdditive
    let φ : Additive G →+ ℝ :=
      { toFun := fun g ↦ τ g / i.range.index
        map_zero' := by simp
        map_add' := by intro a b; simp [add_div] }
    have hindex : (i.range.index : ℝ) ≠ 0 := by exact_mod_cast i.range.index_ne_zero
    refine ⟨φ, ?_⟩
    ext x
    have h := transfer_restrict_central ψ (e (j x)) (hc x)
    have hτ : τ (Additive.ofMul (i (j x))) =
        (i.range.index : ℝ) * χ (Additive.ofMul (j x)) := by
      have hh := congrArg Multiplicative.toAdd h
      change τ (Additive.ofMul (i (j x))) =
        i.range.index • χ (Additive.ofMul (e.symm (e (j x)))) at hh
      simpa only [e.symm_apply_apply, nsmul_eq_mul] using hh
    change τ (Additive.ofMul (i (j x))) / i.range.index =
      χ (Additive.ofMul (j x))
    rw [hτ, mul_comm, mul_div_cancel_right₀ _ hindex]

end ComplexGeometry
