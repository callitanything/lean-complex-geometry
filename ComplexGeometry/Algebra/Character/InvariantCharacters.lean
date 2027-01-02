module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealCharacters
import ComplexGeometry.Algebra.Character.TransferExtension
public import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Real characters of groups with a finite-index subgroup
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

variable {H G : Type*} [Group H] [Group G] (i : H →* G)

/-- Characters of a subgroup which agree on elements conjugate in the
ambient group. The injection need not have normal image. -/
def invariantCharacters : Submodule ℝ (RealCharacters H) where
  carrier := {χ | ∀ (x y : H) (g : G), g⁻¹ * i x * g = i y →
    χ (Additive.ofMul x) = χ (Additive.ofMul y)}
  add_mem' := by
    intro a b ha hb x y g he
    simp only [AddMonoidHom.add_apply, ha x y g he, hb x y g he]
  zero_mem' := fun _ _ _ _ ↦ rfl
  smul_mem' := by
    intro c a ha x y g he
    simp only [AddMonoidHom.smul_apply, ha x y g he]

theorem characterPullback_mem_invariantCharacters (φ : RealCharacters G) :
    characterPullback i φ ∈ invariantCharacters i := by
  intro x y g h
  change φ (Additive.ofMul (i x)) = φ (Additive.ofMul (i y))
  rw [← h]
  simp [add_assoc, add_comm]

theorem range_characterPullback (hi : Injective i) (hf : i.range.FiniteIndex) :
    LinearMap.range (characterPullback i) = invariantCharacters i := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨χ, rfl⟩
    exact characterPullback_mem_invariantCharacters i χ
  intro χ hχ
  let e := MonoidHom.ofInjective hi
  let ψ := characterPullback e.symm.toMonoidHom χ
  have he (x : i.range) : i (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  obtain ⟨φ, hφ⟩ := exists_extension_of_invariant_character ψ (by
    intro x y g h
    exact hχ (e.symm x) (e.symm y) g (by rw [he, he, h]))
  refine ⟨φ, ?_⟩
  apply AddMonoidHom.ext
  intro x
  have h := hφ (e x.toMul)
  change φ (Additive.ofMul (i x.toMul)) = χ (Additive.ofMul (e.symm (e x.toMul))) at h
  rw [e.symm_apply_apply] at h
  exact h

/-- Restriction identifies all real characters with the invariant subspace. -/
def invariantCharactersEquiv (hi : Injective i) (hf : i.range.FiniteIndex) :
    RealCharacters G ≃ₗ[ℝ] invariantCharacters i :=
  (LinearEquiv.ofInjective (characterPullback i)
    (characterPullback_injective_of_finiteIndex i hf)).trans
      (LinearEquiv.ofEq _ _ (range_characterPullback i hi hf))

end ComplexGeometry
