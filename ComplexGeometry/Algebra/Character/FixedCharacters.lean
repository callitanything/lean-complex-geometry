module

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import ComplexGeometry.Algebra.Character.CharacterRank

/-!
# Invariant characters of a finitely generated abelian group
-/

public section

namespace ComplexGeometry

/-- If the only fixed point of an endomorphism is zero, its only
invariant real character is zero. -/
theorem realCharacter_eq_zero_of_no_fixed_point {A : Type*} [AddCommGroup A]
    [Module.Finite ℤ A] (T : A →+ A) (hT : ∀ a : A, T a = a → a = 0)
    (χ : A →+ ℝ) (h : ∀ a, χ (T a) = χ a) : χ = 0 := by
  classical
  let S : A →+ A := T - AddMonoidHom.id A
  have hSinj : Function.Injective S := by
    intro x y he
    have hz : S (x - y) = 0 := by rw [map_sub, he, sub_self]
    change T (x - y) - (x - y) = 0 at hz
    exact sub_eq_zero.mp (hT (x - y) (sub_eq_zero.mp hz))
  let q : (A →+ ℝ) →ₗ[ℝ] (A →+ ℝ) :=
    { toFun := fun φ ↦ φ.comp S
      map_add' := by intro x y; ext a; rfl
      map_smul' := by intro r x; ext a; rfl }
  have hqsurj : Function.Surjective q := by
    intro φ
    obtain ⟨ψ, hψ⟩ := (Module.Baer.of_isDivisibleBy ℝ).extension_property_addMonoidHom S hSinj φ
    exact ⟨ψ, hψ⟩
  let : FiniteDimensional ℝ (TensorProduct ℤ ℝ A) := inferInstance
  let : FiniteDimensional ℝ (A →+ ℝ) :=
    FiniteDimensional.of_injective (realCharacterDual A).toLinearMap (realCharacterDual A).injective
  have hqinj : Function.Injective q := (LinearMap.injective_iff_surjective (f := q)).mpr hqsurj
  apply hqinj
  ext a
  change χ (T a - a) = 0
  rw [map_sub, h, sub_self]

end ComplexGeometry
