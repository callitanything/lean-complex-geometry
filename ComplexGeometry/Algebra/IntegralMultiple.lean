module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Clearing denominators of a rational character on a finitely generated group
-/

public section

open Function Set

namespace ComplexGeometry

theorem exists_integral_multiple_of_character {G : Type*} [AddCommGroup G] [Module ℤ G]
    [Module.Finite ℤ G] (f : G →+ ℚ) :
    ∃ (n : ℕ) (_ : 0 < n) (g : G →+ ℤ), ∀ x, (g x : ℚ) = (n : ℚ) * f x := by
  classical
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := ℤ) (M := G)
  let ι : ℤ →ₗ[ℤ] ℚ := Algebra.linearMap ℤ ℚ
  obtain ⟨b, hb⟩ := IsLocalizedModule.exist_integer_multiples_of_finite
    (Submonoid.pos ℤ) ι (fun i : Fin k ↦ f (v i))
  let F : G →ₗ[ℤ] ℚ := {
    toFun := fun x ↦ b.val • f x
    map_add' := by intro x y; simp only [map_add, smul_add]
    map_smul' := by
      intro r x
      change b.val • f ((inferInstance : Module ℤ G).smul r x) = r • (b.val • f x)
      rw [int_smul_eq_zsmul, map_zsmul, smul_comm] }
  have hF : F.range ≤ ι.range := by
    have hspan : Submodule.span ℤ (Set.range v) ≤ ι.range.comap F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change F (v i) ∈ ι.range
      exact hb i
    rw [hv] at hspan
    rintro y ⟨x, rfl⟩
    exact hspan (Submodule.mem_top : x ∈ ⊤)
  have hvalue (x : G) : ∃ z : ℤ, (z : ℚ) = (b.val : ℚ) * f x := by
    obtain ⟨z, hz⟩ := hF ⟨x, rfl⟩
    refine ⟨z, ?_⟩
    simpa [ι, F, Int.cast_smul_eq_zsmul] using hz
  choose g hg using hvalue
  let g' : G →+ ℤ := {
    toFun := g
    map_zero' := by
      apply Int.cast_injective (α := ℚ)
      simp only [hg, map_zero, mul_zero, Int.cast_zero]
    map_add' := by
      intro x y
      apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_add, hg, map_add, mul_add] }
  refine ⟨b.val.toNat, ?_, g', ?_⟩
  · have hbn : (b.val.toNat : ℤ) = b.val := Int.toNat_of_nonneg b.property.le
    have : (0 : ℤ) < (b.val.toNat : ℤ) := hbn ▸ b.property
    exact_mod_cast this
  · intro x
    have hb' : (b.val.toNat : ℤ) = b.val := Int.toNat_of_nonneg b.property.le
    have hc : (b.val.toNat : ℚ) = (b.val : ℚ) := by exact_mod_cast hb'
    change (g x : ℚ) = (b.val.toNat : ℚ) * f x
    rw [hc]
    exact hg x

end ComplexGeometry
