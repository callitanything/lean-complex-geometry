module

public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.GeomSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Expansion in powers of a faithful finite character

A finite group with an injective character in the complex units admits a
Fourier expansion indexed by powers of that character. No generator is chosen.
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

variable {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ)

/-- The coefficient of the `i`th power of the character. -/
def characterCoefficients : (G → ℂ) →ₗ[ℂ] (Fin (Nat.card G) → ℂ) where
  toFun f i := (Nat.card G : ℂ)⁻¹ * ∑ᶠ g : G, ((χ g : ℂ) ^ i.val)⁻¹ * f g
  map_add' := by
    classical
    let := Fintype.ofFinite G
    intro f g
    ext i
    simp [finsum_eq_sum_of_fintype, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    classical
    let := Fintype.ofFinite G
    intro c f
    ext i
    simp [finsum_eq_sum_of_fintype, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

variable {χ} (hχ : Injective χ)

private theorem character_power_orthogonal [DecidableEq G] (hχ : Injective χ) (a g : G) :
    (∑ i : Fin (Nat.card G), ((χ a : ℂ) ^ i.val)⁻¹ * (χ g : ℂ) ^ i.val) =
      if a = g then (Nat.card G : ℂ) else 0 := by
  classical
  by_cases h : a = g
  · subst g
    simp [Units.ne_zero]
  · have hne : (χ g : ℂ) / (χ a : ℂ) ≠ 1 := by
      intro he
      have he' : (χ g : ℂ) = (χ a : ℂ) := (div_eq_one_iff_eq (Units.ne_zero _)).mp he
      exact h (hχ (Units.ext he')).symm
    have hp (x : G) : (χ x : ℂ) ^ Nat.card G = 1 := by
      have hx := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (congrArg χ (pow_card_eq_one' (x := x)))
      simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using hx
    have hp' : ((χ g : ℂ) / (χ a : ℂ)) ^ Nat.card G = 1 := by
      simp [div_pow, hp]
    simp only [h, ↓reduceIte]
    conv_lhs =>
      arg 2
      intro i
      rw [show ((χ a : ℂ) ^ i.val)⁻¹ * (χ g : ℂ) ^ i.val =
        ((χ g : ℂ) / (χ a : ℂ)) ^ i.val by simp [div_eq_mul_inv, mul_pow, mul_comm]]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hne, hp']
    simp

include hχ in
theorem sum_characterCoefficients_mul (f : G → ℂ) (g : G) :
    (∑ i : Fin (Nat.card G), characterCoefficients χ f i * (χ g : ℂ) ^ i.val) = f g := by
  classical
  let := Fintype.ofFinite G
  have hn : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos.ne' : Nat.card G ≠ 0)
  calc
    _ = (Nat.card G : ℂ)⁻¹ * ∑ a : G,
        (∑ i : Fin (Nat.card G), ((χ a : ℂ) ^ i.val)⁻¹ * (χ g : ℂ) ^ i.val) * f a := by
          simp only [characterCoefficients, LinearMap.coe_mk, AddHom.coe_mk,
            finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (Nat.card G : ℂ)⁻¹ * ((Nat.card G : ℂ) * f g) := by
          simp [character_power_orthogonal hχ]
    _ = f g := by field_simp

include hχ in
theorem characterCoefficients_bijective : Bijective (characterCoefficients χ) := by
  classical
  let := Fintype.ofFinite G
  have hi : Injective (characterCoefficients χ) := by
    intro f k h
    funext g
    rw [← sum_characterCoefficients_mul hχ f g, ← sum_characterCoefficients_mul hχ k g, h]
  refine ⟨hi, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi
  simp [Nat.card_eq_fintype_card]

/-- Fourier coefficients, with inverse given by summation against powers of `χ`. -/
def characterExpansion (hχ : Injective χ) : (G → ℂ) ≃ₗ[ℂ] (Fin (Nat.card G) → ℂ) :=
  LinearEquiv.ofBijective _ (characterCoefficients_bijective hχ)

theorem characterExpansion_apply (f : G → ℂ) (i : Fin (Nat.card G)) :
    characterExpansion hχ f i =
      (Nat.card G : ℂ)⁻¹ * ∑ᶠ g : G, ((χ g : ℂ) ^ i.val)⁻¹ * f g := by
  rfl

theorem characterExpansion_symm_apply (c : Fin (Nat.card G) → ℂ) (g : G) :
    (characterExpansion hχ).symm c g =
      ∑ i : Fin (Nat.card G), c i * (χ g : ℂ) ^ i.val := by
  have h := sum_characterCoefficients_mul hχ ((characterExpansion hχ).symm c) g
  simpa [characterExpansion] using h.symm

theorem characterExpansion_mul_right (f : G → ℂ) (g : G) (i : Fin (Nat.card G)) :
    characterExpansion hχ (fun a ↦ f (a * g)) i =
      (χ g : ℂ) ^ i.val * characterExpansion hχ f i := by
  have hf (a : G) : f (a * g) = ∑ j : Fin (Nat.card G),
      ((χ g : ℂ) ^ j.val * characterExpansion hχ f j) * (χ a : ℂ) ^ j.val := by
    conv_lhs => rw [← (characterExpansion hχ).symm_apply_apply f]
    rw [characterExpansion_symm_apply]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Units.val_mul, mul_pow]
    ring
  have he : characterExpansion hχ (fun a ↦ f (a * g)) =
      fun j ↦ (χ g : ℂ) ^ j.val * characterExpansion hχ f j := by
    apply (characterExpansion hχ).symm.injective
    funext a
    rw [LinearEquiv.symm_apply_apply, characterExpansion_symm_apply]
    exact hf a
  exact congrFun he i

include hχ in
/-- Identify the image with the full group of roots of the corresponding order. -/
theorem range_character_eq_rootsOfUnity : χ.range = rootsOfUnity (Nat.card G) ℂ := by
  let : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hsub : χ.range ≤ rootsOfUnity (Nat.card G) ℂ := by
    rintro u ⟨g, rfl⟩
    apply (mem_rootsOfUnity _ _).2
    simpa only [map_pow, map_one] using congrArg χ (pow_card_eq_one' (x := g))
  have hc : Nat.card χ.range = Nat.card (rootsOfUnity (Nat.card G) ℂ) := by
    rw [Complex.card_rootsOfUnity]
    exact Nat.card_congr (Equiv.ofInjective χ hχ) |>.symm
  have hs : Surjective (Subgroup.inclusion hsub) :=
    ((Nat.bijective_iff_injective_and_card _).2 ⟨Subgroup.inclusion_injective hsub, hc⟩).2
  apply le_antisymm hsub
  intro u hu
  obtain ⟨v, hv⟩ := hs ⟨u, hu⟩
  have hv' : (v : ℂˣ) = u := congrArg Subtype.val hv
  rw [← hv']
  exact v.property

end ComplexGeometry
