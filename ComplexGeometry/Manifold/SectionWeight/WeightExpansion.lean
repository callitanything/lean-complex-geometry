module

public import ComplexGeometry.Algebra.Character.CharacterExpansion
public import ComplexGeometry.Manifold.SectionWeight.WeightDescent
import ComplexGeometry.Manifold.Canonical.Section.PowerModule
import ComplexGeometry.Manifold.Canonical.Section.PowerOperations

/-!
# Decomposition of holomorphic functions into character spaces

Taking the coefficients of the function `g ↦ f (A g x)` is pointwise and
commutes with restriction along an equivariant map. In particular, the group
does not have to act transitively on the whole domain.
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E X G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [Group G] [Finite G] {A : G → X → X} {χ : G →* ℂˣ}

/-- Expand into weights numbered from zero up to the order of the group minus one. -/
def weightExpansion (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (ha₁ : ∀ x, A 1 x = x)
    (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hχ : Injective χ) :
    canonicalPower E X 0 ≃ₗ[ℂ]
      ((i : Fin (Nat.card G)) → weightFunctions E A χ (i.val : ℤ)) where
  toFun f i := ⟨fun x ↦ characterExpansion hχ (fun g ↦ f.val (A g x)) i, by
    classical
    let := Fintype.ofFinite G
    apply mem_weightFunctions_iff.mpr
    constructor
    · simp only [characterExpansion_apply, finsum_eq_sum_of_fintype]
      apply ContMDiff.mul contMDiff_const
      apply ContMDiff.sum
      intro g hg
      exact contMDiff_const.mul ((mem_canonicalPower_zero_iff.mp f.property).comp (ha g))
    · intro g x
      simpa only [← ham, zpow_natCast] using
        (characterExpansion_mul_right hχ (fun h ↦ f.val (A h x)) g i)
  ⟩
  invFun u := ⟨fun x ↦ ∑ i, (u i).val x, by
    apply mem_canonicalPower_zero_iff.mpr
    apply ContMDiff.sum
    intro i hi
    exact (mem_weightFunctions_iff.mp (u i).property).1
  ⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext x
    have h := characterExpansion_symm_apply hχ
      (characterExpansion hχ (fun g ↦ f.val (A g x))) 1
    simpa only [LinearEquiv.symm_apply_apply, map_one, Units.val_one, one_pow, mul_one, ha₁] using h.symm
  right_inv := by
    intro u
    funext i
    apply Subtype.ext
    funext x
    have he : (fun g ↦ ∑ j, (u j).val (A g x)) =
        (characterExpansion hχ).symm (fun j ↦ (u j).val x) := by
      funext g
      rw [characterExpansion_symm_apply]
      apply Finset.sum_congr rfl
      intro j hj
      simpa only [zpow_natCast, mul_comm] using (mem_weightFunctions_iff.mp (u j).property).2 g x
    change characterExpansion hχ (fun g ↦ ∑ j, (u j).val (A g x)) i = (u i).val x
    rw [he, LinearEquiv.apply_symm_apply]
  map_add' := by
    intro f g
    funext i
    apply Subtype.ext
    funext x
    exact congrFun (map_add (characterExpansion hχ)
      (fun a ↦ f.val (A a x)) (fun a ↦ g.val (A a x))) i
  map_smul' := by
    intro c f
    funext i
    apply Subtype.ext
    funext x
    exact congrFun (map_smul (characterExpansion hχ) c (fun a ↦ f.val (A a x))) i

variable (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (ha₁ : ∀ x, A 1 x = x)
  (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hχ : Injective χ)

theorem weightExpansion_apply (f : canonicalPower E X 0) (i : Fin (Nat.card G)) (x : X) :
    (weightExpansion ha ha₁ ham hχ f i).val x =
      characterExpansion hχ (fun g ↦ f.val (A g x)) i := by
  rfl

theorem weightExpansion_symm_apply
    (u : (i : Fin (Nat.card G)) → weightFunctions E A χ (i.val : ℤ)) (x : X) :
    ((weightExpansion ha ha₁ ham hχ).symm u).val x = ∑ i, (u i).val x := by
  rfl

/-- Multiplication by an invariant function commutes with each projection. -/
theorem weightExpansion_mul (f v : canonicalPower E X 0)
    (hv : ∀ g x, v.val (A g x) = v.val x) (i : Fin (Nat.card G)) (x : X) :
    (weightExpansion ha ha₁ ham hχ
      ⟨v.val * f.val, by simpa using mul_mem_canonicalPower v.property f.property⟩ i).val x =
      v.val x * (weightExpansion ha ha₁ ham hχ f i).val x := by
  classical
  let := Fintype.ofFinite G
  simp only [weightExpansion_apply, characterExpansion_apply, finsum_eq_sum_of_fintype,
    Pi.mul_apply, hv]
  simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

end ComplexGeometry
