module

public import ComplexGeometry.Sheaf.Canonical.PowerModule
public import ComplexGeometry.Manifold.Function.PowerDecomposition
import ComplexGeometry.Manifold.Canonical.Section.PowerOperations

/-!
# Decomposition linear over the holomorphic structure sheaf

The source on each open is the value of the pushforward of the unit module,
with scalars acting through the projection. The underlying maps are the
previous decomposition on degree-zero sections and its inverse.
-/

@[expose] public noncomputable section

open Function CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  {π : X → Y} {G : Type*} [Group G] [Finite G]
  {A : G → X → X} {χ : G →* ℂˣ} {w : X → ℂ}

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
  (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
  (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
  (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
  (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
  (ha₁ : ∀ x, A 1 x = x) (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)

/-- The equivalence of modules on one open of the base. -/
def powerDirectImageEquivOn (U : Opens Y) :
    (holomorphicDirectImage hπ.contMDiff).val.obj (op U) ≃ₗ[
      (holomorphicStructureSheaf E Y).obj.obj (op U)]
      ((i : Fin (Nat.card G)) → (canonicalPowerModule E Y (-(i.val : ℤ))).val.obj (op U)) where
  toFun u := powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U
    ((canonicalPowerZeroEquiv E (openPreimage hπ U)).symm u)
  invFun s := canonicalPowerZeroEquiv E (openPreimage hπ U)
    ((powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U).symm s)
  left_inv := by
    intro u
    change HolomorphicFunction E (openPreimage hπ U) at u
    simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    rfl
  right_inv := by
    intro s
    change (i : Fin (Nat.card G)) → canonicalPower E U (-(i.val : ℤ)) at s
    simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    rfl
  map_add' := by
    intro u v
    change HolomorphicFunction E (openPreimage hπ U) at u v
    change (powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U)
      ((canonicalPowerZeroEquiv E (openPreimage hπ U)).symm (u + v)) = _
    rw [map_add, map_add]
    rfl
  map_smul' := by
    intro g u
    change HolomorphicFunction E U at g
    change HolomorphicFunction E (openPreimage hπ U) at u
    let D := powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U
    apply D.symm.injective
    apply Subtype.ext
    funext x
    have hmul : (g • D ((canonicalPowerZeroEquiv E (openPreimage hπ U)).symm u)) =
        (fun i ↦ ⟨((canonicalPowerZeroEquiv E U).symm g).val *
          (D ((canonicalPowerZeroEquiv E (openPreimage hπ U)).symm u) i).val, by
          simpa using mul_mem_canonicalPower ((canonicalPowerZeroEquiv E U).symm g).property
            (D ((canonicalPowerZeroEquiv E (openPreimage hπ U)).symm u) i).property⟩) := by
      funext i
      apply Subtype.ext
      rfl
    erw [hmul]
    have he := powerDecompositionOn_symm_mul hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj
      ((canonicalPowerZeroEquiv E U).symm g) (D ((canonicalPowerZeroEquiv E (openPreimage hπ U)).symm u)) x
    erw [LinearEquiv.symm_apply_apply, he]
    erw [D.symm_apply_apply]
    exact holomorphicDirectImage_smul_apply hπ.contMDiff U g u x

theorem powerDirectImageEquivOn_apply (U : Opens Y) (u : HolomorphicFunction E (openPreimage hπ U))
    (i : Fin (Nat.card G)) :
    powerDirectImageEquivOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U u i =
      powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U
        ((canonicalPowerZeroEquiv E (openPreimage hπ U)).symm u) i := by
  rfl

theorem powerDirectImageEquivOn_symm_apply (U : Opens Y)
    (s : (i : Fin (Nat.card G)) → canonicalPower E U (-(i.val : ℤ))) (x : openPreimage hπ U) :
    (show HolomorphicFunction E (openPreimage hπ U) from
      (powerDirectImageEquivOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U).symm s) x =
      ((powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U).symm s).val x := by
  rfl

theorem powerDirectImageEquivOn_naturality {U V : (Opens (TopCat.of Y))ᵒᵖ} (f : U ⟶ V)
    (u : (holomorphicDirectImage hπ.contMDiff).val.obj U) (i : Fin (Nat.card G)) :
    powerDirectImageEquivOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (unop V)
        ((holomorphicDirectImage hπ.contMDiff).val.map f u) i =
      (canonicalPowerModule E Y (-(i.val : ℤ))).val.map f
        (powerDirectImageEquivOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (unop U) u i) := by
  exact powerDecompositionOn_restrict hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj f.unop.le
    ((canonicalPowerZeroEquiv E (openPreimage hπ (unop U))).symm u) i

end ComplexGeometry
