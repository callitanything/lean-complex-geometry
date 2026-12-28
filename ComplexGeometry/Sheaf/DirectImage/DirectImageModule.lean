module

public import ComplexGeometry.AnalyticSet.Component.ComponentDecomposition
public import ComplexGeometry.Sheaf.DirectImage.DirectImageEquiv
public import ComplexGeometry.Sheaf.Module.ModuleProduct
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Splitting the direct image of the structure sheaf

For a finite group with a faithful character on a volume form, the
pushforward of the unit module is a finite biproduct of canonical powers
on the base. The projection to degree `-i` is the coefficient of weight
`i`. For a canonical root cover choose a component before restricting.
-/

@[expose] public noncomputable section

open Function CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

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

/-- The finite direct sum decomposition over the holomorphic structure sheaf. -/
def powerDirectImageModuleIso :
    holomorphicDirectImage hπ.contMDiff ≅
      ⨁ fun i : Fin (Nat.card G) ↦ canonicalPowerModule E Y (-(i.val : ℤ)) :=
  modulesProductIso
    (N := fun i : Fin (Nat.card G) ↦ canonicalPowerModule E Y (-(i.val : ℤ)))
    (fun U ↦ powerDirectImageEquivOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (unop U))
    (fun ⦃_ _⦄ f u i ↦ powerDirectImageEquivOn_naturality hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj f u i) ≪≫
    (biproduct.isoProduct _).symm

theorem powerDirectImageModuleIso_hom_π_app (U : Opens Y) (i : Fin (Nat.card G))
    (u : HolomorphicFunction E (openPreimage hπ U)) :
    ((powerDirectImageModuleIso hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj).hom ≫
      biproduct.π (fun j : Fin (Nat.card G) ↦ canonicalPowerModule E Y (-(j.val : ℤ))) i
      ).val.app (op U) u =
      powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U
        ((canonicalPowerZeroEquiv E (openPreimage hπ U)).symm u) i := by
  simp only [powerDirectImageModuleIso, Iso.trans_hom, Iso.symm_hom,
    biproduct.isoProduct_inv, Category.assoc, biproduct.lift_π]
  exact modulesProductIso_hom_π_app
    (M := holomorphicDirectImage hπ.contMDiff)
    (N := fun i : Fin (Nat.card G) ↦ canonicalPowerModule E Y (-(i.val : ℤ)))
    (fun U ↦ powerDirectImageEquivOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (unop U))
    (fun ⦃_ _⦄ f u i ↦ powerDirectImageEquivOn_naturality hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj f u i)
    (op U) u i

namespace CanonicalRoot

variable [T2Space Y] [ConnectedSpace Y] {n : ℕ}
  {s : canonicalPower E Y n} {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- The degree is the order of the stabilizer of the chosen component. -/
def componentDirectImageModuleIso :
    holomorphicDirectImage (isLocalDiffeomorph_componentBase a).contMDiff ≅
      ⨁ fun i : Fin (Nat.card (componentGroup a)) ↦ canonicalPowerModule E Y (-(i.val : ℤ)) :=
  powerDirectImageModuleIso (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a)

theorem componentDirectImageModuleIso_hom_π_app (U : Opens Y)
    (i : Fin (Nat.card (componentGroup a))) (u : HolomorphicFunction E (componentPreimage a U)) :
    ((componentDirectImageModuleIso a).hom ≫
      biproduct.π (fun j : Fin (Nat.card (componentGroup a)) ↦ canonicalPowerModule E Y (-(j.val : ℤ))) i
      ).val.app (op U) u = componentDecompositionOn a U
        ((canonicalPowerZeroEquiv E (componentPreimage a U)).symm u) i := by
  exact powerDirectImageModuleIso_hom_π_app (isLocalDiffeomorph_componentBase a)
    (surjective_componentBase a) (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a) U i u


end CanonicalRoot


end ComplexGeometry
