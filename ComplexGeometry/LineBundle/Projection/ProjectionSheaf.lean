module

public import ComplexGeometry.LineBundle.Projection.ProjectionModule
public import ComplexGeometry.Sheaf.Module.ModuleProduct
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Direct image of a line pulled back to a cover with a volume character

The isomorphism is over the structure sheaf on the base and its
projections are the twisted coefficients on each open.
-/

@[expose] public noncomputable section

open Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  {π : X → Y} {G ι : Type*} [Group G] [Finite G]
  {A : G → X → X} {χ : G →* ℂˣ} {w : X → ℂ}
  (L : LineCocycle E Y ι)

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
  (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
  (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
  (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
  (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
  (ha₁ : ∀ x, A 1 x = x) (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- Direct image of a pulled-back line as a finite direct sum of twists. -/
def twistedDirectImageIso :
    (holomorphicPushforward hπ.contMDiff).obj (L.pullback hπ.contMDiff).moduleSheaf ≅
      ⨁ (fun i : Fin (Nat.card G) ↦ (L.twist (-(i.val : ℤ))).moduleSheaf) :=
  modulesProductIso
    (N := (fun i : Fin (Nat.card G) ↦ (L.twist (-(i.val : ℤ))).moduleSheaf))
    (fun U ↦ L.twistedDirectImageEquivOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (unop U))
    (fun ⦃_ _⦄ f u i ↦ L.twistedDirectImageEquivOn_naturality hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj f u i) ≪≫
    (biproduct.isoProduct _).symm

theorem twistedDirectImageIso_hom_π_app (U : Opens Y)
    (u : (L.pullback hπ.contMDiff).sectionsOn (openPreimage hπ U))
    (i : Fin (Nat.card G)) :
    ((L.twistedDirectImageIso hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj).hom ≫
      biproduct.π (fun i : Fin (Nat.card G) ↦ (L.twist (-(i.val : ℤ))).moduleSheaf) i).val.app (op U) u =
      L.twistedDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U u i := by
  simp only [twistedDirectImageIso, Iso.trans_hom, Iso.symm_hom,
    biproduct.isoProduct_inv, Category.assoc, biproduct.lift_π]
  exact modulesProductIso_hom_π_app
    (M := (holomorphicPushforward hπ.contMDiff).obj (L.pullback hπ.contMDiff).moduleSheaf)
    (N := fun i : Fin (Nat.card G) ↦ (L.twist (-(i.val : ℤ))).moduleSheaf)
    (fun U ↦ L.twistedDirectImageEquivOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (unop U))
    (fun ⦃_ _⦄ f u i ↦ L.twistedDirectImageEquivOn_naturality hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj f u i)
    (op U) u i

end ComplexGeometry.LineCocycle
