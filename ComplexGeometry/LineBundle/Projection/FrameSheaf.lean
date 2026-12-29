module

public import ComplexGeometry.LineBundle.Projection.FrameModule
public import ComplexGeometry.Sheaf.Module.ModuleProduct
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# A finite direct sum over the structure sheaf from a frame character
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory CategoryTheory.Limits Opposite

variable {E G ι : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [Group G] {A : G → X → X} {χ : G →* ℂˣ} {π : X → Y}
  {L : LineCocycle E Y ι} (hπ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ π)
  (v : (L.pullback hπ.contMDiff).sections) (hv : ∀ x, v.val x ≠ 0)
  (hover : ∀ g, π ∘ A g = π) (hχ : ∀ g x, v.val (A g x) = (χ g : ℂ) * v.val x)
variable (hs : Surjective π) (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
variable [Finite G] (ha : ∀ g, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (A g)) (ha₁ : ∀ x, A 1 x = x)
  (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- Direct image of the trivial line as a finite direct sum of inverse powers. -/
def frameDirectImageIso :
    (holomorphicPushforward hπ.contMDiff).obj (trivial E X).moduleSheaf ≅
      ⨁ (fun i : Fin (Nat.card G) ↦ (L.power (-(i.val : ℤ))).moduleSheaf) :=
  modulesProductIso
    (N := (fun i : Fin (Nat.card G) ↦ (L.power (-(i.val : ℤ))).moduleSheaf))
    (fun U ↦ frameDirectImageEquivOn hπ v hv hover hχ hs ht ha ha₁ ham hinj (unop U))
    (fun ⦃_ _⦄ f u i ↦ frameDirectImageEquivOn_naturality hπ v hv hover hχ hs ht ha ha₁ ham hinj f u i) ≪≫
    (biproduct.isoProduct _).symm

theorem frameDirectImageIso_hom_π_app (U : Opens Y)
    (u : (trivial E X).sectionsOn (openPreimage hπ U))
    (i : Fin (Nat.card G)) :
    ((frameDirectImageIso hπ v hv hover hχ hs ht ha ha₁ ham hinj).hom ≫
      biproduct.π (fun i : Fin (Nat.card G) ↦ (L.power (-(i.val : ℤ))).moduleSheaf) i).val.app (op U) u =
      frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U u i := by
  simp only [frameDirectImageIso, Iso.trans_hom, Iso.symm_hom,
    biproduct.isoProduct_inv, Category.assoc, biproduct.lift_π]
  exact modulesProductIso_hom_π_app
    (M := (holomorphicPushforward hπ.contMDiff).obj (trivial E X).moduleSheaf)
    (N := fun i : Fin (Nat.card G) ↦ (L.power (-(i.val : ℤ))).moduleSheaf)
    (fun U ↦ frameDirectImageEquivOn hπ v hv hover hχ hs ht ha ha₁ ham hinj (unop U))
    (fun ⦃_ _⦄ f u i ↦ frameDirectImageEquivOn_naturality hπ v hv hover hχ hs ht ha ha₁ ham hinj f u i)
    (op U) u i

end ComplexGeometry.LineCocycle
