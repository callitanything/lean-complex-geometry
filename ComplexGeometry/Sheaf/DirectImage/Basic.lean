module

public import ComplexGeometry.Sheaf.Canonical.PowerFamily
public import ComplexGeometry.AnalyticSet.Component.ComponentDecomposition
public import Mathlib.Topology.Sheaves.Functors

/-!
# Direct image of holomorphic functions under a finite cover

A faithful character on an equivariant volume form determines a decomposition
of the direct image as a finite product of sheaves of complex vector spaces.
The projections are computed on arbitrary opens. The component of a canonical
root cover provides all of the input data.
-/

@[expose] public noncomputable section

open Function TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type u}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  {π : X → Y}

/-- Direct image of the degree zero sheaf. -/
abbrev functionDirectImage (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) :
    TopCat.Sheaf (ModuleCat.{u} ℂ) (TopCat.of Y) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{u} ℂ)
    (TopCat.ofHom ⟨π, hπ.contMDiff.continuous⟩)).obj (canonicalPowerSheaf E X 0)

variable {ι : Type} {d : ι → ℤ}

/-- Assemble compatible linear equivalences on the opens into a sheaf isomorphism. -/
def functionDirectImageIso (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    (e : ∀ U : Opens Y, canonicalPower E (openPreimage hπ U) 0 ≃ₗ[ℂ]
      ((i : ι) → canonicalPower E U (d i)))
    (h : ∀ {U V : Opens Y} (hVU : V ≤ U) u i,
      e V (canonicalPowerRestrict (openPreimage_mono hπ hVU) 0 u) i =
        canonicalPowerRestrict hVU (d i) (e U u i)) :
    functionDirectImage hπ ≅ ∏ᶜ fun i ↦ canonicalPowerSheaf E Y (d i) :=
  (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{u} ℂ)).preimageIso
    ((NatIso.ofComponents (F := (functionDirectImage hπ).obj) (G := canonicalPowerFamily E Y d)
      (fun U ↦ (e (unop U)).toModuleIso) (by
        intro U V f
        ext u
        funext i
        exact h f.unop.le u i
      )) ≪≫ canonicalPowerFamilyIso E Y d)

theorem functionDirectImageIso_hom_π_app (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    (e : ∀ U : Opens Y, canonicalPower E (openPreimage hπ U) 0 ≃ₗ[ℂ]
      ((i : ι) → canonicalPower E U (d i)))
    (h : ∀ {U V : Opens Y} (hVU : V ≤ U) u i,
      e V (canonicalPowerRestrict (openPreimage_mono hπ hVU) 0 u) i =
        canonicalPowerRestrict hVU (d i) (e U u i))
    (U : Opens Y) (i : ι) (u : canonicalPower E (openPreimage hπ U) 0) :
    (((functionDirectImageIso hπ e h).hom ≫
      Pi.π (fun j ↦ canonicalPowerSheaf E Y (d j)) i).hom.app (op U)) u = e U u i := by
  change (((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{u} ℂ)).map
    ((functionDirectImageIso hπ e h).hom ≫
      Pi.π (fun j ↦ canonicalPowerSheaf E Y (d j)) i)).app (op U)) u = _
  simp only [Functor.map_comp, functionDirectImageIso, Functor.preimageIso_hom,
    Functor.map_preimage, Iso.trans_hom, Category.assoc]
  simp only [NatTrans.comp_app]
  have hp := congrArg (fun k ↦ k.app (op U)) (canonicalPowerFamilyIso_hom_π E Y d i)
  have hp' := ConcreteCategory.congr_hom hp (e U u)
  exact hp'

variable {G : Type*} [Group G] [Finite G] {A : G → X → X} {χ : G →* ℂˣ} {w : X → ℂ}

/-- Decomposition from a faithful finite character on a volume form. -/
def powerDirectImageIso (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
    (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
    (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
    (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
    (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
    (ha₁ : ∀ x, A 1 x = x) (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ) :
    functionDirectImage hπ ≅
      ∏ᶜ fun i : Fin (Nat.card G) ↦ canonicalPowerSheaf E Y (-(i.val : ℤ)) :=
  functionDirectImageIso (d := fun i : Fin (Nat.card G) ↦ -(i.val : ℤ)) hπ
    (powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj)
    (fun h u i ↦ powerDecompositionOn_restrict hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj h u i)

namespace CanonicalRoot

variable [T2Space Y] [ConnectedSpace Y] {n : ℕ}
  {s : canonicalPower E Y n} {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- The direct image for the component containing `a`, with all hypotheses discharged. -/
def componentDirectImageIso :
    functionDirectImage (isLocalDiffeomorph_componentBase a) ≅
      ∏ᶜ fun i : Fin (Nat.card (componentGroup a)) ↦ canonicalPowerSheaf E Y (-(i.val : ℤ)) :=
  functionDirectImageIso (d := fun i : Fin (Nat.card (componentGroup a)) ↦ -(i.val : ℤ))
    (isLocalDiffeomorph_componentBase a) (componentDecompositionOn a)
    (fun h u i ↦ componentDecompositionOn_restrict a h u i)

theorem componentDirectImageIso_hom_π_app (U : Opens Y) (i : Fin (Nat.card (componentGroup a)))
    (u : canonicalPower E (componentPreimage a U) 0) :
    (((componentDirectImageIso a).hom ≫
      Pi.π (fun j : Fin (Nat.card (componentGroup a)) ↦ canonicalPowerSheaf E Y (-(j.val : ℤ))) i
      ).hom.app (op U)) u = componentDecompositionOn a U u i := by
  exact functionDirectImageIso_hom_π_app (isLocalDiffeomorph_componentBase a)
    (componentDecompositionOn a)
    (fun h u i ↦ componentDecompositionOn_restrict a h u i) U i u

end CanonicalRoot

end ComplexGeometry
