module

public import ComplexGeometry.Sheaf.Canonical.CanonicalPower
public import Mathlib.CategoryTheory.Sites.Limits

/-!
# Computing products of canonical power sheaves on opens

The product in the sheaf category is represented on each open by the ordinary
product of the section spaces, with componentwise restriction.
-/

@[expose] public noncomputable section

open TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {ι : Type} (d : ι → ℤ)

/-- A family of sections, one per index, with the given degrees. -/
def canonicalPowerFamily : TopCat.Presheaf (ModuleCat.{u} ℂ) (TopCat.of M) where
  obj U := ModuleCat.of ℂ ((i : ι) → canonicalPower E ↥(unop U) (d i))
  map h := ModuleCat.ofHom (LinearMap.pi fun i ↦
    (canonicalPowerRestrict h.unop.le (d i)).comp (LinearMap.proj i))
  map_id := by
    intro U
    ext s i x
    rfl
  map_comp := by
    intro U V W f g
    ext s i x
    rfl

/-- The projection to one degree. -/
def canonicalPowerFamilyπ (i : ι) :
    canonicalPowerFamily E M d ⟶ canonicalPowerPresheaf E M (d i) where
  app U := ModuleCat.ofHom (LinearMap.proj i)
  naturality := by
    intro U V h
    ext s
    rfl

/-- The explicit family is a product of presheaves. -/
def canonicalPowerFamilyIsLimit :
    IsLimit (Fan.mk (f := fun i ↦ canonicalPowerPresheaf E M (d i))
      (canonicalPowerFamily E M d) (canonicalPowerFamilyπ E M d)) := by
  refine Fan.IsLimit.mk _ (fun s ↦ ?_) ?_ ?_
  · refine { app := fun U ↦ ModuleCat.ofHom (LinearMap.pi fun i ↦ ((s.proj i).app U).hom)
             naturality := ?_ }
    intro U V h
    ext a
    funext i
    apply Subtype.ext
    funext x
    exact congrFun (congrArg Subtype.val (ConcreteCategory.congr_hom ((s.proj i).naturality h) a)) x
  · intro s i
    ext U a
    rfl
  · intro s t ht
    ext U a
    funext i
    apply Subtype.ext
    funext x
    have he := congrArg (fun k ↦ k.app U) (ht i)
    exact congrFun (congrArg Subtype.val (ConcreteCategory.congr_hom he a)) x

/-- Comparison with the underlying presheaf of the categorical product of sheaves. -/
def canonicalPowerFamilyIso : canonicalPowerFamily E M d ≅
    (∏ᶜ fun i ↦ canonicalPowerSheaf E M (d i)).obj :=
  (canonicalPowerFamilyIsLimit E M d).conePointUniqueUpToIso
      (limit.isLimit (Discrete.functor fun i ↦ canonicalPowerPresheaf E M (d i))) ≪≫
    (asIso (piComparison
      (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{u} ℂ))
      (fun i ↦ canonicalPowerSheaf E M (d i)))).symm

theorem canonicalPowerFamilyIso_hom_π (i : ι) :
    (canonicalPowerFamilyIso E M d).hom ≫
      (Pi.π (fun j ↦ canonicalPowerSheaf E M (d j)) i).hom = canonicalPowerFamilyπ E M d i := by
  change (canonicalPowerFamilyIso E M d).hom ≫
    (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{u} ℂ)).map
      (Pi.π (fun j ↦ canonicalPowerSheaf E M (d j)) i) = _
  rw [← piComparison_comp_π]
  change (((canonicalPowerFamilyIsLimit E M d).conePointUniqueUpToIso
    (limit.isLimit (Discrete.functor fun i ↦ (canonicalPowerSheaf E M (d i)).obj))).hom ≫
      (asIso (piComparison
        (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{u} ℂ))
        (fun i ↦ canonicalPowerSheaf E M (d i)))).inv) ≫ _ ≫ _ = _
  erw [Category.assoc, Iso.inv_hom_id_assoc]
  exact IsLimit.conePointUniqueUpToIso_hom_comp (canonicalPowerFamilyIsLimit E M d)
    (limit.isLimit (Discrete.functor fun i ↦ (canonicalPowerSheaf E M (d i)).obj)) (Discrete.mk i)

end ComplexGeometry
