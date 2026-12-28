module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Computing products of sheaves of modules

Compatible linear equivalences on opens give a product in sheaves of
modules, with the prescribed components as the categorical projections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ComplexGeometry

variable {X : TopCat.{0}} {R : TopCat.Sheaf RingCat.{0} X}
  {M : SheafOfModules.{0} R} {ι : Type} {N : ι → SheafOfModules.{0} R}
  (e : ∀ U, M.val.obj U ≃ₗ[R.obj.obj U] ((i : ι) → (N i).val.obj U))

/-- Projection from the specified decomposition on sections. -/
def modulesProductπ
    (h : ∀ ⦃U V⦄ (f : U ⟶ V) (s : M.val.obj U) i,
      e V (M.val.map f s) i = (N i).val.map f (e U s i)) (i : ι) : M ⟶ N i where
  val :=
    { app := fun U ↦ ModuleCat.ofHom ((LinearMap.proj i).comp (e U).toLinearMap)
      naturality := by
        intro U V f
        ext s
        change e V (M.val.map f s) i = (N i).val.map f (e U s i)
        exact h f s i
    }

variable (h : ∀ ⦃U V⦄ (f : U ⟶ V) (s : M.val.obj U) i,
  e V (M.val.map f s) i = (N i).val.map f (e U s i))

/-- The projections from these local decompositions exhibit a product. -/
def modulesProductIsLimit :
    IsLimit (Fan.mk (f := N) M (modulesProductπ e h)) := by
  refine Fan.IsLimit.mk _ (fun s ↦ ?_) ?_ ?_
  · refine ⟨{ app := fun U ↦ ModuleCat.ofHom ((e U).symm.toLinearMap.comp (LinearMap.pi fun i ↦ ((s.proj i).val.app U).hom))
              naturality := ?_ }⟩
    intro U V f
    ext a
    apply (e V).injective
    funext i
    change e V ((e V).symm (fun j ↦ (s.proj j).val.app V (s.pt.val.map f a))) i =
      e V (M.val.map f ((e U).symm (fun j ↦ (s.proj j).val.app U a))) i
    rw [h]
    simp only [LinearEquiv.apply_symm_apply]
    have hn := ConcreteCategory.congr_hom ((s.proj i).val.naturality f) a
    change (s.proj i).val.app V (s.pt.val.map f a) =
      (N i).val.map f ((s.proj i).val.app U a) at hn
    exact hn
  · intro s i
    ext U a
    simp [modulesProductπ]
  · intro s t ht
    ext U a
    apply (e U).injective
    funext i
    have he := congrArg (fun k ↦ k.val.app U) (ht i)
    simpa [modulesProductπ] using ConcreteCategory.congr_hom he a

/-- Comparison with the categorical product. -/
def modulesProductIso : M ≅ ∏ᶜ N :=
  (modulesProductIsLimit e h).conePointUniqueUpToIso (limit.isLimit _)

theorem modulesProductIso_hom_π_app (U) (s : M.val.obj U) (i : ι) :
    ((modulesProductIso e h).hom ≫ Pi.π N i).val.app U s = e U s i := by
  simp [modulesProductIso, modulesProductπ]

end ComplexGeometry
