module

public import ANNS.ChapterII.RankDescentTensorSection

/-!
# Maps out of a tensor product of modules on a ringed space

Bilinear maps of sections that commute with restriction are the maps out of
the sheafified tensor product. A map of additive sheaves is determined by its
values on products of sections.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry
open scoped TensorProduct
open ANNS.ChapterII.Ringed ANNS.ChapterII.Ringed.RankDescent ANNS.ChapterII.Ringed.Descent
open ANNS.ChapterII.Ringed.Descent.Frame

namespace ComplexGeometry.RingedTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : RingedSpace.{0}} {M N P : Modules.Mod X}

/-- Bilinear maps on sections, compatible with restriction. -/
structure Bilinear (M N P : Modules.Mod X) where
  map (U : Opens X) : sec M U →ₗ[R X U] sec N U →ₗ[R X U] sec P U
  natural {U V : Opens X} (h : V ≤ U) (a : sec M U) (b : sec N U) :
    resM h (map U a b) = map V (resM h a) (resM h b)

/-- The map on the presheaf of tensor products. -/
def Bilinear.presheafMap (β : Bilinear M N P) :
    (Modules.underlying X).obj M ⊗ (Modules.underlying X).obj N ⟶ (Modules.underlying X).obj P where
  app U := ModuleCat.ofHom (TensorProduct.lift (β.map (unop U)))
  naturality := by
    intro U V i
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    exact (β.natural i.unop.le a b).symm

/-- The map out of the tensor product. -/
def Bilinear.lift (β : Bilinear M N P) : (Modules.tensor N).obj M ⟶ P :=
  ((Twist.adj X).homEquiv _ _).symm β.presheafMap

theorem Bilinear.lift_pure (β : Bilinear M N P) {U : Opens X} (a : sec M U) (b : sec N U) :
    β.lift.val.app (op U) (pureTensor a b) = β.map U a b := by
  have h := ((Twist.adj X).homEquiv _ _).apply_symm_apply β.presheafMap
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun k ↦ k.app (op U) (a ⊗ₜ[R X U] b)) h

/-- Maps of additive sheaves out of the product agree if they agree on
products of sections. -/
theorem additive_ext {Q : TopCat.Sheaf AddCommGrpCat.{0} X.carrier}
    {f g : (SheafOfModules.toSheaf _).obj ((Modules.tensor N).obj M) ⟶ Q}
    (h : ∀ (U : Opens X) (a : sec M U) (b : sec N U),
      f.hom.app (op U) (pureTensor a b) = g.hom.app (op U) (pureTensor a b)) : f = g := by
  let T := (Modules.underlying X).obj M ⊗ (Modules.underlying X).obj N
  let J := Opens.grothendieckTopology X.carrier
  let η := CategoryTheory.toSheafify J T.presheaf
  have hη : η ≫ f.hom = η ≫ g.hom := by
    ext U z
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact h (unop U) a b
    | add y z hy hz =>
      refine (map_add ((η ≫ f.hom).app U).hom y z).trans ?_
      refine Eq.trans ?_ (map_add ((η ≫ g.hom).app U).hom y z).symm
      exact congrArg₂ (· + ·) hy hz
  apply Sheaf.hom_ext
  exact CategoryTheory.sheafify_hom_ext J _ _ Q.property hη

end ComplexGeometry.RingedTensor
