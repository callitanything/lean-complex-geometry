module

public import ComplexGeometry.Sheaf.DirectImage.ExactDirectImage

/-!
# Normalization of the direct image comparison

In degree zero the exact adjunction must send a global section to
the same section, evaluated on the inverse image of the whole target.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ComplexGeometry

variable {X Y : TopCat.{0}} (p : X ⟶ Y)
  [PreservesFiniteColimits (TopCat.Sheaf.pushforward AddCommGrpCat.{0} p)]

theorem exactDirectImageEquiv_zero (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    (x : Sheaf.H.{0} F 0) :
    Sheaf.H.equiv₀ ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} p).obj F)
        isTerminalTop (exactDirectImageEquiv p F 0 x) =
      Sheaf.H.equiv₀ F isTerminalTop x := by
  let : PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat p) := preservesFiniteLimits_pullback p
  let : (TopCat.Sheaf.pullback AddCommGrpCat p).Additive := Functor.additive_of_preserves_binary_products _
  let : (TopCat.Sheaf.pushforward AddCommGrpCat p).Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨f, rfl⟩ := (CategoryTheory.Abelian.Ext.mk₀_bijective _ _).surjective x
  simp only [Sheaf.H.equiv₀, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply]
  simp only [exactDirectImageEquiv, AddEquiv.trans_apply]
  change AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat isTerminalTop).homEquiv _ _
        (CategoryTheory.Abelian.Ext.addEquiv₀
          ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p).extEquiv
            ((CategoryTheory.Abelian.Ext.mk₀ ((pullbackConstantSheafIso p).app (AddCommGrpCat.of (ULift ℤ))).hom).comp
              (CategoryTheory.Abelian.Ext.mk₀ f) (zero_add 0))))) =
    AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat isTerminalTop).homEquiv _ _
        (CategoryTheory.Abelian.Ext.addEquiv₀ (CategoryTheory.Abelian.Ext.mk₀ f)))
  rw [CategoryTheory.Abelian.Ext.mk₀_comp_mk₀, Adjunction.extEquiv_mk₀]
  simp only [← CategoryTheory.Abelian.Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]
  congr 1
  change (((constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat isTerminalTop).comp
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p)).homEquiv _ _)
      (((pullbackConstantSheafIso p).app (AddCommGrpCat.of (ULift ℤ))).hom ≫ f) =
    (constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat isTerminalTop).homEquiv _ _ f
  rw [Adjunction.homEquiv_naturality_right]
  rw [show ((constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat isTerminalTop).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p)).homEquiv _ _
        (((pullbackConstantSheafIso p).app (AddCommGrpCat.of (ULift ℤ))).hom) = _ from
      Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _]
  rw [Adjunction.homEquiv_unit]
  rfl

end ComplexGeometry
