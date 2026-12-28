module

public import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# Sheaf cohomology for an exact direct image

Inverse image preserves constant sheaves. Apply the exact adjunction
on Ext and retain naturality in the coefficient sheaf.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ComplexGeometry

variable {X Y : TopCat.{0}} (p : X ⟶ Y)

/-- Inverse image of abelian sheaves is left exact. -/
theorem preservesFiniteLimits_pullback :
    PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{0} p) := by
  change PreservesFiniteLimits ((Opens.map p).sheafPullback _ _ _)
  let : RepresentablyFlat (Opens.map p) := inferInstance
  let : ReflectsLimits (forget AddCommGrpCat) := reflectsLimits_of_reflectsIsomorphisms
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map p) AddCommGrpCat _ _

/-- The comparison induced by the two adjunctions with global sections. -/
def pullbackConstantSheafIso :
    constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0} ⋙
        TopCat.Sheaf.pullback AddCommGrpCat.{0} p ≅
      constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} := by
  exact Adjunction.leftAdjointUniq
    ((constantSheafAdj _ _ isTerminalTop).comp (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p))
    (constantSheafAdj _ _ isTerminalTop)

variable [PreservesFiniteColimits (TopCat.Sheaf.pushforward AddCommGrpCat.{0} p)]

/-- Compare with cohomology on the target when direct image is exact. -/
def exactDirectImageEquiv (F : TopCat.Sheaf AddCommGrpCat.{0} X) (q : ℕ) :
    Sheaf.H.{0} F q ≃+
      Sheaf.H.{0} ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} p).obj F) q := by
  let : PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat p) := preservesFiniteLimits_pullback p
  let : (TopCat.Sheaf.pullback AddCommGrpCat p).Additive := Functor.additive_of_preserves_binary_products _
  let : (TopCat.Sheaf.pushforward AddCommGrpCat p).Additive := Functor.additive_of_preserves_binary_products _
  let i := (pullbackConstantSheafIso p).app (AddCommGrpCat.of (ULift ℤ))
  let e : Sheaf.H.{0} F q ≃+ CategoryTheory.Abelian.Ext
      ((TopCat.Sheaf.pullback AddCommGrpCat p).obj
        ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ)))) F q :=
    { toFun := fun z ↦ (CategoryTheory.Abelian.Ext.mk₀ i.hom).comp z (zero_add q)
      invFun := fun z ↦ (CategoryTheory.Abelian.Ext.mk₀ i.inv).comp z (zero_add q)
      left_inv := by
        intro z
        dsimp
        rw [CategoryTheory.Abelian.Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, CategoryTheory.Abelian.Ext.mk₀_id_comp]
      right_inv := by
        intro z
        dsimp
        rw [CategoryTheory.Abelian.Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, CategoryTheory.Abelian.Ext.mk₀_id_comp]
      map_add' := by intro z w; simp }
  exact e.trans (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p).extEquiv

theorem exactDirectImageEquiv_naturality {F G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (f : F ⟶ G) (q : ℕ) (x : Sheaf.H.{0} F q) :
    exactDirectImageEquiv p G q (Sheaf.H.map f q x) =
      Sheaf.H.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} p).map f) q
        (exactDirectImageEquiv p F q x) := by
  let : PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat p) := preservesFiniteLimits_pullback p
  let : (TopCat.Sheaf.pullback AddCommGrpCat p).Additive := Functor.additive_of_preserves_binary_products _
  let : (TopCat.Sheaf.pushforward AddCommGrpCat p).Additive := Functor.additive_of_preserves_binary_products _
  simp only [exactDirectImageEquiv, AddEquiv.trans_apply, Sheaf.H.map_apply]
  change (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p).extEquiv
      ((CategoryTheory.Abelian.Ext.mk₀ ((pullbackConstantSheafIso p).app (AddCommGrpCat.of (ULift ℤ))).hom).comp
        (x.comp (CategoryTheory.Abelian.Ext.mk₀ f) (add_zero q)) (zero_add q)) =
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p).extEquiv
      ((CategoryTheory.Abelian.Ext.mk₀ ((pullbackConstantSheafIso p).app (AddCommGrpCat.of (ULift ℤ))).hom).comp x (zero_add q))).comp
      (CategoryTheory.Abelian.Ext.mk₀ ((TopCat.Sheaf.pushforward AddCommGrpCat p).map f)) (add_zero q)
  rw [← CategoryTheory.Abelian.Ext.comp_assoc_of_third_deg_zero,
    Adjunction.extEquiv_naturality_right₀]

end ComplexGeometry
