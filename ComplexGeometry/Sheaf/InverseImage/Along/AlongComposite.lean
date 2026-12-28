module

public import ComplexGeometry.Sheaf.InverseImage.Along.ConnectingAlong
public import ANNS.ChapterII.CechBaseFunctor

/-!
# Restriction to a composite map via successive inverse images
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X Y Z : TopCat.{0}} (i : Y ⟶ X) (k : Z ⟶ Y)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

def through (F : AbSheaf X) :
    (BaseMap.inv i).obj F ⟶ (BaseMap.push k).obj ((BaseMap.inv (k ≫ i)).obj F) :=
  BaseMap.adjoint i (G := (BaseMap.push k).obj ((BaseMap.inv (k ≫ i)).obj F))
    (BaseMap.unit (k ≫ i) F)

theorem through_naturality {F G : AbSheaf X} (a : F ⟶ G) :
    (BaseMap.inv i).map a ≫ through i k G =
      through i k F ≫ (BaseMap.push k).map ((BaseMap.inv (k ≫ i)).map a) := by
  exact (BaseMap.adjoint_square i (G := (BaseMap.push k).obj ((BaseMap.inv (k ≫ i)).obj F))
    (G' := (BaseMap.push k).obj ((BaseMap.inv (k ≫ i)).obj G))
    (BaseMap.unit (k ≫ i) F)
    (BaseMap.unit (k ≫ i) G) a ((BaseMap.push k).map ((BaseMap.inv (k ≫ i)).map a))
    (by
      have hn := (BaseMap.adj (k ≫ i)).unit.naturality a
      simp only [Functor.id_map, Functor.comp_map] at hn
      have hm : (BaseMap.push (k ≫ i)).map ((BaseMap.inv (k ≫ i)).map a) =
          (BaseMap.push i).map ((BaseMap.push k).map ((BaseMap.inv (k ≫ i)).map a)) := by
        ext U s
        rfl
      rw [hm] at hn
      exact hn)).symm

theorem sec_through (F : AbSheaf X) {D : Opens X}
    (h : ⊤ ≤ BaseMap.pre i D) (s : S F.obj D) :
    BaseMap.sec k (through i k F) ⊤ (along i F h s) =
      along (k ≫ i) F (BaseMap.mono k h) s := by
  change BaseMap.sec k (through i k F) ⊤
      (res _ h (BaseMap.sec i (BaseMap.unit i F) D s)) = _
  rw [BaseMap.sec_res]
  have hs := BaseMap.sec_unit i (G := (BaseMap.push k).obj ((BaseMap.inv (k ≫ i)).obj F))
    (BaseMap.unit (k ≫ i) F) D s
  change BaseMap.sec (k ≫ i) (BaseMap.unit (k ≫ i) F) D s =
    BaseMap.sec k (through i k F) (BaseMap.pre i D)
      (BaseMap.sec i (BaseMap.unit i F) D s) at hs
  rw [← hs]
  rfl

theorem through_square {F : AbSheaf X} {G : AbSheaf Y} {H : AbSheaf Z}
    (a : F ⟶ (BaseMap.push i).obj G) (b : G ⟶ (BaseMap.push k).obj H) :
    BaseMap.adjoint i a ≫ b = through i k F ≫ (BaseMap.push k).map
      (BaseMap.adjoint (k ≫ i) (BaseMap.compose i a k b)) := by
  apply ((BaseMap.adj i).homEquiv F ((BaseMap.push k).obj H)).injective
  have ha : BaseMap.unit i F ≫ (BaseMap.push i).map (BaseMap.adjoint i a) = a :=
    ((BaseMap.adj i).homEquiv F G).apply_symm_apply a
  have ht : BaseMap.unit i F ≫ (BaseMap.push i).map (through i k F) =
      BaseMap.unit (k ≫ i) F :=
    ((BaseMap.adj i).homEquiv F _).apply_symm_apply _
  have hc : BaseMap.unit (k ≫ i) F ≫ (BaseMap.push (k ≫ i)).map
      (BaseMap.adjoint (k ≫ i) (BaseMap.compose i a k b)) =
      BaseMap.compose i a k b :=
    ((BaseMap.adj (k ≫ i)).homEquiv F H).apply_symm_apply _
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  rw [ha, ht]
  exact hc.symm

end DirectImage

end ComplexGeometry
