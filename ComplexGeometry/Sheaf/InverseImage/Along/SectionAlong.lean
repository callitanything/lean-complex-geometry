module

public import ANNS.ChapterII.CechBaseDerived

/-!
# Restriction of local sections along a map
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

variable {X Z : TopCat.{0}} {F G : AbSheaf X} (i : Z ⟶ X)
  {D V : Opens X}

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

/-- Restrict a section to a map whose image lies in its domain. -/
def along (F : AbSheaf X) (h : ⊤ ≤ BaseMap.pre i D) :
    S F.obj D →+ S ((BaseMap.inv i).obj F).obj ⊤ :=
  (res _ h).comp (BaseMap.sec i (BaseMap.unit i F) D)

theorem along_top (x : S F.obj ⊤) :
    along i F (D := ⊤) le_rfl x = BaseMap.sec i (BaseMap.unit i F) ⊤ x := by
  change res _ le_rfl (BaseMap.sec i (BaseMap.unit i F) ⊤ x) = _
  exact res_id _ _

theorem along_res (h : ⊤ ≤ BaseMap.pre i V) (e : V ≤ D) (x : S F.obj D) :
    along i F h (res F.obj e x) = along i F (h.trans (BaseMap.mono i e)) x := by
  change res _ h (BaseMap.sec i (BaseMap.unit i F) V (res F.obj e x)) =
    res _ (h.trans (BaseMap.mono i e)) (BaseMap.sec i (BaseMap.unit i F) D x)
  have hs := BaseMap.sec_res i (BaseMap.unit i F) e x
  exact (congrArg (res _ h) hs).trans (res_res _ h (BaseMap.mono i e) _)

theorem along_map (h : ⊤ ≤ BaseMap.pre i D) (a : F ⟶ G) (x : S F.obj D) :
    along i G h (a.hom.app (op D) x) =
      ((BaseMap.inv i).map a).hom.app (op ⊤) (along i F h x) := by
  change res _ h (BaseMap.sec i (BaseMap.unit i G) D (a.hom.app (op D) x)) =
    ((BaseMap.inv i).map a).hom.app (op ⊤) (res _ h (BaseMap.sec i (BaseMap.unit i F) D x))
  have hs := BaseMap.sec_square i (BaseMap.unit i F) (BaseMap.unit i G) a ((BaseMap.inv i).map a)
    ((BaseMap.adj i).unit.naturality a) D x
  have hn := ConcreteCategory.congr_hom (((BaseMap.inv i).map a).hom.naturality (homOfLE h).op)
    (BaseMap.sec i (BaseMap.unit i F) D x)
  exact (congrArg (res _ h) hs).trans hn.symm

end DirectImage

end ComplexGeometry
