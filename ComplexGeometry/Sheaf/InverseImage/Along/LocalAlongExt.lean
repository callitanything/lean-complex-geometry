module

public import ANNS.ChapterII.CechBaseSections
import ANNS.ChapterII.CechBaseExt

/-!
# Testing maps from the inverse image on a neighborhood
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

variable {X Z : TopCat.{0}} (i : Z ⟶ X) {D : Opens X}
  {F : AbSheaf X} {G : AbSheaf Z}
  (h : ⊤ ≤ BaseMap.pre i D)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

include h

theorem local_along_ext {f g : ((BaseMap.inv i).obj F ⟶ G)}
    (he : ∀ (V : Opens X) (_ : V ≤ D) (s : S F.obj V),
      f.hom.app (op (BaseMap.pre i V)) (BaseMap.sec i (BaseMap.unit i F) V s) =
      g.hom.app (op (BaseMap.pre i V)) (BaseMap.sec i (BaseMap.unit i F) V s)) :
    f = g := by
  apply ((BaseMap.adj i).homEquiv F G).injective
  ext W s
  change BaseMap.sec i ((BaseMap.adj i).homEquiv F G f) W.unop s =
    BaseMap.sec i ((BaseMap.adj i).homEquiv F G g) W.unop s
  let V : Opens X := W.unop ⊓ D
  have hp : BaseMap.pre i V = BaseMap.pre i W.unop := by
    apply le_antisymm (BaseMap.mono i inf_le_left)
    intro z hz
    exact ⟨hz, h trivial⟩
  have hv := he V inf_le_right (res F.obj inf_le_left s)
  have hf := BaseMap.sec_unit i ((BaseMap.adj i).homEquiv F G f) V
    (res F.obj inf_le_left s)
  have hg := BaseMap.sec_unit i ((BaseMap.adj i).homEquiv F G g) V
    (res F.obj inf_le_left s)
  simp only [Equiv.symm_apply_apply] at hf hg
  have hs : BaseMap.sec i ((BaseMap.adj i).homEquiv F G f) V (res F.obj inf_le_left s) =
      BaseMap.sec i ((BaseMap.adj i).homEquiv F G g) V (res F.obj inf_le_left s) := by
    exact hf.trans (hv.trans hg.symm)
  rw [BaseMap.sec_res, BaseMap.sec_res] at hs
  have hs' := congrArg (res G.obj hp.ge) hs
  simpa only [res_res, res_id] using hs'

end DirectImage

end ComplexGeometry
