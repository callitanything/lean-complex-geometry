module

import ComplexGeometry.Sheaf.InverseImage.Along.LocalAlongExtension
import ComplexGeometry.Sheaf.InverseImage.Along.LocalAlongExt
public import ANNS.ChapterII.CechBaseSections
import ANNS.ChapterII.CechBaseExt

/-!
# A local isomorphism on a neighborhood induces one on the inverse image
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

variable {X Z : TopCat.{0}} (i : Z ⟶ X) {D : Opens X}
  {F G : AbSheaf X} (h : ⊤ ≤ BaseMap.pre i D)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

set_option backward.isDefEq.respectTransparency false

variable (a : ∀ (V : Opens X), V ≤ D → S F.obj V ≃+ S G.obj V)
  (ha : ∀ (U V : Opens X) (e : U ≤ V) (v : V ≤ D) (s : S F.obj V),
    a U (e.trans v) (res _ e s) = res _ e (a V v s))

include h ha in
theorem exists_local_along_iso :
    ∃ f : (BaseMap.inv i).obj F ≅ (BaseMap.inv i).obj G,
      ∀ (V : Opens X) (v : V ≤ D) (s : S F.obj V),
        f.hom.hom.app (op (BaseMap.pre i V)) (BaseMap.sec i (BaseMap.unit i F) V s) =
          BaseMap.sec i (BaseMap.unit i G) V (a V v s) := by
  let A (V : Opens X) (v : V ≤ D) : S F.obj V →+ S ((BaseMap.inv i).obj G).obj (BaseMap.pre i V) :=
    (BaseMap.sec i (BaseMap.unit i G) V).comp (a V v).toAddMonoidHom
  have hA : ∀ (U V : Opens X) (e : U ≤ V) (v : V ≤ D) (s : S F.obj V),
      A U (e.trans v) (res _ e s) = res _ (BaseMap.mono i e) (A V v s) := by
    intro U V e v s
    change BaseMap.sec i (BaseMap.unit i G) U (a U (e.trans v) (res _ e s)) =
      res _ (BaseMap.mono i e) (BaseMap.sec i (BaseMap.unit i G) V (a V v s))
    rw [ha U V e v s]
    exact BaseMap.sec_res i (BaseMap.unit i G) e (a V v s)
  let B (V : Opens X) (v : V ≤ D) : S G.obj V →+ S ((BaseMap.inv i).obj F).obj (BaseMap.pre i V) :=
    (BaseMap.sec i (BaseMap.unit i F) V).comp (a V v).symm.toAddMonoidHom
  have hB : ∀ (U V : Opens X) (e : U ≤ V) (v : V ≤ D) (s : S G.obj V),
      B U (e.trans v) (res _ e s) = res _ (BaseMap.mono i e) (B V v s) := by
    intro U V e v s
    change BaseMap.sec i (BaseMap.unit i F) U ((a U (e.trans v)).symm (res _ e s)) =
      res _ (BaseMap.mono i e) (BaseMap.sec i (BaseMap.unit i F) V ((a V v).symm s))
    rw [← BaseMap.sec_res i (BaseMap.unit i F) e ((a V v).symm s)]
    congr 1
    apply (a U (e.trans v)).injective
    rw [(a U (e.trans v)).apply_symm_apply]
    change res G.obj e s = a U (e.trans v) (res F.obj e ((a V v).symm s))
    rw [ha U V e v ((a V v).symm s), (a V v).apply_symm_apply]
  obtain ⟨f, hf⟩ := exists_local_along_map i h A hA
  obtain ⟨g, hg⟩ := exists_local_along_map i h B hB
  have hfg : f ≫ g = 𝟙 _ := by
    apply local_along_ext i h
    intro V v s
    change g.hom.app (op (BaseMap.pre i V))
      (f.hom.app (op (BaseMap.pre i V)) (BaseMap.sec i (BaseMap.unit i F) V s)) = _
    rw [hf V v s]
    change g.hom.app (op (BaseMap.pre i V))
      (BaseMap.sec i (BaseMap.unit i G) V (a V v s)) = _
    rw [hg V v (a V v s)]
    simp [B]
  have hgf : g ≫ f = 𝟙 _ := by
    apply local_along_ext i h
    intro V v s
    change f.hom.app (op (BaseMap.pre i V))
      (g.hom.app (op (BaseMap.pre i V)) (BaseMap.sec i (BaseMap.unit i G) V s)) = _
    rw [hg V v s]
    change f.hom.app (op (BaseMap.pre i V))
      (BaseMap.sec i (BaseMap.unit i F) V ((a V v).symm s)) = _
    rw [hf V v ((a V v).symm s)]
    simp [A]
  refine ⟨⟨f, g, hfg, hgf⟩, ?_⟩
  intro V v s
  exact hf V v s

end DirectImage

end ComplexGeometry
