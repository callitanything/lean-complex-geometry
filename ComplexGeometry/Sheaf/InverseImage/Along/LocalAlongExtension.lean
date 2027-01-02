module

public import ANNS.ChapterII.CechBaseSections
import ANNS.ChapterII.CechBaseDerived

/-!
# Extending a map defined on the opens of a neighborhood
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

/-- A morphism out of the inverse image can be specified on neighborhoods
contained in any single open set containing the image. -/
theorem exists_local_along_map
    (a : ∀ (V : Opens X), V ≤ D → S F.obj V →+ S G.obj (BaseMap.pre i V))
    (ha : ∀ (U V : Opens X) (e : U ≤ V) (v : V ≤ D) (s : S F.obj V),
      a U (e.trans v) (res _ e s) = res _ (BaseMap.mono i e) (a V v s)) :
    ∃ f : ((BaseMap.inv i).obj F ⟶ G), ∀ (V : Opens X) (v : V ≤ D) (s : S F.obj V),
      f.hom.app (op (BaseMap.pre i V)) (BaseMap.sec i (BaseMap.unit i F) V s) = a V v s := by
  let k (W : Opens X) : BaseMap.pre i W ≤ BaseMap.pre i (W ⊓ D) := by
    intro z hz
    exact ⟨hz, h trivial⟩
  let A : F ⟶ (BaseMap.push i).obj G := {
    hom := {
      app := fun W ↦ AddCommGrpCat.ofHom ((res _ (k W.unop)).comp
        ((a (W.unop ⊓ D) inf_le_right).comp (res _ inf_le_left)))
      naturality := by
        intro W V q
        ext t
        change res _ (k V.unop) (a (V.unop ⊓ D) inf_le_right
          (res _ inf_le_left (res _ (leOfHom q.unop) t))) =
          res _ (BaseMap.mono i (leOfHom q.unop)) (res _ (k W.unop)
            (a (W.unop ⊓ D) inf_le_right (res _ inf_le_left t)))
        have er : V.unop ⊓ D ≤ W.unop ⊓ D := inf_le_inf_right D (leOfHom q.unop)
        have hr : res _ inf_le_left (res _ (leOfHom q.unop) t) =
            res _ er (res _ inf_le_left t) := by
          rw [res_res, res_res]
        rw [hr, ha (V.unop ⊓ D) (W.unop ⊓ D) er inf_le_right, res_res, res_res]
    }
  }
  refine ⟨BaseMap.adjoint i A, ?_⟩
  intro V v s
  rw [← BaseMap.sec_unit i A V s]
  change res _ (k V) (a (V ⊓ D) inf_le_right (res _ inf_le_left s)) = a V v s
  rw [ha (V ⊓ D) V inf_le_left v, res_res, res_id]

end DirectImage

end ComplexGeometry
