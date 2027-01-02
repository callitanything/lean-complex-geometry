module

public import ComplexGeometry.Sheaf.InverseImage.Along.LocalScalarAlong
import ComplexGeometry.Sheaf.InverseImage.Along.LocalAlongExt
public import ComplexGeometry.Sheaf.InverseImage.Along.SectionAlong

/-!
# Local scalars commute with maps of modules
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

variable {X : Type} [TopologicalSpace X]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X)
  {D : Opens X} (h : ⊤ ≤ BaseMap.pre i D) (r : Coeff R D)
  (M : SheafOfModules.{0} R)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

set_option backward.isDefEq.respectTransparency false in
theorem localScalarAlong_along (s : Sec M D) :
    (localScalarAlong i h r M).hom.app (op ⊤) (along i (under M) h s) =
      along i (under M) h (r • s) := by
  have hn := ConcreteCategory.congr_hom
    ((localScalarAlong i h r M).hom.naturality (homOfLE h).op)
    (BaseMap.sec i (BaseMap.unit i (under M)) D s)
  change (localScalarAlong i h r M).hom.app (op ⊤)
      (res _ h (BaseMap.sec i (BaseMap.unit i (under M)) D s)) =
    res _ h ((localScalarAlong i h r M).hom.app (op (BaseMap.pre i D))
      (BaseMap.sec i (BaseMap.unit i (under M)) D s)) at hn
  change (localScalarAlong i h r M).hom.app (op ⊤)
      (res _ h (BaseMap.sec i (BaseMap.unit i (under M)) D s)) =
    res _ h (BaseMap.sec i (BaseMap.unit i (under M)) D (r • s))
  rw [hn, localScalarAlong_apply i h r M D le_rfl]
  simp

variable {M} {N : SheafOfModules.{0} R}

set_option backward.isDefEq.respectTransparency false in
theorem localScalarAlong_natural (u : M ⟶ N) :
    ((BaseMap.inv i).map ((SheafOfModules.toSheaf R).map u)) ≫ localScalarAlong i h r N =
      localScalarAlong i h r M ≫ (BaseMap.inv i).map ((SheafOfModules.toSheaf R).map u) := by
  apply local_along_ext i h
  intro V v s
  let u' := (SheafOfModules.toSheaf R).map u
  have hs := BaseMap.sec_square i (BaseMap.unit i (under M)) (BaseMap.unit i (under N))
    u' ((BaseMap.inv i).map u') ((BaseMap.adj i).unit.naturality u') V s
  change (localScalarAlong i h r N).hom.app (op (BaseMap.pre i V))
      (((BaseMap.inv i).map u').hom.app (op (BaseMap.pre i V))
        (BaseMap.sec i (BaseMap.unit i (under M)) V s)) =
    ((BaseMap.inv i).map u').hom.app (op (BaseMap.pre i V))
      ((localScalarAlong i h r M).hom.app (op (BaseMap.pre i V))
        (BaseMap.sec i (BaseMap.unit i (under M)) V s))
  rw [← hs, localScalarAlong_apply i h r N V v, localScalarAlong_apply i h r M V v, ← BaseMap.sec_square i
    (BaseMap.unit i (under M)) (BaseMap.unit i (under N)) u' ((BaseMap.inv i).map u')
    ((BaseMap.adj i).unit.naturality u')]
  congr 1
  let t : Sec M V := s
  change ρ R v r • (u.val.app (op V) t : Sec N V) = u.val.app (op V) (ρ R v r • t)
  exact ((u.val.app (op V)).hom.map_smul (ρ R v r) t).symm

end DirectImage

end ComplexGeometry
