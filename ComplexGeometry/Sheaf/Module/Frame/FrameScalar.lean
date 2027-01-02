module

import ComplexGeometry.Sheaf.Module.Frame.FrameAlong
import ComplexGeometry.Sheaf.InverseImage.Along.LocalAlongExt
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Sheaf.InverseImage.Along.LocalScalarAlong
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Reading a morphism from its value on a local frame
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open scoped ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

open DirectImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X) {D : Opens X}
  (h : ⊤ ≤ BaseMap.pre i D)
  {M : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {s : onOpen M D} (hs : IsFrame M s)
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (u : M ⟶ N) (g : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ N)
  (r : HolomorphicFunction E D)
  (he : u.val.app (op D) s = g.val.app (op D) r)

set_option backward.isDefEq.respectTransparency false in
include he in
theorem map_smul_restrict_frame (V : Opens X) (e : V ≤ D) (f : HolomorphicFunction E V) :
    u.val.app (op V) (f • HolomorphicModule.restrict M e s) =
      g.val.app (op V) (holomorphicRestrict e r * f) := by
  have hu := ConcreteCategory.congr_hom (u.val.naturality (homOfLE e).op) s
  change u.val.app (op V) (HolomorphicModule.restrict M e s) =
    HolomorphicModule.restrict N e (u.val.app (op D) s) at hu
  have hg := ConcreteCategory.congr_hom (g.val.naturality (homOfLE e).op) r
  change g.val.app (op V) (holomorphicRestrict e r) =
    HolomorphicModule.restrict N e (g.val.app (op D) r) at hg
  rw [(u.val.app (op V)).hom.map_smul, hu, he, ← hg]
  have hmul := (g.val.app (op V)).hom.map_smul f (holomorphicRestrict e r)
  change g.val.app (op V) (f * holomorphicRestrict e r) = _ at hmul
  simpa only [mul_comm] using hmul.symm

set_option backward.isDefEq.respectTransparency false in
include he h hs in
theorem IsFrame.exists_scalar_square :
    ∃ a : (BaseMap.inv i).obj (holomorphicAdditiveSheaf E X) ≅
      (BaseMap.inv i).obj (under M),
      localScalarAlong i h (R := holomorphicStructureSheaf E X) r
          (SheafOfModules.unit (holomorphicStructureSheaf E X)) ≫
          (BaseMap.inv i).map (additiveSheafMap g) =
        a.hom ≫ (BaseMap.inv i).map (additiveSheafMap u) := by
  obtain ⟨a, ha⟩ := hs.exists_isoAlong i h
  refine ⟨a, ?_⟩
  apply local_along_ext i h
  intro V e f
  change HolomorphicFunction E V at f
  let g' := additiveSheafMap g
  let u' := additiveSheafMap u
  have hg := BaseMap.sec_square i (BaseMap.unit i (holomorphicAdditiveSheaf E X))
    (BaseMap.unit i (under N)) g' ((BaseMap.inv i).map g')
    ((BaseMap.adj i).unit.naturality g') V (holomorphicRestrict e r * f)
  have hu := BaseMap.sec_square i (BaseMap.unit i (under M))
    (BaseMap.unit i (under N)) u' ((BaseMap.inv i).map u')
    ((BaseMap.adj i).unit.naturality u') V (f • HolomorphicModule.restrict M e s)
  change ((BaseMap.inv i).map g').hom.app (op (BaseMap.pre i V))
      ((localScalarAlong i h r (SheafOfModules.unit (holomorphicStructureSheaf E X))).hom.app
        (op (BaseMap.pre i V)) (BaseMap.sec i (BaseMap.unit i (holomorphicAdditiveSheaf E X)) V f)) =
    ((BaseMap.inv i).map u').hom.app (op (BaseMap.pre i V))
      (a.hom.hom.app (op (BaseMap.pre i V)) (BaseMap.sec i (BaseMap.unit i (holomorphicAdditiveSheaf E X)) V f))
  have hl := localScalarAlong_apply i h (show Coeff (holomorphicStructureSheaf E X) D from r)
    (SheafOfModules.unit (holomorphicStructureSheaf E X)) V e (show Sec _ V from f)
  change (localScalarAlong i h r (SheafOfModules.unit (holomorphicStructureSheaf E X))).hom.app
      (op (BaseMap.pre i V)) (BaseMap.sec i (BaseMap.unit i (holomorphicAdditiveSheaf E X)) V f) =
    BaseMap.sec i (BaseMap.unit i (holomorphicAdditiveSheaf E X)) V (holomorphicRestrict e r * f) at hl
  rw [hl, ha V e f, ← hg, ← hu]
  congr 1
  exact (map_smul_restrict_frame u g r he V e f).symm

end HolomorphicModule

end ComplexGeometry
