module

public import ComplexGeometry.Sheaf.InverseImage.Along.LocalAlongIso
public import ComplexGeometry.Sheaf.Module.Frame.FrameCoefficient
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import Oka.ModuleFlasque
public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic
public import ComplexGeometry.Sheaf.InverseImage.Along.LocalScalarAlong

/-!
# Trivialization of the inverse image along a local frame
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech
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

set_option backward.isDefEq.respectTransparency false in
include hs h in
theorem IsFrame.exists_isoAlong :
    ∃ a : (BaseMap.inv i).obj (holomorphicAdditiveSheaf E X) ≅
      (BaseMap.inv i).obj (under M),
      ∀ (V : Opens X) (e : V ≤ D) (f : HolomorphicFunction E V),
        a.hom.hom.app (op (BaseMap.pre i V))
            (BaseMap.sec i (BaseMap.unit i (holomorphicAdditiveSheaf E X)) V f) =
          BaseMap.sec i (BaseMap.unit i (under M)) V (f • HolomorphicModule.restrict M e s) := by
  let a (V : Opens X) (e : V ≤ D) :
      S (holomorphicAdditiveSheaf E X).obj V ≃+ S (under M).obj V :=
    (hs.coeff e).symm.toAddEquiv
  have ha (U V : Opens X) (e : U ≤ V) (v : V ≤ D)
      (f : S (holomorphicAdditiveSheaf E X).obj V) :
      a U (e.trans v) (res _ e f) = res _ e (a V v f) := by
    change holomorphicRestrict e (show HolomorphicFunction E V from f) • HolomorphicModule.restrict M (e.trans v) s =
      HolomorphicModule.restrict M e ((show HolomorphicFunction E V from f) • HolomorphicModule.restrict M v s)
    rw [map_smulₛₗ, restrict_restrict]
  exact exists_local_along_iso i h a ha

end HolomorphicModule

end ComplexGeometry
