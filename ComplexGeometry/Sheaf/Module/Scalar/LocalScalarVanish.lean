module

public import ComplexGeometry.Sheaf.InverseImage.Along.LocalScalarAlong
import ComplexGeometry.Sheaf.InverseImage.Along.LocalAlongExt
public import ANNS.ChapterII.CechBaseDerived

/-!
# Killing a local scalar on a fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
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

variable {G : AbSheaf Z} (a : under M ⟶ (BaseMap.push i).obj G)

theorem localScalarAlong_comp_zero
    (ha : ∀ (V : Opens X) (e : V ≤ D) (s : Sec M V),
      BaseMap.sec i a V (ρ R e r • s) = 0) :
    localScalarAlong i h r M ≫ BaseMap.adjoint i a = 0 := by
  apply local_along_ext i h
  intro V e s
  change (BaseMap.adjoint i a).hom.app (op (BaseMap.pre i V))
    ((localScalarAlong i h r M).hom.app (op (BaseMap.pre i V))
      (BaseMap.sec i (BaseMap.unit i (under M)) V s)) = 0
  rw [localScalarAlong_apply i h r M V e s]
  exact (BaseMap.sec_unit i a V (ρ R e r • (show Sec M V from s))).symm.trans (ha V e s)

end DirectImage

end ComplexGeometry
