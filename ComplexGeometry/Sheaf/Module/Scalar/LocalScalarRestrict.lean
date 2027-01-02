module

public import ComplexGeometry.Sheaf.InverseImage.Along.LocalScalarAlong
import ComplexGeometry.Sheaf.InverseImage.Along.LocalAlongExt
import ANNS.ChapterII.CechBaseExt

/-!
# Independence of the neighborhood for a local scalar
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

set_option backward.isDefEq.respectTransparency false in
theorem localScalarAlong_restrict {V : Opens X} (e : V ≤ D) (hv : ⊤ ≤ BaseMap.pre i V) :
    localScalarAlong i h r M = localScalarAlong i hv (ρ R e r) M := by
  apply local_along_ext i hv
  intro W w s
  rw [localScalarAlong_apply i h r M W (w.trans e),
    localScalarAlong_apply i hv (ρ R e r) M W w, Oka.Transfer.rr]

end DirectImage

end ComplexGeometry
