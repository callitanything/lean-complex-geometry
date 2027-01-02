module

public import ComplexGeometry.Sheaf.InverseImage.Along.LocalAlongExtension
public import ANNS.ChapterII.CechBaseSections
public import Oka.ModuleFlasque
import ANNS.ChapterII.CechBaseExt
public import ComplexGeometry.Sheaf.InverseImage.Along.BoundaryAlong

/-!
# Multiplication by a local function after inverse image
-/

@[expose] public noncomputable section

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

set_option backward.isDefEq.respectTransparency false

include h in
theorem exists_localScalarAlong :
    ∃ f : ((BaseMap.inv i).obj (under M) ⟶ (BaseMap.inv i).obj (under M)),
      ∀ (V : Opens X) (e : V ≤ D) (s : Sec M V),
      f.hom.app (op (BaseMap.pre i V)) (BaseMap.sec i (BaseMap.unit i (under M)) V s) =
        BaseMap.sec i (BaseMap.unit i (under M)) V (ρ R e r • s) := by
  let m (V : Opens X) (e : V ≤ D) : Sec M V →+ Sec M V := {
    toFun := fun s ↦ ρ R e r • s
    map_zero' := smul_zero _
    map_add' := smul_add _ }
  let A (V : Opens X) (e : V ≤ D) : Sec M V →+
      S ((BaseMap.inv i).obj (under M)).obj (BaseMap.pre i V) :=
    (BaseMap.sec i (BaseMap.unit i (under M)) V).comp (m V e)
  apply exists_local_along_map i (F := under M) (G := (BaseMap.inv i).obj (under M)) h A
  intro U V e v s
  change Sec M V at s
  change BaseMap.sec i (BaseMap.unit i (under M)) U (ρ R (e.trans v) r • rst M e s) =
    res _ (BaseMap.mono i e)
      (BaseMap.sec i (BaseMap.unit i (under M)) V (ρ R v r • s))
  rw [← BaseMap.sec_res]
  congr 1
  change ρ R (e.trans v) r • rst M e s = rst M e (ρ R v r • s)
  rw [rst_smul, Oka.Transfer.rr]

/-- The local scalar is only defined near the image of the map. -/
def localScalarAlong : ((BaseMap.inv i).obj (under M) ⟶ (BaseMap.inv i).obj (under M)) :=
  (exists_localScalarAlong i h r M).choose

theorem localScalarAlong_apply (V : Opens X) (e : V ≤ D) (s : Sec M V) :
    (localScalarAlong i h r M).hom.app (op (BaseMap.pre i V))
      (BaseMap.sec i (BaseMap.unit i (under M)) V s) =
        BaseMap.sec i (BaseMap.unit i (under M)) V (ρ R e r • s) := by
  exact (exists_localScalarAlong i h r M).choose_spec V e s

end DirectImage

end ComplexGeometry
