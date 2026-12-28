module

public import ComplexGeometry.Sheaf.StructureResolution.StructureLift

/-!
# Shrinking a comparison while retaining the original family of germs
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace StructureResolution

open HolomorphicOpen

variable {X : Type} [TopologicalSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {T : Opens X} {V : Opens T} {B : Opens X}
  {L P : SheafOfModules.{0} (holomorphicStructureSheaf E T)}
  {a : SheafOfModules.unit (holomorphicStructureSheaf E T) ⟶ L} {b : L ⟶ P}

local notation "H" => HolomorphicOpen.functor E T

theorem isLift_of_restricted_eq {W : Opens T}
    {u : L ⟶ (H).obj (middle E X)} {v : P ⟶ (H).obj (quotient E X)}
    (hu : a ≫ u = (unitIso E T).inv ≫ (H).map (inclusion E X))
    (hv : b ≫ v = u ≫ (H).map (projection E X))
    (i : up T V ≤ B) (j : W ≤ V) {s : Sec P V}
    {w : Sec ((H).obj (middle E X)) W} {r : Sec (quotient E X) B}
    (he : action ((H).map (projection E X)) W w =
      rst ((H).obj (quotient E X)) j (action v V s -
        (show Sec ((H).obj (quotient E X)) V from rst (quotient E X) i r))) :
    IsLift a b (rst P j s) (sectionFamily (quotient E X) r) := by
  apply isLift_of_eq hu hv (w := w) ((up_mono T j).trans i)
  rw [action_res,he]
  have hr (t z : Sec ((H).obj (quotient E X)) V) :
      rst ((H).obj (quotient E X)) j (t - z) =
        rst ((H).obj (quotient E X)) j t - rst ((H).obj (quotient E X)) j z := by
    unfold rst Oka.SiteSections.res
    rw [map_sub]
    rfl
  rw [hr,sub_sub_cancel]
  exact rst_rst (quotient E X) (up_mono T j) i r

end StructureResolution

end ComplexGeometry
