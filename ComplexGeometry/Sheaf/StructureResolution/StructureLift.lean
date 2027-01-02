module

public import ComplexGeometry.Sheaf.StructureResolution.Basic
public import ComplexGeometry.Sheaf.Stalk.StalkSection
public import ComplexGeometry.Sheaf.Open.Structure.HolomorphicOpenUnit

/-!
# Comparison with prescribed quotient germs upstairs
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

/-- Comparing the image of a local section of the quotient with
a prescribed family of germs in the ambient presentation. -/
def IsLift (a : SheafOfModules.unit (holomorphicStructureSheaf E T) ⟶ L) (b : L ⟶ P)
    (s : Sec P V) (q : ∀ y, moduleStalk (quotient E X) y) : Prop :=
  ∃ (u : L ⟶ (H).obj (middle E X)) (v : P ⟶ (H).obj (quotient E X)),
    a ≫ u = (unitIso E T).inv ≫ (H).map (inclusion E X) ∧
    b ≫ v = u ≫ (H).map (projection E X) ∧
    ∃ w : Sec ((H).obj (middle E X)) V, ∀ y (hy : y ∈ up T V),
      moduleGerm (quotient E X) hy
        (action v V s - action ((H).map (projection E X)) V w) = q y

theorem isLift_of_eq
    {u : L ⟶ (H).obj (middle E X)} {v : P ⟶ (H).obj (quotient E X)}
    (hu : a ≫ u = (unitIso E T).inv ≫ (H).map (inclusion E X))
    (hv : b ≫ v = u ≫ (H).map (projection E X))
    {s : Sec P V} {w : Sec ((H).obj (middle E X)) V} {r : Sec (quotient E X) B}
    (i : up T V ≤ B)
    (he : action v V s - action ((H).map (projection E X)) V w =
      (show Sec ((H).obj (quotient E X)) V from rst (quotient E X) i r)) :
    IsLift a b s (sectionFamily (quotient E X) r) := by
  refine ⟨u,v,hu,hv,w,fun y hy ↦ ?_⟩
  rw [sectionFamily_apply r (i hy), ← moduleGerm_res i hy]
  exact congrArg (moduleGerm (quotient E X) hy) he

end StructureResolution

end ComplexGeometry
