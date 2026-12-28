module

public import ComplexGeometry.Sheaf.Module.Gluing.OpenEquivOn

/-!
# Change of local trivializations of a global isomorphism
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace OpenImage

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {L M N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W : Opens X} {x : X}

variable {P : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

/-- Transport an isomorphism through two local trivializations. -/
theorem equivOn_square (a : restrict U L ≅ restrict U M) (f : L ≅ N)
    (b : restrict U N ≅ restrict U P) (i : V ≤ U) (s : HolomorphicModule.onOpen L V) :
    equivOn ((a.symm ≪≫ (resF U _).mapIso f) ≪≫ b) i (equivOn a i s) =
      equivOn b i (f.hom.val.app (op V) s) := by
  have h : equivOn a.symm i (equivOn a i s) = s := (equivOn a i).symm_apply_apply s
  rw [equivOn_comp, equivOn_comp, h, equivOn_global]

end OpenImage

end ComplexGeometry
