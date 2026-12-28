module

public import ComplexGeometry.Sheaf.Open.Structure.Basic
public import ComplexGeometry.Sheaf.Stalk.StalkSection

/-!
# Ambient germs of a restricted module
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open HolomorphicOpen

namespace HolomorphicOpen

variable {X : Type} [TopologicalSpace X] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {T : Opens X} {V W : Opens T} {x : T}
  {M N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

local notation "H" => HolomorphicOpen.functor E T

/-- Read the germ of an intrinsically restricted section on the ambient manifold. -/
def ambientGerm (M : SheafOfModules.{0} (holomorphicStructureSheaf E X)) (hx : x ∈ V) :
    Sec ((H).obj M) V →+ moduleStalk M x.val :=
  moduleGerm M (show x.val ∈ up T V from ⟨x,hx,rfl⟩)

theorem ambientGerm_res (i : W ≤ V) (hx : x ∈ W) (t : Sec ((H).obj M) V) :
    ambientGerm M hx (rst ((H).obj M) i t) = ambientGerm M (i hx) t :=
  moduleGerm_res (up_mono T i) (show x.val ∈ up T W from ⟨x,hx,rfl⟩) t

theorem ambientGerm_map (a : M ⟶ N) (hx : x ∈ V) (t : Sec ((H).obj M) V) :
    moduleStalkMap x.val a (ambientGerm M hx t) =
      ambientGerm N hx (action ((H).map a) V t) :=
  moduleStalkMap_germ a (show x.val ∈ up T V from ⟨x,hx,rfl⟩) t

theorem ambientGerm_eq_family (hx : x ∈ V) (t : Sec ((H).obj M) V) :
    ambientGerm M hx t = sectionFamily M (U := up T V) t x.val :=
  (sectionFamily_apply (U := up T V) (A := M) t (show x.val ∈ up T V from ⟨x,hx,rfl⟩)).symm

end HolomorphicOpen

end ComplexGeometry
