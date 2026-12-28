module

public import ComplexGeometry.Sheaf.InverseImage.Restriction.RingSheafEquivalence
public import ComplexGeometry.Sheaf.Open.Structure.OpenStructureIso

/-!
# Exact restriction to open submanifolds and injective objects
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

variable {X : Type} [TopologicalSpace X] (E : Type*) [NormedAddCommGroup E]
  [NormedSpace ℂ E] [ChartedSpace E X] (U : Opens X)

/-- Restriction with coefficients in the intrinsic structure sheaf of the open. -/
abbrev functor : SheafOfModules.{0} (holomorphicStructureSheaf E X) ⥤
    SheafOfModules.{0} (holomorphicStructureSheaf E U) :=
  resF U _ ⋙ SheafOfModules.restrictScalars (structureIso E U).hom

theorem injective_obj (M : SheafOfModules.{0} (holomorphicStructureSheaf E X))
    [CategoryTheory.Injective M] : CategoryTheory.Injective ((functor E U).obj M) := by
  have : CategoryTheory.Injective ((resF U _).obj M) := on_open U M
  exact injective_restrictScalars _ _

theorem preservesHomology : (functor E U).PreservesHomology := by
  let e := scalarEquivalence (structureIso E U)
  apply ((functor E U).exact_tfae.out 2 3).mp
  intro S h
  exact (exact_restrict U S h).map e.functor

theorem map_apply {M N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} (a : M ⟶ N)
    (V : Opens U) (s : Sec M (up U V)) :
    action ((functor E U).map a) V s = action a (up U V) s := rfl

theorem restrict_apply (M : SheafOfModules.{0} (holomorphicStructureSheaf E X))
    {V W : Opens U} (i : W ≤ V) (s : Sec M (up U V)) :
    rst ((functor E U).obj M) i s = rst M (up_mono U i) s := rfl

theorem smul_apply (M : SheafOfModules.{0} (holomorphicStructureSheaf E X))
    (V : Opens U) (r : Coeff (holomorphicStructureSheaf E U) V)
    (s : Sec ((functor E U).obj M) V) :
    r • s = (show Coeff (holomorphicStructureSheaf E X) (up U V) from
      (structureIso E U).hom.hom.app (op V) r) • (show Sec M (up U V) from s) := rfl

end HolomorphicOpen

end ComplexGeometry
