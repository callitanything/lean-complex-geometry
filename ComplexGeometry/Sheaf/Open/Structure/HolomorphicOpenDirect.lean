module

public import ComplexGeometry.Sheaf.Open.Structure.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection

/-!
# The square of holomorphic direct images on an open base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (U : Opens Y)

/-- The direct image over the open base and its description by ambient sections. -/
def directIso :
    holomorphicPushforward hp ⋙ functor F U ≅
      functor E (fibreTube hp.continuous U) ⋙ holomorphicPushforward (contMDiff_tubeProjection hp U) :=
  CategoryTheory.Functor.isoWhiskerRight (commute (f := TopCat.ofHom ⟨p,hp.continuous⟩) (holomorphicStructureMap hp) U)
    (SheafOfModules.restrictScalars (structureIso F U).hom)

theorem tube_up (V : Opens U) :
    up (fibreTube hp.continuous U) (fibreTube (contMDiff_tubeProjection hp U).continuous V) =
      fibreTube hp.continuous (up U V) :=
  eq_pre U (TopCat.ofHom ⟨p,hp.continuous⟩) V

variable (M : SheafOfModules.{0} (holomorphicStructureSheaf E X))

theorem directIso_hom_apply (V : Opens U) (s : Sec M (fibreTube hp.continuous (up U V))) :
    action ((directIso hp U).hom.app M) V s = rst M (tube_up hp U V).le s := rfl

theorem directIso_inv_apply (V : Opens U)
    (s : Sec M (up (fibreTube hp.continuous U)
      (fibreTube (contMDiff_tubeProjection hp U).continuous V))) :
    action ((directIso hp U).inv.app M) V s = rst M (tube_up hp U V).ge s := rfl

end HolomorphicOpen

end ComplexGeometry
