module

public import ComplexGeometry.Sheaf.Open.Restriction.RestrictedSections
public import ComplexGeometry.LineBundle.Section.HolomorphicOpenLine
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf

/-!
# The local scalar of an isomorphism of restricted module sheaves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

open LineCocycle OpenImage

variable {E ι κ : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {U V : Opens X}

variable (ψ : restrict U L.moduleSheaf ≅ restrict U K.moduleSheaf)

/-- Recover an isomorphism of the two lines on the open submanifold. -/
def isoOfRestrictedModules : (L.restrict U).Iso (K.restrict U) :=
  isoOfModuleIso ((lineIso L U).symm ≪≫
    (SheafOfModules.restrictScalars (structureIso E U).hom).mapIso ψ ≪≫ lineIso K U)

theorem isoOfRestrictedModules_apply (i : V ≤ U) (s : L.sectionsOn V) (x : V) :
    (show K.sectionsOn V from onSections ψ.hom i s).val x =
      (isoOfRestrictedModules ψ).hom.val (Opens.inclusion i x) * s.val x := by
  let P := down U V
  let x' : P := ⟨Opens.inclusion i x, x.property⟩
  let s' := lineSections L U P (rst L.moduleSheaf (Stein.Open.cut U V) s)
  let f := (lineIso L U).inv ≫
    (SheafOfModules.restrictScalars (structureIso E U).hom).map ψ.hom ≫ (lineIso K U).hom
  exact moduleApp_apply f s' x'

end HolomorphicOpen

end ComplexGeometry
