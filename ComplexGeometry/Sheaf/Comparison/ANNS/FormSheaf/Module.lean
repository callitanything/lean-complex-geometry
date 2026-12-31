module

public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Sheaf
public import ComplexGeometry.Sheaf.Comparison.ANNS.Resolution.ClassOfCycle
public import ComplexGeometry.Sheaf.Comparison.ANNS.Resolution.ModuleIterate
public import ComplexGeometry.Sheaf.InverseImage.Restriction.RingSheafEquivalence
public import ANNS.ChapterIII.DolbeaultFineResolutions

/-!
# Sheaves of forms over the holomorphic functions of the library

The sheaves of smooth and of closed forms, read over the structure sheaf of the
manifold. Their additive sheaves receive the terms and the cycles of the vendored
Dolbeault resolution.
-/

@[expose] public noncomputable section

open TopologicalSpace Set CategoryTheory CategoryTheory.Limits Opposite IsManifold
open scoped ContDiff Manifold Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII
open HolBundle HolBundle.Presentation

namespace ComplexGeometry.ANNSComparison.FormSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {r : ℕ}
variable {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)]
variable (P : Presentation (coordinateAtlas E M e) V r) (p q : ℕ)

/-- Read a module over the vendored structure sheaf over that of the library. -/
abbrev toLibrary : SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf ⥤
    SheafOfModules.{0} (holomorphicStructureSheaf E M) :=
  SheafOfModules.restrictScalars (structureIso E M e).inv

/-- Smooth forms over the structure sheaf of the library. -/
def smoothFormSheaf : SheafOfModules.{0} (holomorphicStructureSheaf E M) :=
  (toLibrary E M e).obj (formModuleSheaf P p q)

/-- Closed forms over the structure sheaf of the library. -/
def closedFormSheaf : SheafOfModules.{0} (holomorphicStructureSheaf E M) :=
  (toLibrary E M e).obj (closedModuleSheaf P p q)

/-- Closed forms are smooth forms. -/
def inclusion : closedFormSheaf E M e P p q ⟶ smoothFormSheaf E M e P p q :=
  (toLibrary E M e).map (closedInclusion P p q)

/-- The Dolbeault operator with values in closed forms. -/
def differential : smoothFormSheaf E M e P p q ⟶ closedFormSheaf E M e P p (q + 1) :=
  (toLibrary E M e).map (dbarClosed P p q)

theorem inclusion_differential : inclusion E M e P p q ≫ differential E M e P p q = 0 := by
  ext U v
  exact Subtype.ext v.property

theorem shortExact :
    (ShortComplex.mk (inclusion E M e P p q) (differential E M e P p q)
      (inclusion_differential E M e P p q)).ShortExact :=
  (closedSequence_shortExact P p q).map_of_exact
    (HolomorphicOpen.scalarEquivalence (structureIso E M e)).inverse

variable [T2Space M] [SigmaCompactSpace M]

/-- The vendored Dolbeault resolution. -/
abbrev resolution : CochainComplex (SheafOfModules.{0} (LocalDeRham.Coeff (TopCat.of M))) ℕ :=
  letI := (pure E M e).charted
  letI := (pure E M e).real ∞
  (Dolbeault.diagramA P (pure E M e) p).K

/-- The identity on forms, from a term of the resolution to the sheaf of smooth forms. -/
def termMap (i : ℕ) : (Underlying.forgetAb _).obj ((resolution E M e P p).X i) ⟶
    additiveSheaf (smoothFormSheaf E M e P p i) where
  hom := { app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.id (P.Form U.unop p i))
           naturality := fun _ _ _ ↦ rfl }

theorem resolution_d (i : ℕ) (U : Opens M) (v : P.Form U p i) :
    (show P.Form U p (i + 1) from ((resolution E M e P p).d i (i + 1)).val.app (op U) v) =
      P.dbar U p i v := by
  let := (pure E M e).charted
  let := (pure E M e).real ∞
  exact congrArg (fun k : (resolution E M e P p).X i ⟶ (resolution E M e P p).X (i + 1) ↦
    k.val.app (op U) v) ((Dolbeault.diagramA P (pure E M e) p).K_d i)

/-- The map from the cycles of the resolution to closed forms, which keeps the
underlying form. -/
def cycleMap (i : ℕ) : (Underlying.forgetAb _).obj ((resolution E M e P p).cycles i) ⟶
    additiveSheaf (closedFormSheaf E M e P p i) where
  hom := { app := fun U ↦ AddCommGrpCat.ofHom
              { toFun := fun s ↦
                  ⟨(show P.Form U.unop p i from ((resolution E M e P p).iCycles i).val.app U s),
                    (resolution_d E M e P p i U.unop _).symm.trans
                      (congrArg (fun k : (resolution E M e P p).cycles i ⟶
                        (resolution E M e P p).X (i + 1) ↦ k.val.app U s)
                          ((resolution E M e P p).iCycles_d i (i + 1)))⟩
                map_zero' := Subtype.ext (map_zero (((resolution E M e P p).iCycles i).val.app U).hom)
                map_add' := fun s t ↦
                  Subtype.ext (map_add (((resolution E M e P p).iCycles i).val.app U).hom s t) }
           naturality := fun U T f ↦ by
             ext s
             exact Subtype.ext (PresheafOfModules.naturality_apply
               ((resolution E M e P p).iCycles i).val f s) }

theorem cycleMap_inclusion (i : ℕ) :
    (Underlying.forgetAb _).map ((resolution E M e P p).iCycles i) ≫ termMap E M e P p i =
      cycleMap E M e P p i ≫ additiveSheafMap (inclusion E M e P p i) := by
  ext U s
  rfl

theorem toCycles_cycleMap (i : ℕ) :
    (Underlying.forgetAb _).map ((resolution E M e P p).toCycles i (i + 1)) ≫
        cycleMap E M e P p (i + 1) =
      termMap E M e P p i ≫ additiveSheafMap (differential E M e P p i) := by
  ext U s
  refine Subtype.ext ?_
  exact (congrArg (fun k : (resolution E M e P p).X i ⟶ (resolution E M e P p).X (i + 1) ↦
    k.val.app U s) ((resolution E M e P p).toCycles_i i (i + 1))).trans
      (resolution_d E M e P p i U.unop s)

end ComplexGeometry.ANNSComparison.FormSheaf
