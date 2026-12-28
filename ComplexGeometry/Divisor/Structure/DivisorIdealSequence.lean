module

public import ComplexGeometry.Divisor.Restriction.DivisorQuotientMap

/-!
# The ideal sequence with the structure module in the middle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} (s : L.sections)

/-- Evaluation on the given section, with target the unit module. -/
abbrev divisorIdealMap :
    (L.homLine (trivial E M)).moduleSheaf ⟶ SheafOfModules.unit (holomorphicStructureSheaf E M) :=
  (contractSection s (trivial E M)).moduleMap ≫ (trivialModuleIso E M).hom

abbrev divisorQuotientMap :
    SheafOfModules.unit (holomorphicStructureSheaf E M) ⟶ divisorStructureModule s :=
  (trivialModuleIso E M).inv ≫ divisorProjection s (trivial E M)

theorem additiveSheafMap_divisorQuotientMap :
    additiveSheafMap (divisorQuotientMap s) = divisorQuotient s :=
  Functor.map_comp _ _ _

def divisorIdealSequence : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M)) :=
  ShortComplex.mk (divisorIdealMap s) (divisorQuotientMap s) (by
    rw [divisorIdealMap,divisorQuotientMap,Category.assoc,Iso.hom_inv_id_assoc]
    exact contractSection_comp_divisorProjection _ _)

theorem shortExact_divisorIdealSequence (hd : Dense {x | s.val x ≠ 0}) :
    (divisorIdealSequence s).ShortExact := by
  let e : divisorSequence s (trivial E M) ≅ divisorIdealSequence s :=
    ShortComplex.isoMk (CategoryTheory.Iso.refl _) (trivialModuleIso E M) (CategoryTheory.Iso.refl _)
      (by change 𝟙 _ ≫ divisorIdealMap s = _
          rw [Category.id_comp]
          rfl)
      (by change (trivialModuleIso E M).hom ≫ divisorQuotientMap s =
            divisorProjection s (trivial E M) ≫ 𝟙 _
          rw [divisorQuotientMap,Iso.hom_inv_id_assoc,Category.comp_id])
  exact ShortComplex.shortExact_of_iso e (shortExact_divisorSequence _ hd)

end LineCocycle

end ComplexGeometry
