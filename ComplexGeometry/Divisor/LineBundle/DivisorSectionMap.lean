module

public import ComplexGeometry.LineBundle.Morphism.GlobalSectionMap
public import ComplexGeometry.Divisor.LineBundle.InvertibleDivisorModule
import ComplexGeometry.Sheaf.Stalk.StalkExact
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism
import ComplexGeometry.Sheaf.Stalk.StalkScalarAction

/-!
# Sections of an invertible module on an effective divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}

open CategoryTheory.Limits

variable (h : IsDivisorLine s A) (u : moduleCohomology A 0)

namespace IsDivisorLine

include h in
theorem equation_smul (x : M) (v : moduleStalk A x) : sectionGerm s x • v = 0 := by
  obtain ⟨e,he⟩ := h.exists_generator x
  obtain ⟨z,rfl⟩ := he.generates v
  rw [← mul_smul,he.annihilator]
  exact dvd_mul_right _ _

include h in
theorem contract_globalSectionMap :
    (contractSection s (trivial E M)).moduleMap ≫ globalSectionMap u = 0 := by
  apply moduleStalkMap_ext
  intro y v
  rw [moduleStalkMap_comp,moduleStalkMap_globalSectionMap,stalkEquiv_contractSection,
    mul_smul,h.equation_smul,moduleStalkMap_zero_map]

/-- A section defines a map from the structure module of the divisor. -/
def sectionMap : divisorStructureModule s ⟶ A :=
  cokernel.desc _ (globalSectionMap u) (h.contract_globalSectionMap u)

theorem divisorProjection_sectionMap :
    divisorProjection s (trivial E M) ≫ h.sectionMap u = globalSectionMap u :=
  cokernel.π_desc _ _ _

theorem sectionMap_divisorGerm (x : M) (v : holomorphicGerms E x) :
    moduleStalkMap x (h.sectionMap u) (divisorGerm s (trivial E M) x v) =
      v • cohomologyZeroGerm A x u := by
  change moduleStalkMap x _ (moduleStalkMap x (divisorProjection s (trivial E M))
    (((trivial E M).stalkEquiv x).symm v)) = _
  rw [← moduleStalkMap_comp,h.divisorProjection_sectionMap,
    moduleStalkMap_globalSectionMap,LinearEquiv.apply_symm_apply]

theorem isIso_sectionMap (hu : ∀ y, IsDivisorGenerator s (cohomologyZeroGerm A y u)) :
    IsIso (h.sectionMap u) := by
  apply isIso_of_bijective_moduleStalkMap
  intro y
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨f,rfl⟩ := surjective_divisorGerm s (trivial E M) y z
    rwa [h.sectionMap_divisorGerm,(hu y).annihilator,← divisorGerm_eq_zero_iff s (trivial E M)] at hz
  intro z
  obtain ⟨f,hf⟩ := (hu y).generates z
  exact ⟨divisorGerm s (trivial E M) y f,(h.sectionMap_divisorGerm u y f).trans hf.symm⟩

def trivialization (hu : ∀ y, IsDivisorGenerator s (cohomologyZeroGerm A y u)) :
    divisorStructureModule s ≅ A :=
  let := h.isIso_sectionMap u hu
  asIso (h.sectionMap u)

end IsDivisorLine

end LineCocycle

end ComplexGeometry
