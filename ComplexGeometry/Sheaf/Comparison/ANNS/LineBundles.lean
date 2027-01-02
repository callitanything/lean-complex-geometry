module

import ComplexGeometry.Sheaf.Comparison.ANNS.LocalFrames
public import ANNS.ChapterIII.BundleRecovery
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
import ComplexGeometry.LineBundle.Sheaf.LocallyFree
import ComplexGeometry.Sheaf.Module.Rank.LocalUnit

/-!
# A holomorphic line bundle in the transferred atlas
-/

@[expose] public section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))

open ANNS.ChapterII.Ringed CategoryTheory.Limits
variable {ι : Type*} (L : LineCocycle E M ι)
set_option maxHeartbeats 900000
theorem rankOne :
    Modules.Rank (X := (coordinateAtlas E M e).object.space.toRingedSpace)
      (changeBase E M e L.moduleSheaf) 1 := by
  let M' := changeBase E M e L.moduleSheaf
  let A := coordinateAtlas E M e
  let f := fun x ↦ localModuleIso E M e L (L.indexAt x)
  refine ⟨localGeneratorsOfUnitIso L.iSup_preferred_domain f, ?_, fun _ ↦ ⟨?_⟩⟩
  · constructor
    intro x
    let U := L.domain (L.indexAt x)
    let ψ : SheafOfModules.free (R := A.scalarSheaf.over U) Unit ≅ M'.over U :=
      coproductUniqueIso (fun _ : Unit ↦ SheafOfModules.unit (A.scalarSheaf.over U)) ≪≫ f x
    change IsIso ((SheafOfModules.free.generatingSections (R := A.scalarSheaf.over U) Unit).ofEpi ψ.hom).π
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact Iso.isIso_hom ψ
  · exact Equiv.ofUnique Unit (Fin 1)

def bundle : HolBundle.Object (coordinateAtlas E M e) 1 :=
  HolBundle.Gluing.ofModule (rankOne E M e L)

/-- The ANNS bundle recovered from a line cocycle has the transported sheaf of sections. -/
def bundleIso : changeBase E M e L.moduleSheaf ≅ (bundle E M e L).sheaf :=
  HolBundle.Gluing.sectionIso (rankOne E M e L)

end ComplexGeometry.ANNSComparison
