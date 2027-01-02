module

public import ComplexGeometryHRR.ActualBundleHRR
public import ComplexGeometry.Sheaf.Comparison.ANNS.LocalFrames
public import ANNS.ChapterIII.TrivialLineSheaf
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
import ComplexGeometry.LineBundle.Section.Operations

@[expose] public section

/-! Identify the actual trivial line's section sheaf with the trivial
line module after the original coordinate change. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory Opposite TopologicalSpace
open ComplexGeometry ComplexGeometry.ANNSComparison
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped ContDiff Manifold Bundle
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- The preferred trivial-line coefficient is the original scalar function. -/
def trivialLineBaseIso :
    changeBase E X e (LineCocycle.trivial E X).moduleSheaf ≅
      SheafOfModules.unit (coordinateAtlas E X e).scalarSheaf := by
  let a : SheafOfModules.unit (coordinateAtlas E X e).scalarSheaf ≅
      changeBase E X e (LineCocycle.trivial E X).moduleSheaf :=
    (SheafOfModules.forget _).preimageIso
      (PresheafOfModules.isoMk
        (fun U ↦ (localCoeffs E X e (LineCocycle.trivial E X)
          (i := ()) (U := unop U) (by simp [LineCocycle.trivial])).toModuleIso)
        (by intro A B f; ext; rfl))
  exact a.symm

/-- The scalar trivial line is the section sheaf of the actual product line. -/
def trivialLineProductIso :
    changeBase E X e (LineCocycle.trivial E X).moduleSheaf ≅
      (HolBundle.ProductBundle.bundle (coordinateAtlas E X e) 1).sheaf :=
  (trivialLineBaseIso E X e).trans (HolBundle.ProductBundle.lineIso (coordinateAtlas E X e)).symm

end IndexInterop
