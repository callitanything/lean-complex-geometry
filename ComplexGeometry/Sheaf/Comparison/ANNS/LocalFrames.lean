module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ANNS.ChapterIII.BundleRecovery
public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# Local coefficients in the transferred structure sheaf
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
def localCoeffs {i : ι} {U : Opens M} (h : U ≤ L.domain i) :
    (coordinateAtlas E M e).scalarSheaf.obj.obj (op U) ≃ₗ[(coordinateAtlas E M e).scalarSheaf.obj.obj (op U)]
      (changeBase E M e L.moduleSheaf).val.obj (op U) where
  toFun s := (L.localCoeffEquiv h).symm ((functionsEquiv E M e U) s)
  invFun s := (functionsEquiv E M e U).symm (L.localCoeffEquiv h s)
  left_inv := fun s ↦ (Equiv.trans (functionsEquiv E M e U).toEquiv
    (L.localCoeffEquiv h).symm.toEquiv).left_inv s
  right_inv := fun s ↦ (Equiv.trans (functionsEquiv E M e U).toEquiv
    (L.localCoeffEquiv h).symm.toEquiv).right_inv s
  map_add' s t := (L.localCoeffEquiv h).symm.map_add (functionsEquiv E M e U s) (functionsEquiv E M e U t)
  map_smul' r s := (L.localCoeffEquiv h).symm.map_smul (functionsEquiv E M e U r) (functionsEquiv E M e U s)

/-- The original line bundle frame generates the transferred module on the same open set. -/
def localModuleIso (i : ι) :
    SheafOfModules.unit ((coordinateAtlas E M e).scalarSheaf.over (L.domain i)) ≅
      (changeBase E M e L.moduleSheaf).over (L.domain i) :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun W ↦ (localCoeffs E M e L (unop W).hom.le).toModuleIso) (by
        intro A B j
        ext
        rfl))

end ComplexGeometry.ANNSComparison
