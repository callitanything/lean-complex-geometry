module

public import ANNS.ChapterII.InternalHomFunctor
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.LocalRank
public import ComplexGeometry.Sheaf.Comparison.ANNS.InternalHom.Cohomology
public import ComplexGeometry.Sheaf.Module.Scalar.Basic

/-!
# Global sections of the dual and maps to the structure sheaf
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

open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry.CartanSerre
open CategoryTheory.Limits
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafMatch
variable (P : SheafOfModules.{0} (holomorphicStructureSheaf E M))

abbrev overIso (f : N ⟶ P) :
    changeBase E M e N ⟶ changeBase E M e P :=
  (SheafOfModules.restrictScalars (structureIso E M e).hom).map f

theorem liftMap (u : changeBase E M e N ⟶ changeBase E M e P) :
    ∃ f : N ⟶ P, overIso E M e N P f = u := by
  let i := (structureIso E M e).hom.hom
  have h : IsIso i := by unfold i; infer_instance
  let a := PresheafOfModules.restrictHomEquivOfIsLocallySurjective i
    (M₁ := N.val) (M₂ := P.val) P.isSheaf
  refine ⟨⟨a.symm u.val⟩,?_⟩
  exact SheafOfModules.hom_ext (a.apply_symm_apply u.val)

abbrev mapSheaf : SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf :=
  InternalHom.homSheaf (X := (coordinateAtlas E M e).object.space.toRingedSpace)
    (changeBase E M e N) (changeBase E M e P)

abbrev globalMap (f : N ⟶ P) : (mapSheaf E M e N P).val.obj (op ⊤) :=
  InternalHom.ofHom (X := (coordinateAtlas E M e).object.space.toRingedSpace)
    (overIso E M e N P f) ⊤

theorem globalMap_surjective : Function.Surjective (globalMap E M e N P) := by
  intro g
  let a := InternalHom.globals (X := (coordinateAtlas E M e).object.space.toRingedSpace)
    (changeBase E M e N) (changeBase E M e P)
  obtain ⟨f,hf⟩ := liftMap E M e N P (a.symm g)
  exact ⟨f,(congrArg a hf).trans (a.apply_symm_apply g)⟩

theorem globalMap_scalar (f : N ⟶ P) (c : ℂ) :
    globalMap E M e N P (f ≫ scalarEnd P c) =
      (show (coordinateAtlas E M e).scalarSheaf.obj.obj (op ⊤)
        from (coordinateAtlas E M e).object.scalar c) • globalMap E M e N P f := by
  apply InternalHom.ext
  intro U i s
  rfl

end SheafMatch

end ComplexGeometry.ANNSComparison
