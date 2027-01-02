module

public import ComplexGeometryHRR.LineRestriction
public import ComplexGeometryHRR.PlaneThom
public import ComplexGeometryHRR.PlaneSign
public import ComplexGeometryHRR.LineModel
public import ComplexGeometryHRR.IntegerRelative
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import AtiyahSinger.Topology.ComplexLineChern
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

noncomputable section
open Bundle Module CategoryTheory TauCeti AtiyahSinger
namespace IndexInterop

variable {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

local instance : TopologicalSpace (TotalSpace Unit E) := unitTopology E
local instance : ComplexBundle.IsFiniteRank E := line_finite E
local instance : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E

theorem map_integer {P Q : ModuleCat.{0} ℤ} (f : P ⟶ Q) (k : ℤ) (x : P) :
    f (k • x) = k • f x := map_zsmul f.hom k x

theorem line_normalization (x : X) (e : E x ≃L[ℂ] ℂ) :
    relativeSingularCohomologyPullback ℤ (complexLineFiberMap E x e)
      (frame_ne E x e) 2 (lineSign • lineRelative E) = complexOrientationClass.{0} := by
  have h0 : relativeSingularCohomologyPullback ℤ (complexLineFiberMap E x (lineFrame E x))
      (frame_ne E x (lineFrame E x)) 2 (lineSign • lineRelative E) =
        complexOrientationClass.{0} := by
    erw [map_integer, line_restriction]
    exact line_generator
  let d : LiftPlane ≃L[ℂ] ℂ := ContinuousLinearEquiv.ulift
  let q := d.trans (e.symm.trans ((lineFrame E x).trans d.symm))
  let i : C(LiftPlane, LiftPlane) := ⟨q, q.continuous⟩
  have hi : Set.MapsTo i ({0}ᶜ : Set LiftPlane) ({0}ᶜ : Set LiftPlane) :=
    fun _ hz he ↦ hz (q.injective (he.trans q.map_zero.symm))
  have heq : (complexLineFiberMap E x (lineFrame E x)).comp i =
      complexLineFiberMap E x e := by
    ext1 z
    change (⟨x, (lineFrame E x).symm ((lineFrame E x) (e.symm z.down))⟩ :
      TotalSpace Unit E) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hmap : relativeSingularCohomologyPullback ℤ (complexLineFiberMap E x e)
      (frame_ne E x e) 2 =
      relativeSingularCohomologyPullback ℤ (complexLineFiberMap E x (lineFrame E x))
        (frame_ne E x (lineFrame E x)) 2 ≫
        relativeSingularCohomologyPullback ℤ i hi 2 := by
    simpa only [heq] using relativeSingularCohomologyPullback_comp ℤ i
      (complexLineFiberMap E x (lineFrame E x)) hi (frame_ne E x (lineFrame E x)) 2
  erw [hmap, ModuleCat.comp_apply, h0]
  exact complexOrientationClass_pullback q

theorem plane_thom_normalized :
    lineSign • lineRelative E = complexLineThomClass E (line_rank E) :=
  (existsUnique_complexLineThomClass E (line_rank E)).unique
    (line_normalization E) (complexLineThomClass_fiber E (line_rank E))

end IndexInterop
end
