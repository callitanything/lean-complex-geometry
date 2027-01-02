module

public import ComplexGeometry.Divisor.LineBundle.DivisorSectionMap
import ComplexGeometry.LineBundle.Stalk.LineStalkScalars
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism
import ComplexGeometry.Sheaf.Stalk.StalkScalarAction

/-!
# The unit section of an effective divisor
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

variable (s)

/-- The constant section one of the structure module, including nilpotent thickenings. -/
def divisorOne : moduleCohomology (divisorStructureModule s) 0 :=
  moduleCohomologyMap 0 (divisorProjection s (trivial E M))
    ((moduleCohomologyZero (trivial E M).moduleSheaf).symm
      (((trivial E M).localCoeffEquiv (U := ⊤) (i := ()) le_top).symm 1))

theorem cohomologyZeroGerm_divisorOne (y : M) :
    cohomologyZeroGerm (divisorStructureModule s) y (divisorOne s) =
      divisorGerm s (trivial E M) y 1 := by
  rw [divisorOne,cohomologyZeroGerm_naturality]
  let K := trivial E M
  let a : K.moduleSheaf.val.obj (op ⊤) := (K.localCoeffEquiv (U := ⊤) (i := ()) le_top).symm 1
  change moduleStalkMap _ _ (moduleGerm K.moduleSheaf (show y ∈ (⊤ : Opens M) from mem_univ y)
    (moduleCohomologyZero K.moduleSheaf ((moduleCohomologyZero K.moduleSheaf).symm a))) =
      moduleStalkMap _ _ ((K.stalkEquiv y).symm 1)
  rw [AddEquiv.apply_symm_apply]
  apply congrArg
  apply (K.stalkEquiv y).injective
  erw [stalkEquiv_trivial,LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.apply_symm_apply,map_one]

theorem isDivisorGenerator_unit (y : M) :
    IsDivisorGenerator s (cohomologyZeroGerm (divisorStructureModule s) y (divisorOne s)) := by
  rw [cohomologyZeroGerm_divisorOne]
  exact isDivisorGenerator_one _ _ _

theorem divisorOne_ne_zero (hx : s.val x = 0) : divisorOne s ≠ 0 := by
  intro h
  let φ := (isDivisorGenerator_unit s x).eval hx
  exact one_ne_zero ((isDivisorGenerator_unit s x).eval_self hx |>.symm.trans
    ((congrArg (fun u ↦ φ (cohomologyZeroGerm (divisorStructureModule s) x u)) h).trans
      (by simp)))

namespace IsDivisorLine

variable {s} (h : IsDivisorLine s A)

theorem sectionMap_one (u : moduleCohomology A 0) :
    moduleCohomologyMap 0 (h.sectionMap u) (divisorOne s) = u := by
  apply ext_cohomologyZeroGerm
  intro y
  rw [cohomologyZeroGerm_naturality,cohomologyZeroGerm_divisorOne,h.sectionMap_divisorGerm,
    one_smul]

theorem sectionMap_of_one (f : divisorStructureModule s ⟶ A) :
    h.sectionMap (moduleCohomologyMap 0 f (divisorOne s)) = f := by
  apply moduleStalkMap_ext
  intro y v
  obtain ⟨g,rfl⟩ := surjective_divisorGerm s (trivial E M) y v
  rw [h.sectionMap_divisorGerm,cohomologyZeroGerm_naturality,cohomologyZeroGerm_divisorOne,
    ← moduleStalkMap_smul,← divisorGerm_eq_smul]

/-- Global sections are maps from the structure module of the divisor. -/
def sectionEquiv : moduleCohomology A 0 ≃ (divisorStructureModule s ⟶ A) where
  toFun := h.sectionMap
  invFun f := moduleCohomologyMap 0 f (divisorOne s)
  left_inv := h.sectionMap_one
  right_inv := h.sectionMap_of_one

end IsDivisorLine

end LineCocycle

end ComplexGeometry
