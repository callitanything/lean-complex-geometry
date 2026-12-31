module

public import ComplexGeometry.LineBundle.Determinant.DeterminantClasses
public import ComplexGeometry.Sheaf.Module.Tuple.TupleClassValue

/-!
# Alternating multilinearity of the determinant of global classes
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {I : Type} [Fintype I] [DecidableEq I] {ι κ : Type*}

namespace TupleCover

variable (C : TupleCover N I ι) (D : TupleCover N I κ)
  {U V : Opens X} {i : ι} {j : κ} {x : X}

/-- Alternating map obtained by reading the determinant in one fiber. -/
def wedgeClassesAt (x : X) : moduleCohomology N 0 [⋀^I]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap ((C.basis (C.indexAt x)).classValue x)

theorem wedgeClasses_apply (v : I → moduleCohomology N 0) (x : X) :
    (C.wedgeClasses v).val x = C.wedgeClassesAt x v := by
  change ((C.basis (C.indexAt x)).matrix (fun i ↦ moduleCohomologyZero N (v i)) x).det =
    (Matrix.transpose ((C.basis (C.indexAt x)).matrix (fun i ↦ moduleCohomologyZero N (v i)) x)).det
  exact Matrix.det_transpose _ |>.symm

/-- Global top exterior product with values in sections of the determinant line. -/
def wedgeClassesAlternating : moduleCohomology N 0 [⋀^I]→ₗ[ℂ] C.detLine.sections where
  toFun := C.wedgeClasses
  map_update_add' := by
    intro _ v i a b
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_add, Pi.add_apply, wedgeClasses_apply,
      AlternatingMap.map_update_add]
  map_update_smul' := by
    intro _ v i c a
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_smul, Pi.smul_apply, wedgeClasses_apply,
      AlternatingMap.map_update_smul, RingHom.id_apply]
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    apply Subtype.ext
    funext x
    change (C.wedgeClasses v).val x = 0
    rw [wedgeClasses_apply]
    exact (C.wedgeClassesAt x).map_eq_zero_of_eq v hij hne

theorem linearIndependent_of_wedgeClasses_ne_zero (v : I → moduleCohomology N 0)
    (h : C.wedgeClasses v ≠ 0) : LinearIndependent ℂ v := by
  obtain ⟨x, i, hi, hl⟩ := (C.wedgeSection_ne_zero_iff
    (fun i ↦ moduleCohomologyZero N (v i))).mp h
  exact LinearIndependent.of_comp ((C.basis i).classValue x) hl

end TupleCover

end HolomorphicModule

end ComplexGeometry
