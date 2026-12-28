module

public import ComplexGeometry.LineBundle.Determinant.DeterminantGerm
public import ComplexGeometry.LineBundle.Determinant.DeterminantIso
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero

/-!
# Top exterior products of global cohomology classes in degree zero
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

/-- Take the determinant after the canonical degree zero comparison. -/
def wedgeClasses (v : I → moduleCohomology N 0) : C.detLine.sections :=
  C.wedgeSection (fun i ↦ moduleCohomologyZero N (v i))

theorem detLineIso_wedgeClasses (v : I → moduleCohomology N 0) :
    (C.detLineIso D).sectionsEquivComplex (C.wedgeClasses v) = D.wedgeClasses v := by
  exact C.detLineIso_wedgeSection D (fun i ↦ moduleCohomologyZero N (v i))

theorem wedgeClasses_ne_zero_iff (v : I → moduleCohomology N 0) :
    C.wedgeClasses v ≠ 0 ↔ ∃ x, (C.wedgeClasses v).val x ≠ 0 := by
  classical
  constructor
  · intro h
    by_contra hn
    apply h
    apply Subtype.ext
    funext x
    by_contra hx
    exact hn ⟨x, hx⟩
  · rintro ⟨x, hx⟩ hz
    apply hx
    exact congrArg (fun t : C.detLine.sections ↦ t.val x) hz

end TupleCover

end HolomorphicModule

end ComplexGeometry
