module

public import ComplexGeometry.Sheaf.Cohomology.Basic

/-!
# Evaluation in degree zero

This comparison uses Mathlib's evaluation at the terminal open and
records explicitly how it intertwines the two actions of constants.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

variable (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))

/-- Cohomology in degree zero is evaluation at the top open. -/
def moduleCohomologyZero :
    moduleCohomology A 0 ≃+ A.val.obj (op (⊤ : Opens M)) :=
  Sheaf.H.equiv₀ (additiveSheaf A) isTerminalTop

theorem moduleCohomologyZero_smul (c : ℂ) (x : moduleCohomology A 0) :
    moduleCohomologyZero A (c • x) =
      (scalarEnd A c).val.app (op ⊤) (moduleCohomologyZero A x) := by
  exact (Sheaf.H.equiv₀_naturality isTerminalTop
    (additiveSheafMap (scalarEnd A c)) x).symm

variable {A} {B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

theorem moduleCohomologyZero_naturality (f : A ⟶ B) (x : moduleCohomology A 0) :
    moduleCohomologyZero B (moduleCohomologyMap 0 f x) =
      f.val.app (op ⊤) (moduleCohomologyZero A x) := by
  exact (Sheaf.H.equiv₀_naturality isTerminalTop (additiveSheafMap f) x).symm

end ComplexGeometry
