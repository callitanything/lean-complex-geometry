module

public import ComplexGeometry.Sheaf.Module.Hom.Maps

/-!
# Evaluation with values in a module

The evaluation `N ⊗ (P ⊗ N^∨) → P` sends `a ⊗ (b ⊗ u)` to `u(a) b`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

open HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {U : Opens X}

variable (N P : SheafOfModules.{0} (holomorphicStructureSheaf E X))

/-- The evaluation `a ⊗ (b ⊗ u) ↦ u(a) b`. -/
def dualEvaluation : moduleTensor N (moduleTensor P (moduleDual N)) ⟶ P :=
  moduleTensorMap (𝟙 N) (tensorDualToHom N P) ≫ moduleHomEval N P

variable {N P}

theorem dualEvaluation_sectionTensor (a : onOpen N U) (b : onOpen P U)
    (u : onOpen (moduleDual N) U) :
    (dualEvaluation N P).val.app (op U) (sectionTensor a (sectionTensor b u)) =
      dualAt u le_rfl a • b := by
  have h₁ := moduleTensorMap_sectionTensor (𝟙 N) (tensorDualToHom N P) a (sectionTensor b u)
  have h₂ := tensorDualToHom_sectionTensor b u
  refine (congrArg ((moduleHomEval N P).val.app (op U)) (h₁.trans
    (congrArg (sectionTensor a) h₂))).trans ?_
  refine (moduleHomEval_sectionTensor a (rankOneHom b u)).trans ?_
  exact congrArg (dualAt u le_rfl a • ·) (restrict_self P b)

end ComplexGeometry
