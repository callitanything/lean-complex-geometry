module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Alternating two-forms as bilinear maps
-/

@[expose] public section
noncomputable section

namespace ComplexGeometry

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The bilinear map of an alternating two-form. -/
def twoFormBilin (F : V [⋀^Fin 2]→L[ℝ] W) : V →ₗ[ℝ] V →ₗ[ℝ] W :=
  LinearMap.mk₂ ℝ (fun v w ↦ F ![v, w])
    (fun u v w ↦ by
      have h := F.map_update_add ![u, w] 0 u v
      refine Eq.trans (congrArg F ?_)
        (h.trans (congrArg₂ (· + ·) (congrArg F ?_) (congrArg F ?_))) <;>
        (funext i; fin_cases i <;> rfl))
    (fun c v w ↦ by
      have h := F.map_update_smul ![v, w] 0 c v
      refine Eq.trans (congrArg F ?_) (h.trans (congrArg (c • ·) (congrArg F ?_))) <;>
        (funext i; fin_cases i <;> rfl))
    (fun u v w ↦ by
      have h := F.map_update_add ![u, w] 1 v w
      refine Eq.trans (congrArg F ?_)
        (h.trans (congrArg₂ (· + ·) (congrArg F ?_) (congrArg F ?_))) <;>
        (funext i; fin_cases i <;> rfl))
    (fun c v w ↦ by
      have h := F.map_update_smul ![v, w] 1 c w
      refine Eq.trans (congrArg F ?_) (h.trans (congrArg (c • ·) (congrArg F ?_))) <;>
        (funext i; fin_cases i <;> rfl))

end ComplexGeometry
