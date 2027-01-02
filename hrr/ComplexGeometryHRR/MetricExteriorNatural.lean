module

public import ComplexGeometryHRR.MetricExteriorOverlap
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.ReduceModChar
public import ANNS.ChapterIII.CovectorPull

@[expose] public section

/-! Naturality of the metric-induced exterior map for arbitrary changes
of tangent coordinates, including singular and rectangular matrices. -/
noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree ExteriorAlgebra Matrix
open scoped ComplexConjugate Matrix

variable {n m : ℕ}

theorem cotangent_anti_row (J : Matrix (Fin n) (Fin m) ℂ) (v : H n) :
    cotangent J (letter .anti v) = letter .anti (v ᵥ* J.map (starRingEnd ℂ)) := by
  have hl : splitHol n (letter .anti v) = 0 := funext fun _ ↦ Fin.append_left ..
  have hr : splitAnti n (letter .anti v) = v := funext fun _ ↦ Fin.append_right ..
  simp only [cotangent, LinearMap.add_apply, LinearMap.comp_apply, hl, hr, map_zero, zero_add]
  rfl

theorem metricLetter_pull (G : Mat n) (J : Matrix (Fin n) (Fin m) ℂ) (u : H m) :
    cotangent J (metricLetter G (J *ᵥ u)) = metricLetter (pull G J) u := by
  change cotangent J (letter .anti (metricDual G (J *ᵥ u))) =
    letter .anti (metricDual (pull G J) u)
  rw [cotangent_anti_row, metricDual_pull]

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
theorem metricExterior_pull (G : Mat n) (J : Matrix (Fin n) (Fin m) ℂ)
    (x : ExteriorAlgebra ℂ (H m)) :
    back J (metricExterior G (ExteriorAlgebra.map J.mulVecLin x)) =
      metricExterior (pull G J) x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => simp [metricExterior]
  | ι u =>
    simp only [metricExterior, ExteriorAlgebra.map_apply_ι, back]
    exact congrArg (ExteriorAlgebra.ι ℂ) (metricLetter_pull G J u)
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
