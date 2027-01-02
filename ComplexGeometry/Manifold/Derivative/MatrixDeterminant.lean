module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Holomorphic dependence of a determinant on the entries
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [Fintype I] [DecidableEq I]
  {D : Set X} {A : X → Matrix I I ℂ}

theorem contMDiffOn_matrix_det
    (h : ∀ i j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x ↦ A x i j) D) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x ↦ (A x).det) D := by
  simp_rw [Matrix.det_apply']
  apply contMDiffOn_finsetSum
  intro σ _
  apply ContMDiffOn.mul contMDiffOn_const
  apply contMDiffOn_finsetProd
  intro i _
  exact h _ _

end ComplexGeometry
