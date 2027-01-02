module

public import ComplexGeometry.Sheaf.Module.Tuple.TupleCoefficientMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ComplexGeometry.Sheaf.Module.Coordinates.TupleRestriction

/-!
# Solving for sections when the pointwise determinant is nonzero
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W Z : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

theorem IsFreeTuple.bijective_of_det_ne_zero [DecidableEq I] (h : IsFreeTuple s)
    (v : I → onOpen N V) (e : W ≤ U) (j : W ≤ V)
    (hn : ∀ x ∈ W, (h.matrix v x).det ≠ 0) :
    Function.Bijective (fun f : I → HolomorphicFunction E W ↦
      ∑ i, f i • HolomorphicModule.restrict N j (v i)) := by
  classical
  let A := h.coeffMatrix v e j
  have hd : IsUnit A.det := (isUnit_holomorphicFunction_iff _).mpr (fun y ↦ by
    rw [h.det_coeffMatrix v e j y]
    exact hn y.val y.property)
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hd
  constructor
  · intro f g he
    apply Matrix.mulVec_injective_of_isUnit hu
    have hh := congrArg (h.coeff e) he
    simpa only [h.coeff_expansion] using hh
  · intro t
    obtain ⟨f, hf⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu) (h.coeff e t)
    refine ⟨f, (h.coeff e).injective ?_⟩
    rw [h.coeff_expansion]
    exact hf

end HolomorphicModule

end ComplexGeometry
