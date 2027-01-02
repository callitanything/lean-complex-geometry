module

import ComplexGeometry.Surface.Period.Trace.Kernel
public import ComplexGeometry.Surface.Period.Trace.Comparison
public import ComplexGeometry.Surface.Period.Trace.Operator
public import Mathlib.Algebra.Module.LinearMap.Index
import ComplexGeometry.Manifold.DifferentialOperator.Index.Cokernel
import ComplexGeometry.Surface.Period.Trace.Cokernel

/-!
# The trace criterion from an index computation
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}
local notation "C" => 𝓘(ℝ,ℂ)
variable [T2Space M]

variable [CompactSpace M] {ι : Type} [Fintype ι] (e : ι → M → E)

local notation "Smooth" => C^∞⟮J, M; ℝ⟯
variable (v : ι → FieldSection E M)

theorem traces_of_index [ConnectedSpace M] (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (values v i x) = 0) → l = 0)
    (hi : (scalarOp v).index = 0) : SolvesTraces (values v) := by
  refine solve_of_coker v (Scalar.coker_eq_one hi ?_ (scalarOp_const v 1)
    (const_of_max v h hspan))
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact fun he ↦ one_ne_zero (congrArg (fun f : Smooth ↦ f x) he : (1 : ℝ) = 0)

theorem compare_closed_of_index [ConnectedSpace M] (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (values v i x) = 0) → l = 0)
    (hi : (scalarOp v).index = 0) (hU : iSup U = ⊤)
    (hz : d (holomorphicAdditiveSheaf E M) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E M) U 1 w = 0) :
    HasImaginaryPrimitiveCombination z w :=
  compare_closed_of_traces _ h hspan (traces_of_index v h hspan hi) hU hz hw

theorem compare_square_of_index [ConnectedSpace M] (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (values v i x) = 0) → l = 0)
    (hi : (scalarOp v).index = 0) : HasSquareImaginaryComparison E M :=
  compare_square_of_traces _ h hspan (traces_of_index v h hspan hi)

end ComplexGeometry.SurfaceAnalysis.Potentials
