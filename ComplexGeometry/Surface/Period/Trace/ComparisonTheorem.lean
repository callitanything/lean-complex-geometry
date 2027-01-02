module

import ComplexGeometry.Surface.Period.Trace.RealOperator
import ComplexGeometry.Manifold.DifferentialOperator.Index.RealWeight
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Surface.Period.Trace.Operator
public import Mathlib.Algebra.Module.LinearMap.Index
import ComplexGeometry.Surface.Period.Trace.IndexCriterion

/-!
# Index zero and the two comparison theorems for imaginary parts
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

local notation "F₄" => CoordinateSpace 4
local notation "J₄" => 𝓘(ℝ,F₄)

theorem scalar_index_zero (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (values v i x) = 0) → l = 0) :
    (scalarOp v).index = 0 := by
  let := realCharts M h
  let : IsManifold J₄ ∞ M := realCharts_smooth (M:=M) h
  obtain ⟨D,hD,a,hd,ha,hs⟩ := real_operator v h hspan
  exact hd.symm.trans (ComplexGeometry.SurfaceAnalysis.real_weight_index_zero hD a ha hs)

variable [ConnectedSpace M]

theorem compare_closed (h : finrank ℂ E = 2) (hU : iSup U = ⊤)
    (hz : d (holomorphicAdditiveSheaf E M) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E M) U 1 w = 0) :
    HasImaginaryPrimitiveCombination z w := by
  obtain ⟨r,V,hV⟩ := exists_family (E:=E) (M:=M)
  exact compare_closed_of_index V h hV (scalar_index_zero V h hV) hU hz hw

theorem surface_square_comparison (h : finrank ℂ E = 2) : HasSquareImaginaryComparison E M := by
  obtain ⟨r,V,hV⟩ := exists_family (E:=E) (M:=M)
  exact compare_square_of_index V h hV (scalar_index_zero V h hV)

end ComplexGeometry.SurfaceAnalysis.Potentials
