module

import ComplexGeometry.Surface.Metric.SelfDual.Solvability
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Period.Pointwise.Volume
import ComplexGeometry.Surface.Metric.SelfDual.Reduction
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure

/-!
# Existence of a closed form of positive square
-/

@[expose] public noncomputable section

open ComplexGeometry TauCeti Module Complex ComplexGeometry.SurfaceAnalysis.Pointwise Bundle
open scoped RealInnerProductSpace Manifold ContDiff TauCeti.ComplexManifold
namespace ComplexGeometry.SurfaceAnalysis.Hodge
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 810000

open Bundle.ContMDiffRiemannianMetric

local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E M
set_option backward.isDefEq.respectTransparency.types false

variable [T2Space M] [CompactSpace M] [Nonempty M] [Subsingleton (holomorphicCohomology E M 1)]

open ComplexGeometry.SurfaceAnalysis.Potentials

theorem exists_positive_closed (h : finrank ℂ E = 2) :
    ∃ β : SmoothForm R M ℝ 2, mextDeriv β.val = 0 ∧
      0 < integralTopForm (surfaceOrientation E M h) (RoughForm.wedge β.val β.val) := by
  apply positive_of_solvable_four h
  let := realCharts M h
  let := realCharts_smooth (M:=M) h
  exact solvable_real_four

end ComplexGeometry.SurfaceAnalysis.Hodge
