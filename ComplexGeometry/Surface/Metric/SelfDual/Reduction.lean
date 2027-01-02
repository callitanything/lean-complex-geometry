module

import ComplexGeometry.Surface.Metric.SelfDual.Square
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Pullback.Average
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Metric.SelfDual.SolutionMetric
public import ComplexGeometry.Surface.Period.Pointwise.Volume
public import ComplexGeometry.Surface.Period.Trace.Charts
import ComplexGeometry.Manifold.Hermitian.Existence
import ComplexGeometry.Surface.Metric.SelfDual.Projection

/-!
# From solvability to a positive closed form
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

theorem positive_of_solvable (h : finrank ℂ E = 2) (hs : Solvable E M) :
    ∃ β : SmoothForm R M ℝ 2, mextDeriv β.val = 0 ∧
      0 < integralTopForm (surfaceOrientation E M h) (RoughForm.wedge β.val β.val) := by
  obtain ⟨g,hg⟩ := hermitian (E:=E) (M:=M)
  let : RiemannianBundle (fun x : M ↦ TangentSpace R x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle R ∞ E (fun x : M ↦ TangentSpace R x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hj : ∀ (x : M) (v w : TangentSpace R x), ⟪J x v,J x w⟫ = ⟪v,w⟫ := hg
  obtain ⟨β,hne,hd,hb⟩ := hs g (surfaceOrientation E M h) ((J).kahlerTwoForm hj)
    (not_exact_projection h hj)
  exact ⟨β,hd,square_pos _ _ hne hb⟩

open ComplexGeometry.SurfaceAnalysis.Potentials
theorem positive_of_solvable_four (h : finrank ℂ E = 2)
    (hs : letI := realCharts M h; letI := realCharts_smooth (M:=M) h;
      Solvable (CoordinateSpace 4) M) :
    ∃ β : SmoothForm R M ℝ 2, mextDeriv β.val = 0 ∧
      0 < integralTopForm (surfaceOrientation E M h) (RoughForm.wedge β.val β.val) := by
  apply positive_of_solvable h
  let := realCharts M h
  let := realCharts_smooth (M:=M) h
  exact solvable_transfer (rechart (M:=M) h) (by simp [CoordinateSpace]) hs

end ComplexGeometry.SurfaceAnalysis.Hodge
