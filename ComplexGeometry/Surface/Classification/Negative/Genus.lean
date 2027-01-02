module

public import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
public import ComplexGeometry.Surface.Fibration.Wronskian.GenusObstruction
public import ComplexGeometry.Surface.AlgebraicDimension.CanonicalEstimate
public import ComplexGeometry.Surface.AlgebraicDimension.CanonicalZeroCase
public import ComplexGeometry.Surface.AlgebraicDimension.PlurigenusEstimate
public import ComplexGeometry.Sheaf.Module.Rank.GlobalFrameDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The genus of a curve image in negative Kodaira dimension
-/

@[expose] public noncomputable section

open ComplexGeometry Module CategoryTheory TopologicalSpace ComplexGeometry.HolomorphicModule
open scoped ContDiff Manifold
namespace ComplexGeometry.SurfaceAnalysis

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

open ComplexGeometry.LineCocycle

variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)

include ha h

theorem genus_of_image (hk : kodairaDimension E M = ⊥)
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hs : Function.Surjective p) : curveGenus B ≤ 1 := by
  rcases curveGenus_le_one_or_excess ha h hk hp hs with hgood|⟨J,hbad⟩
  · exact hgood
  · exact (hbad.ne' ((image_numbers d M).2.2 M J)).elim

end ComplexGeometry.SurfaceAnalysis
