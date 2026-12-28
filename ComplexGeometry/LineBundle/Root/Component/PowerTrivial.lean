module

public import ComplexGeometry.LineBundle.Root.Presentation.Projection
public import ComplexGeometry.LineBundle.Tensor.Local
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# Trivializing powers of the defining line on a root cover
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {f : M → ℂ} (D : RootPresentation E f)

theorem isTrivial_line_pullback :
    (D.line.pullback D.isLocalDiffeomorph_projection.contMDiff).IsTrivial := by
  exact LineCocycle.Root.isTrivial_pullback (s := D.frame) (hn := D.positive) (hs := D.nonzero)

theorem isTrivial_pullback_of_powerIso {κ : Type*} {K : LineCocycle E M κ} {n : ℤ}
    (e : (D.line.power n).Iso K) :
    (K.pullback D.isLocalDiffeomorph_projection.contMDiff).IsTrivial := by
  apply (e.pullback D.isLocalDiffeomorph_projection.contMDiff).isTrivial_iff.mp
  rw [LineCocycle.pullback_power]
  exact LineCocycle.isTrivial_power D.isTrivial_line_pullback n

end RootPresentation

end ComplexGeometry
