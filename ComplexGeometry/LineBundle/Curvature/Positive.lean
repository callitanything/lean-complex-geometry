module

public import ComplexGeometry.LineBundle.Curvature.Closedness

/-!
# Positive metrics on holomorphic line bundles
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace ComplexGeometry.SurfaceAnalysis.Curvature.Weight

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {ι : Type*} {L : LineCocycle E M ι}

/-- A metric on a holomorphic line bundle is positive if its curvature form `θ = -2i ∂∂̄u` satisfies
`θ(v, iv) > 0` for every nonzero tangent vector `v`. Then `θ` is the fundamental form of a Kähler
metric, by `HermitianMetric.exists_isKahler_of_weight`. On a manifold of dimension zero every metric
is positive. -/
@[expose] def IsPositive (a : Weight L) : Prop :=
  ∀ (x : M) (v : E), v ≠ 0 → 0 < a.form.val x ![v, (Complex.I • v : E)]

end ComplexGeometry.SurfaceAnalysis.Curvature.Weight
