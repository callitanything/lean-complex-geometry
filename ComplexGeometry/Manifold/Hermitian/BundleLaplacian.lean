module

public import ComplexGeometry.Manifold.Hermitian.Bundle
public import ANNS.ChapterIII.TypedNakano

/-!
# The Laplacians on bundle-valued forms and the Bochner–Kodaira–Nakano identity

Let a Hermitian metric on a complex manifold and a metric on the bundle of a locally framed module
be given. Write `D = ∂_h + ∂̄` for the Chern connection of the bundle and `Θ` for its curvature. The
formal adjoint of `∂̄` uses both metrics. The formal adjoint of `∂_h` and the adjoint `Λ` of the
product with the fundamental form depend only on the metric of the manifold. If that metric is
Kähler, then `∂̄∂̄* + ∂̄*∂̄ = ∂_h∂_h* + ∂_h*∂_h + [iΘ, Λ]`.
-/

public noncomputable section
open ComplexGeometry ComplexGeometry.ANNSComparison TopologicalSpace HolomorphicModule
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open scoped Manifold ContDiff

namespace ComplexGeometry.HermitianMetric

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {r : ℕ}
  (g : HermitianMetric E M) (hf : HasLocalFrames N r) (h : BundleMetric E M N hf) (p q : ℕ)

/-- The Laplacian `∂̄∂̄* + ∂̄*∂̄` on forms of type `(p, q)` with values in the bundle of `N`. Its kernel
is the space of harmonic forms, by `mem_bundleHarmonicForms_iff`. -/
@[expose] def bundleLaplacian : Module.End ℂ (bundleForms E M N hf p q) :=
  Hodge.laplace g.toFundamental h ⊤ p q

/-- The Laplacian `∂_h∂_h* + ∂_h*∂_h` of the `(1, 0)`-part of the Chern connection, on forms of type
`(p, q)` with values in the bundle of `N`. -/
@[expose] def bundleDelLaplacian : Module.End ℂ (bundleForms E M N hf p q) :=
  Hodge.laplacePrime g.toFundamental h ⊤ p q

/-- The operator `[iΘ, Λ]` on forms of type `(p, q)` with values in the bundle of `N`. Here `Θ` is the
curvature of the Chern connection and `Λ` is the adjoint of the product with the fundamental form.
There is no factor `1 / (2π)`. -/
@[expose] def bundleCurvatureOperator : Module.End ℂ (bundleForms E M N hf p q) :=
  Hodge.curvatureA g.toFundamental h ⊤ p q

/-- A bundle-valued form is harmonic exactly when its Laplacian is zero. -/
theorem mem_bundleHarmonicForms_iff (v : bundleForms E M N hf p q) :
    v ∈ g.bundleHarmonicForms hf h p q ↔ g.bundleLaplacian hf h p q v = 0 := LinearMap.mem_ker

/-- **The Bochner–Kodaira–Nakano identity.** For a Kähler metric the two Laplacians on bundle-valued
forms differ by the curvature operator `[iΘ, Λ]`. The manifold need not be compact. See Demailly,
*Complex analytic and differential geometry*, VII (1.3). -/
theorem bochner_kodaira_nakano (hg : g.IsKahler) : g.bundleLaplacian hf h p q =
    g.bundleDelLaplacian hf h p q + g.bundleCurvatureOperator hf h p q :=
  Hodge.typed_identity _ _ (g.isKahler_iff.mp hg) ⊤ p q

end ComplexGeometry.HermitianMetric
