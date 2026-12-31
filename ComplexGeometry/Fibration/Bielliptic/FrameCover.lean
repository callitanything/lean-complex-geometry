module

public import ComplexGeometry.Surface.Bielliptic.Classification.Irregularity
public import ComplexGeometry.Fibration.Sphere.Rank.RankBound
public import ComplexGeometry.Fibration.Bielliptic.Fiber.FiberPower
public import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues

/-!
# The first higher direct image for bi-elliptic fibers over the sphere
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (hF : ∀ a : RiemannSphere, ∀ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
    let A := regularFiberAtlas e hp a hd
    letI := A.chartedSpace
    IsBiellipticSurface F ↥(p ⁻¹' {a}))

include hsurj hF in

theorem nonempty_frameCover_bielliptic_sphere (hb : bettiNumber X 2 = 0) :
    Nonempty (HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) RiemannSphere) := by
  obtain ⟨a, hd⟩ := (dense_regularValues_curve_of_isClosedMap hp hp.continuous.isProperMap.isClosedMap).nonempty
  have hc : ∀ c, (∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {c}) := by
    intro c hreg
    exact (bielliptic_regularFiber e hp c hreg (hF c hreg)).1.isPreconnected
  have hq : let A := regularFiberAtlas e hp a hd
      letI := A.chartedSpace
      Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {a}) 1) ≤ 1 := by
    let A := regularFiberAtlas e hp a hd
    let := A.chartedSpace
    exact (hF a hd).finrank_holomorphicCohomology_one.le
  exact nonempty_frameCover_holomorphicFirstDirectImage_sphere hp hsurj hc e a hd hb hq

end ComplexGeometry
