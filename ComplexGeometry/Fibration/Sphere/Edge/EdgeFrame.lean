module

public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic
public import ComplexGeometry.Sheaf.InverseImage.Germ.SubsetRestriction
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Fibration.Sphere.Period.IntegralImage
import ComplexGeometry.Sheaf.Fiber.Reduced.ReducedValueFrame

/-!
# An exponential lift of a point multiple furnishing a global frame
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold
open Oka Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert

namespace ComplexGeometry

section Frame

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)

variable {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)

include H in

/-- A given class with nonzero restriction to each reduced fiber furnishes
a frame as soon as the direct image is locally free of rank one. -/
theorem isFrame_edge_of_restriction_ne_zero (β : holomorphicCohomology E X 1)
    (hv : ∀ b : B, holomorphicRestriction E (p ⁻¹' {b}) 1 β ≠ 0) :
    HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
        (U := ⊤) (moduleCohomologyZero _ (holomorphicFirstEdge hp β)) := by
  apply isFrame_of_localReducedValue_ne_zero hp
  · intro b
    exact ⟨H.domain (H.indexAt b.val), le_top, H.mem_domain b.val,
      H.frame (H.indexAt b.val), H.basis (H.indexAt b.val)⟩
  · intro b
    rw [localReducedValue_top, holomorphicFirstReducedValue_edge]
    exact hv b.val

end Frame

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)

include H in
theorem exists_integralEdgeFrame_sphere (hb : bettiNumber X 2 = 0) (a : RiemannSphere) :
    ∃ (n : ℕ) (_ : 0 < n) (β : holomorphicCohomology E X 1)
      (γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤),
      β ≠ 0 ∧ PicardGroup.exponentialClass β =
        PicardGroup.pullback hp ((CurveDivisor.line (CurveDivisor.point a)).picardClass ^ n) ∧
      integralFirstToHolomorphic hp γ = holomorphicFirstEdge hp β ∧
      HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
        (U := ⊤) (moduleCohomologyZero _ (holomorphicFirstEdge hp β)) ∧
      ∀ b : RiemannSphere, holomorphicRestriction E (p ⁻¹' {b}) 1 β ≠ 0 := by
  obtain ⟨n, hn, β, γ, hβ, hexp, _, hedge, hvalues⟩ :=
    exists_integralFirstToHolomorphic_sphere hp hsurj hc hb a
  have hv (b : RiemannSphere) : holomorphicRestriction E (p ⁻¹' {b}) 1 β ≠ 0 := by
    rw [← (hvalues b).2.2.1]
    exact (hvalues b).2.1
  exact ⟨n, hn, β, γ, hβ, hexp, hedge, isFrame_edge_of_restriction_ne_zero hp H β hv, hv⟩

end ComplexGeometry
