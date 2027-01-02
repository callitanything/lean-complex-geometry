module

import ComplexGeometry.Fibration.Sphere.Rank.RankBound
import ComplexGeometry.Fibration.Sphere.Edge.EdgeFrame
public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Chern
public import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic
public import ComplexGeometry.Sheaf.InverseImage.Germ.SubsetRestriction
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Fibration.Sphere.Edge.FrameConsequences

/-!
# One regular fiber of irregularity at most one
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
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
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (b : RiemannSphere) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hb : bettiNumber X 2 = 0)
  (hdim : let A := regularFiberAtlas e hp b hd
      letI := A.chartedSpace
      Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) ≤ 1)

include hb hdim

/-- A regular fiber of irregularity at most one forces a global frame.
No hypothesis on the first Betti number is required. -/
theorem exists_integralEdgeFrame_of_fiber_sphere (a : RiemannSphere) :
    ∃ (n : ℕ) (_ : 0 < n) (β : holomorphicCohomology E X 1)
      (γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤),
      β ≠ 0 ∧ PicardGroup.exponentialClass β =
        PicardGroup.pullback hp ((CurveDivisor.line (CurveDivisor.point a)).picardClass ^ n) ∧
      integralFirstToHolomorphic hp γ = holomorphicFirstEdge hp β ∧
      HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
        (U := ⊤) (moduleCohomologyZero _ (holomorphicFirstEdge hp β)) ∧
      (∀ y : RiemannSphere, holomorphicRestriction E (p ⁻¹' {y}) 1 β ≠ 0) ∧
      Module.finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      ∀ L : PicardGroup E X, PicardGroup.chernClass L = 0 ↔
        ∃ c : ℂ, PicardGroup.exponentialClass (c • β) = L := by
  obtain ⟨H⟩ := nonempty_frameCover_holomorphicFirstDirectImage_sphere hp hsurj hc e b hd hb hdim
  obtain ⟨n, hn, β, γ, hβ, hexp, hγ, hframe, hv⟩ :=
    exists_integralEdgeFrame_sphere hp hsurj hc H hb a
  exact ⟨n, hn, β, γ, hβ, hexp, hγ, hframe, hv,
    finrank_holomorphicCohomology_one_of_frame_edge_sphere hp hsurj hc hframe,
    fun L ↦ chernClass_eq_zero_iff_of_frame_edge_sphere hp hsurj hc hframe L⟩

theorem finrank_holomorphicCohomology_one_of_fiber_sphere :
    Module.finrank ℂ (holomorphicCohomology E X 1) = 1 := by
  obtain ⟨n, hn, β, γ, hβ, hexp, hγ, hframe, hv, hrank, hchern⟩ :=
    exists_integralEdgeFrame_of_fiber_sphere hp hsurj hc e b hd hb hdim b
  exact hrank

end ComplexGeometry
