module

import ComplexGeometry.Fibration.Bielliptic.FrameCover
import ComplexGeometry.Fibration.Sphere.Period.PeriodFrame
import ComplexGeometry.Fibration.Sphere.Edge.FrameConsequences
public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Chern
public import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Fibration.Bielliptic.Fiber.FiberPower
import ComplexGeometry.Fibration.RegularValue.CurveCriticalValues

/-!
# Integral periods and the Chern kernel for bi-elliptic fibers over the sphere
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

theorem exists_bielliptic_period_frame_sphere (hb : bettiNumber X 2 = 0) (y : RiemannSphere) :
    ∃ (m : ℕ) (_ : 0 < m) (β : holomorphicCohomology E X 1)
      (γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤),
      PicardGroup.exponentialClass β =
        PicardGroup.pullback hp ((CurveDivisor.line (CurveDivisor.point y)).picardClass ^ m) ∧
      integralFirstToHolomorphic hp γ = holomorphicFirstEdge hp β ∧
      HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
        (U := ⊤) (moduleCohomologyZero _ (holomorphicFirstEdge hp β)) ∧
      Module.finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      (∀ L : PicardGroup E X, PicardGroup.chernClass L = 0 ↔
        ∃ c : ℂ, PicardGroup.exponentialClass (c • β) = L) ∧
      let U := regularValueOpen e hp hp.continuous.isProperMap
      ∃ (n : ℕ) (_ : 0 < n) (τ : ℂ) (_ : 0 < τ.im)
        (s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) U),
        n • s = integralFirstRestrict (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) (show U ≤ ⊤ from le_top) γ ∧
        IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap s t ∧
        (show HolomorphicFunction ℂ U from ⟨fun _ ↦ τ, contMDiff_const⟩) •
          localIntegralToHolomorphic hp U s = localIntegralToHolomorphic hp U t := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hc : ∀ c, (∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {c}) := by
    intro c hreg
    exact (bielliptic_regularFiber e hp c hreg (hF c hreg)).1.isPreconnected
  obtain ⟨a, hd⟩ := (dense_regularValues_curve hp).nonempty
  have ha := (bielliptic_regularFiber e hp a hd (hF a hd)).2.1
  obtain ⟨H⟩ := nonempty_frameCover_bielliptic_sphere hp hsurj e hF hb
  obtain ⟨m, hm, β, γ, hexp, hγ, hframe, hperiod⟩ :=
    exists_constantPeriodFrame_sphere hp hsurj hc e a hd ha H hb y
  refine ⟨m, hm, β, γ, hexp, hγ, hframe, ?_, ?_, hperiod⟩
  · exact finrank_holomorphicCohomology_one_of_frame_edge_sphere hp hsurj hc hframe
  · exact chernClass_eq_zero_iff_of_frame_edge_sphere hp hsurj hc hframe

end ComplexGeometry
