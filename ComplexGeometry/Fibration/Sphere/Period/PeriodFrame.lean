module

import ComplexGeometry.Fibration.Period.Frame.RegularPeriodFrame
import ComplexGeometry.Fibration.Sphere.Edge.EdgeFrame
public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
public import ComplexGeometry.Topology.Betti.Basic

/-!
# The integral and holomorphic frames over the sphere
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
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (a : RiemannSphere) (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (ha : bettiNumber ↥(p ⁻¹' {a}) 1 = 2)

variable {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)

include H hd ha in
theorem exists_constantPeriodFrame_sphere (hb : bettiNumber X 2 = 0) (y : RiemannSphere) :
    ∃ (m : ℕ) (_ : 0 < m) (β : holomorphicCohomology E X 1)
      (γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤),
      PicardGroup.exponentialClass β =
        PicardGroup.pullback hp ((CurveDivisor.line (CurveDivisor.point y)).picardClass ^ m) ∧
      integralFirstToHolomorphic hp γ = holomorphicFirstEdge hp β ∧
      HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
        (U := ⊤) (moduleCohomologyZero _ (holomorphicFirstEdge hp β)) ∧
      let U := regularValueOpen e hp hp.continuous.isProperMap
      ∃ (n : ℕ) (_ : 0 < n) (τ : ℂ) (_ : 0 < τ.im)
        (s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) U),
        n • s = integralFirstRestrict (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) (show U ≤ ⊤ from le_top) γ ∧
        IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap s t ∧
        (show HolomorphicFunction ℂ U from ⟨fun _ ↦ τ, contMDiff_const⟩) •
          localIntegralToHolomorphic hp U s = localIntegralToHolomorphic hp U t := by
  obtain ⟨m, hm, β, γ, _, hexp, hγ, hframe, _⟩ :=
    exists_integralEdgeFrame_sphere hp hsurj hc H hb y
  refine ⟨m, hm, β, γ, hexp, hγ, hframe, ?_⟩
  apply exists_constantPeriodFrame_regularValues e hp hp.continuous.isProperMap hsurj hc a hd ha
  rw [hγ]
  exact hframe

end ComplexGeometry
