module

import ComplexGeometry.Fibration.Tube.Period.SmallPeriodClasses
import ComplexGeometry.Fibration.Sphere.Period.PeriodFrame
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeEdge
public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue

/-!
# Periods in cohomology near irreducible fibers over the sphere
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
theorem exists_disc_period_classes_sphere (hb : bettiNumber X 2 = 0) :
    let V := regularValueOpen e hp hp.continuous.isProperMap
    ∃ (τ : ℂ) (_ : 0 < τ.im) (s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) V),
      IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap s t ∧
      ∀ b, IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) →
        ∀ O : Opens RiemannSphere, b ∈ O →
          ∃ W : Opens RiemannSphere, b ∈ W ∧ W ≤ O ∧ Nonempty (↥W ≃ₜ ℂ) ∧
            (∀ z, p z ∈ W → p z ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z)) ∧
            ∃ (n : ℕ) (_ : 0 < n) (x y : integralTubeClasses (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) W),
              (∀ (a : W) (ha : a.val ∈ V),
                BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a)) ℤ 1 x =
                  n • integralFirstValue (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap a.val ha s ∧
                BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a)) ℤ 1 y =
                  n • integralFirstValue (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap a.val ha t) ∧
              τ • integralHolomorphicClass E (fiberTube hp.continuous W) 1 x =
                integralHolomorphicClass E (fiberTube hp.continuous W) 1 y := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  obtain ⟨m, hm, β, γ, _, _, hg, n, hn, τ, hτ, s, t, _, hst, hper⟩ :=
    exists_constantPeriodFrame_sphere hp hsurj hc e a hd ha H hb a
  refine ⟨τ, hτ, s, t, hst, ?_⟩
  intro b hi O hbo
  exact exists_disc_period_classes_curve hp hp.continuous.isProperMap hsurj hc e hst
    b hi hbo (hg.restrict (show O ≤ ⊤ from le_top)) τ hper

end ComplexGeometry
