module

import ComplexGeometry.Fibration.Period.Map.DiscEllipticMap
import ComplexGeometry.Fibration.Sphere.Period.PeriodClasses
public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# One elliptic curve for all irreducible fibers over the sphere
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

theorem exists_disc_ellipticMap_sphere (hb : bettiNumber X 2 = 0) :
    ∃ (τ : ℂ) (hτ : 0 < τ.im),
      let V := regularValueOpen e hp hp.continuous.isProperMap
      let T := AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ
      ∀ b, IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) →
        ∀ O : Opens RiemannSphere, b ∈ O →
          ∃ W : Opens RiemannSphere, b ∈ W ∧ W ≤ O ∧ Nonempty (↥W ≃ₜ ℂ) ∧
            (∀ z, p z ∈ W → p z ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z)) ∧
            ∃ f : C(↥(fiberTube hp.continuous W), T), ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧
              Bijective (RationalCohomology.pullback f 1) ∧
              (∀ a : W, Surjective (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a))) ∧
              ∀ a : W, a.val ∈ V → Bijective (RationalCohomology.pullback
                (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a)) 1) := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  obtain ⟨τ, hτ, s, t, hst, hclasses⟩ :=
    exists_disc_period_classes_sphere hp hsurj hc e a hd ha H hb
  refine ⟨τ, hτ, ?_⟩
  dsimp only
  intro b hi O hbo
  obtain ⟨W, hbW, hWO, ⟨w⟩, hreg, n, hn, x, y, hres, hxy⟩ := hclasses b hi O hbo
  refine ⟨W, hbW, hWO, ⟨w⟩, hreg, ?_⟩
  exact exists_ellipticMap_of_discClasses hp hp.continuous.isProperMap hsurj hc e hst
    hτ w ⟨b, hbW⟩ hreg hi hn x y hres hxy

end ComplexGeometry
