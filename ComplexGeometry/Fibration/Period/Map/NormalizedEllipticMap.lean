module

import ComplexGeometry.Fibration.Sphere.Rank.RankBound
import ComplexGeometry.Fibration.Sphere.Period.EllipticRoot
public import ComplexGeometry.Fibration.BaseChange.Root.PowerNormalization
public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Elliptic maps and normalized root covers from the irregularity of one fiber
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

variable (hq : let A := regularFiberAtlas e hp a hd
      letI := A.chartedSpace
      Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {a}) 1) ≤ 1)

include hq hd ha in
theorem exists_normalized_ellipticMap_sphere (hb : bettiNumber X 2 = 0) :
    ∃ (τ : ℂ) (hτ : 0 < τ.im),
      let V := regularValueOpen e hp hp.continuous.isProperMap
      let T := AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ
      ∀ b, IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) →
        ∀ O : Opens RiemannSphere, b ∈ O →
          ∃ (W : Opens RiemannSphere) (hbW : b ∈ W), W ≤ O ∧
            (W : Set RiemannSphere) ⊆ (chartAt ℂ b).source ∧ Nonempty (↥W ≃ₜ ℂ) ∧
            (∀ z, p z ∈ W → p z ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z)) ∧
            ∃ f : C(↥(fiberTube hp.continuous W), T),
              ∃ D : RootPresentation E (fun x : fiberTube hp.continuous W ↦ curveParameter b (p x.val)),
              D.IsReduced ∧ D.IsNormalization ∧ ConnectedSpace D.Cover ∧ IsConnected (D.parameter ⁻¹' {0}) ∧
              D.parameter ⁻¹' {0} = D.projection ⁻¹' (tubeProjection hp.continuous W ⁻¹' {⟨b, hbW⟩}) ∧
              (∀ S ∈ analyticComponents E (D.parameter ⁻¹' {0}),
                D.projection '' S = tubeProjection hp.continuous W ⁻¹' {⟨b, hbW⟩} ∧
                SurjOn (f ∘ D.projection) S univ) ∧
              (∀ r, IsReducedEquationAt E (D.parameter ⁻¹' {0}) D.parameter r) ∧
              ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧
              Bijective (RationalCohomology.pullback f 1) ∧
              (∀ a : W, Surjective (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a))) ∧
              ∀ a : W, a.val ∈ V → Bijective (RationalCohomology.pullback
                (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a)) 1) := by
  obtain ⟨H⟩ := nonempty_frameCover_holomorphicFirstDirectImage_sphere hp hsurj hc e a hd hb hq
  obtain ⟨τ, hτ, hex⟩ := exists_disc_ellipticRoot_sphere hp hsurj hc e a hd ha H hb
  refine ⟨τ, hτ, ?_⟩
  dsimp only at hex ⊢
  intro b hi O hbO
  obtain ⟨W, hbW, hWO, hWC, hW, hreg, f, D, hD, hconn, hzero, heq, hcomp,
    hf, hbij, hsur, hfib⟩ := hex b hi O hbO
  exact ⟨W, hbW, hWO, hWC, hW, hreg, f, D, hD, D.isNormalization_of_reduced hD,
    hconn, hzero, heq, hcomp, D.reduced_parameter hD, hf, hbij, hsur, hfib⟩

end ComplexGeometry
