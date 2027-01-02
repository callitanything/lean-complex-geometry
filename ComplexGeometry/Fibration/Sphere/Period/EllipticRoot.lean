module

import ComplexGeometry.Fibration.Sphere.Period.EllipticMap
import ComplexGeometry.Fibration.BaseChange.Parameter.RootSurjectivity
import ComplexGeometry.Fibration.Connected.ProperFiberPaths
public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# One elliptic target with surjective restrictions to all components on the root covers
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
theorem exists_disc_ellipticRoot_sphere (hb : bettiNumber X 2 = 0) :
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
              D.IsReduced ∧ ConnectedSpace D.Cover ∧ IsConnected (D.parameter ⁻¹' {0}) ∧
              D.parameter ⁻¹' {0} = D.projection ⁻¹' (tubeProjection hp.continuous W ⁻¹' {⟨b, hbW⟩}) ∧
              (∀ S ∈ analyticComponents E (D.parameter ⁻¹' {0}),
                D.projection '' S = tubeProjection hp.continuous W ⁻¹' {⟨b, hbW⟩} ∧
                SurjOn (f ∘ D.projection) S univ) ∧
              ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧
              Bijective (RationalCohomology.pullback f 1) ∧
              (∀ a : W, Surjective (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a))) ∧
              ∀ a : W, a.val ∈ V → Bijective (RationalCohomology.pullback
                (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a)) 1) := by
  obtain ⟨τ, hτ, hex⟩ := exists_disc_ellipticMap_sphere hp hsurj hc e a hd ha H hb
  refine ⟨τ, hτ, ?_⟩
  dsimp only at hex ⊢
  intro b hi O hbO
  let C : Opens RiemannSphere := ⟨(chartAt ℂ b).source, (chartAt ℂ b).open_source⟩
  obtain ⟨W, hbW, hWO, ⟨w⟩, hreg, f, hf, hbij, hsur, hfib⟩ :=
    hex b hi (O ⊓ C) ⟨hbO, mem_chart_source ℂ b⟩
  have hWC : (W : Set RiemannSphere) ⊆ (chartAt ℂ b).source := fun z hz ↦ (hWO hz).2
  let : ConnectedSpace W := w.connectedSpace_iff.mpr inferInstance
  have hW : IsConnected (W : Set RiemannSphere) := isConnected_iff_connectedSpace.mpr inferInstance
  have hcf : ∀ c, IsConnected (p ⁻¹' {c}) :=
    isConnected_fiber_proper hp hp.continuous.isProperMap hsurj hc
  obtain ⟨D, hD, hconn, hzero, heq, hcomp⟩ :=
    exists_rootPresentation_surjOn hp hp.continuous.isProperMap hcf ⟨b, hbW⟩ hW hWC
      (hsur ⟨b, hbW⟩) hi
  refine ⟨W, hbW, ?_, hWC, ⟨w⟩, hreg, f, D, hD, hconn, hzero, heq, hcomp,
    hf, hbij, hsur, hfib⟩
  exact fun z hz ↦ (hWO hz).1

end ComplexGeometry
