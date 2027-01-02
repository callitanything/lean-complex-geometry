module

import ComplexGeometry.Fibration.Sphere.Period.EllipticRoot
import ComplexGeometry.Fibration.Bielliptic.Root.RootGeometry
import ComplexGeometry.Fibration.Bielliptic.Root.RootPower
public import ComplexGeometry.Fibration.BaseChange.Root.PowerNormalization
import ComplexGeometry.Fibration.RegularValue.CurveCriticalValues
public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.Bielliptic.Fiber.Pair
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Fibration.Bielliptic.Fiber.FiberPower
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# A normalized bi-elliptic reduction with a trivial twelfth canonical power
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

variable {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)

include hsurj hF H in

theorem exists_bielliptic_reduction_of_frameCover_sphere (hb : bettiNumber X 2 = 0) :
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
              12 ∈ trivialDegrees E D.Cover ∧
              IsBiellipticPairOffZero e D.parameter (f ∘ D.projection) ∧
              ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧
              Bijective (RationalCohomology.pullback f 1) ∧
              (∀ a : W, Surjective (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a))) ∧
              ∀ a : W, a.val ∈ V → Bijective (RationalCohomology.pullback
                (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a)) 1) := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hc : ∀ a, (∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {a}) := by
    intro a hd
    exact (bielliptic_regularFiber e hp a hd (hF a hd)).1.isPreconnected
  obtain ⟨a, hd⟩ := (dense_regularValues_curve hp).nonempty
  have ha := (bielliptic_regularFiber e hp a hd (hF a hd)).2.1
  obtain ⟨τ, hτ, hex⟩ := exists_disc_ellipticRoot_sphere hp hsurj hc e a hd ha H hb
  refine ⟨τ, hτ, ?_⟩
  dsimp only at hex ⊢
  intro b hi O hbO
  obtain ⟨O', hbO', hpow⟩ :=
    exists_open_twelve_mem_trivialDegrees_of_bielliptic e hp hp.continuous.isProperMap hsurj hF b hi
  obtain ⟨W, hbW, hWO, hWC, hW, hreg, f, D, hD, hconn, hzero, heq, hcomp,
    hf, hbij, hsur, hfib⟩ := hex b hi (O ⊓ O') ⟨hbO, hbO'⟩
  have hWc : IsConnected (W : Set RiemannSphere) := by
    obtain ⟨w⟩ := hW
    let : ConnectedSpace W := w.connectedSpace_iff.mpr inferInstance
    exact isConnected_iff_connectedSpace.mpr inferInstance
  have hpD := hpow W hbW (hWO.trans inf_le_right) hWc hWC hreg D hD
  have hpair := D.isBiellipticPairOffZero e hp hWC hf hreg hF (by
    intro a ha
    exact hsur a)
  exact ⟨W, hbW, hWO.trans inf_le_left, hWC, hW, hreg, f, D, hD,
    D.isNormalization_of_reduced hD, hconn, hzero, heq, hcomp, D.reduced_parameter hD,
    hpD, hpair, hf, hbij, hsur, hfib⟩

end ComplexGeometry
