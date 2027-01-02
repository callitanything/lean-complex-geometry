module

public import ComplexGeometry.Fibration.Bielliptic.Irregularity
public import ComplexGeometry.Surface.Bielliptic.Classification.Irregularity
public import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.BaseChange.Root.PowerNormalization
public import ComplexGeometry.Fibration.Bielliptic.Fiber.Pair
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
public import ComplexGeometry.Algebra.AbelianGroup.IntegerDualQuotient
public import ComplexGeometry.Algebra.Character.TransferExtension
public import ComplexGeometry.Analysis.MeanValue.CompactDifference
public import ComplexGeometry.Analysis.MeanValue.DiscDerivative
public import ComplexGeometry.Analysis.MeanValue.RadialMean
public import ComplexGeometry.Analysis.ZeroSet.DirectionGerm
public import ComplexGeometry.Curve.SerreDuality.Basic
public import ComplexGeometry.Fibration.PuncturedDisc.RegularDiscCover
public import ComplexGeometry.Fibration.Sphere.Edge.FrameConsequences
public import ComplexGeometry.LineBundle.Log.Period.LogCountable
public import ComplexGeometry.Sheaf.Coherent.CartanSerre
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.RingTheory.Finiteness.Quotient
public import TauCeti.Geometry.Manifold.Instances.HopfManifold

/-!
# Bi-elliptic reduction over the sphere with vanishing second Betti number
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

theorem exists_bielliptic_reduction_sphere (hb : bettiNumber X 2 = 0) :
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
  obtain ⟨a, hd⟩ := (dense_regularValues_curve_of_isClosedMap hp hp.continuous.isProperMap.isClosedMap).nonempty
  have hq : let A := regularFiberAtlas e hp a hd
      letI := A.chartedSpace
      Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {a}) 1) ≤ 1 := by
    let A := regularFiberAtlas e hp a hd
    let := A.chartedSpace
    exact (hF a hd).finrank_holomorphicCohomology_one.le
  exact exists_bielliptic_reduction_of_irregularity_sphere hp hsurj e hF a hd hq hb

end ComplexGeometry
