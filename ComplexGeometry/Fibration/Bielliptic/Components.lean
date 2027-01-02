module

import ComplexGeometry.Fibration.Bielliptic.PeriodsSphere
import ComplexGeometry.Fibration.IntegralFrame.CofiniteIntegralFrame
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Fibration.Bielliptic.Fiber.FiberPower
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues

/-!
# A single reducible fiber in a bi-elliptic fibration with two vanishing Betti numbers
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

theorem unique_reducible_fiber_bielliptic_sphere
    (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0) :
    ∃ b, b ∉ regularValueOpen e hp hp.continuous.isProperMap ∧
      Nat.card (analyticComponents E (p ⁻¹' {b})) = 2 ∧
      ¬ IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) ∧
      ∀ c, c ≠ b → IsIrreducibleAnalyticSubset E (p ⁻¹' {c}) := by
  let c₀ : RiemannSphere := Classical.choice inferInstance
  obtain ⟨m, hm, β, γ, hL, hγ, hframe, hg, hpar, n, hn, τ, hτ, s, t, hγs, hst, hτs⟩ :=
    exists_bielliptic_period_frame_sphere hp hsurj e hF hb₂ c₀
  let V := regularValueOpen e hp hp.continuous.isProperMap
  have hd : ∀ x, p x ∈ V → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    intro x hx
    exact (mem_regularValueOpen e hp hp.continuous.isProperMap (p x)).mp hx x rfl
  have hc (a : RiemannSphere) (ha : a ∈ V) : IsConnected (p ⁻¹' {a}) := by
    have hreg := (mem_regularValueOpen e hp hp.continuous.isProperMap a).mp ha
    exact (bielliptic_regularFiber e hp a hreg (hF a hreg)).1
  have hf (a : RiemannSphere) (ha : a ∈ V) : firstBettiNumber ↥(p ⁻¹' {a}) = 2 := by
    have hreg := (mem_regularValueOpen e hp hp.continuous.isProperMap a).mp ha
    exact (bielliptic_regularFiber e hp a hreg (hF a hreg)).2.1
  exact existsUnique_reducible_fiber_of_cofinite_integralFrame hp hsurj hd hst
    (finite_compl_regularValueOpen_curve hp e hp.continuous.isProperMap) hc hf hb₁ hb₂

end ComplexGeometry
