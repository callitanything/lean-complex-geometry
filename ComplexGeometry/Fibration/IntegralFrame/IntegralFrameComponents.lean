module

import ComplexGeometry.Fibration.IntegralFrame.IntegralFrameInvariants
import ComplexGeometry.Fibration.ComponentCount.SphereReducibleFibers
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Curve.Sphere.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The unique reducible fiber on the sphere in the presence of an integral frame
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

variable {V : Opens RiemannSphere}
  (hd : ∀ x, p x ∈ V → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) V}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap s t)

attribute [local instance] push_leftExact push_additive enough has_ext

include hsurj hd h in
theorem unique_reducible_fiber_sphere_of_integralFrame
    {S : Set RiemannSphere} (hs : S.Finite) (hn : S.Nonempty) (hi : Sᶜ ⊆ (V : Set RiemannSphere))
    {a : RiemannSphere} (ha : a ∉ S) (hc : IsConnected (p ⁻¹' {a}))
    (hf : firstBettiNumber ↥(p ⁻¹' {a}) = 2) (hb₁ : firstBettiNumber X = 0)
    (hb₂ : bettiNumber X 2 = 0) :
    ∃ b ∈ S, Nat.card (analyticComponents E (p ⁻¹' {b})) = 2 ∧
      ¬ IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) ∧
      ∀ c, c ≠ b → IsIrreducibleAnalyticSubset E (p ⁻¹' {c}) := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  let W : Opens RiemannSphere := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩
  have hWV : W ≤ V := hi
  have hdW : ∀ x, p x ∈ W → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) :=
    fun x hx ↦ hd x (hWV hx)
  have hframe := IsIntegralFrame.restrict (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
    hp.continuous.isProperMap h hWV
  have hdim : Module.finrank ℚ (invariantFiberClasses (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
      (U := W) ⟨a, ha⟩ 1) = 2 :=
    finrank_invariantFiberClasses_of_integralFrame hp hp.continuous.isProperMap
      hsurj (U := W) hdW hframe ⟨a, ha⟩ hf
  exact unique_reducible_fiber_sphere_of_finrank_eq_two hp hs hn hdW ha hc hb₁ hb₂ hdim

end ComplexGeometry
