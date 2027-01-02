module

import ComplexGeometry.Fibration.IntegralFrame.IntegralFrameComponents
import ComplexGeometry.Fibration.RegularFiber.RegularFiberIrreducible
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Curve.Sphere.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# A rank-two integral frame on a cofinite regular open determines the reducible fiber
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
theorem existsUnique_reducible_fiber_of_cofinite_integralFrame
    (hV : (V : Set RiemannSphere)ᶜ.Finite)
    (hc : ∀ b ∈ V, IsConnected (p ⁻¹' {b}))
    (hf : ∀ b ∈ V, firstBettiNumber ↥(p ⁻¹' {b}) = 2)
    (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0) :
    ∃ b, b ∉ V ∧ Nat.card (analyticComponents E (p ⁻¹' {b})) = 2 ∧
      ¬ IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) ∧
      ∀ c, c ≠ b → IsIrreducibleAnalyticSubset E (p ⁻¹' {c}) := by
  let c₀ : RiemannSphere := Classical.choice inferInstance
  let S : Set RiemannSphere := insert c₀ (V : Set RiemannSphere)ᶜ
  have hS : S.Finite := hV.insert c₀
  have hSne : S.Nonempty := ⟨c₀, Set.mem_insert c₀ _⟩
  have hSV : Sᶜ ⊆ (V : Set RiemannSphere) := by
    intro x hx
    by_contra hn
    exact hx (Set.mem_insert_of_mem _ hn)
  obtain ⟨a, ha⟩ := hS.exists_notMem
  have haV : a ∈ V := hSV ha
  obtain ⟨b, hbS, hcard, hnot, hother⟩ :=
    unique_reducible_fiber_sphere_of_integralFrame hp hsurj hd h hS hSne hSV ha
      (hc a haV) (hf a haV) hb₁ hb₂
  have hbV : b ∉ V := by
    intro hb
    apply hnot
    apply isIrreducibleAnalyticSubset_of_regularFiber hp (b := b) ?_ hsurj (hc b hb)
    intro x hx
    apply hd x
    rw [hx]
    exact hb
  exact ⟨b, hbV, hcard, hnot, hother⟩

end ComplexGeometry
