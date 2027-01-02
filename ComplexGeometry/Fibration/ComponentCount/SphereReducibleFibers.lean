module

import ComplexGeometry.Fibration.ComponentCount.ReducibleFibers
import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantBound
import ComplexGeometry.Fibration.ComponentCount.SphereComponentCount
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Fibration.ComponentCount.FiberComponentExcess
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Low ranks and reducible fibers over the Riemann sphere
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {S : Set RiemannSphere} (hs : S.Finite) (hn : S.Nonempty)
  (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {a : RiemannSphere} (ha : a ∉ S) (hc : IsConnected (p ⁻¹' {a}))
  (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0)

include hp hs hn hd ha hc hb₁ hb₂

/-- There is a nonzero invariant class in degree one. -/
theorem finrank_invariantFiberClasses_pos_sphere :
    0 < Module.finrank ℚ (invariantFiberClasses (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
      (U := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩) ⟨a, ha⟩ 1) := by
  have hreg : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    intro x hx
    apply hd x
    simpa [hx] using ha
  have hsurj := surjective_of_nonempty_regularFiber hp hp.continuous.isProperMap hreg hc.nonempty
  have hle := card_le_card_analyticComponents_fibers hp hp.continuous.isProperMap hsurj hs
  have hcount := card_analyticComponents_fibers_sphere hp hs hn hd ha hc hb₁ hb₂
  let : Finite S := hs.to_subtype
  let : Nonempty S := hn.to_subtype
  have hpos := Nat.card_pos (α := S)
  omega

/-- A fiber of first Betti number at most one forces all supports to be irreducible. -/
theorem irreducible_fibers_sphere_of_firstBettiNumber_le_one
    (hf : firstBettiNumber ↥(p ⁻¹' {a}) ≤ 1) :
    ∀ b, IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) := by
  apply irreducible_all_fibers_of_card_le hp hp.continuous.isProperMap hs hd ha hc
  have hq := finrank_invariantFiberClasses_le
    (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
    (U := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩) ⟨a, ha⟩ hf
  have hcount := card_analyticComponents_fibers_sphere hp hs hn hd ha hc hb₁ hb₂
  let : Finite S := hs.to_subtype
  let : Nonempty S := hn.to_subtype
  have hpos := Nat.card_pos (α := S)
  omega

/-- If the invariant space has dimension two, there is exactly one reducible fiber,
and its support has two irreducible components. -/
theorem unique_reducible_fiber_sphere_of_finrank_eq_two
    (hf : Module.finrank ℚ (invariantFiberClasses (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
      (U := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩) ⟨a, ha⟩ 1) = 2) :
    ∃ b ∈ S, Nat.card (analyticComponents E (p ⁻¹' {b})) = 2 ∧
      ¬ IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) ∧
      ∀ c, c ≠ b → IsIrreducibleAnalyticSubset E (p ⁻¹' {c}) := by
  apply unique_reducible_fiber_of_card_eq_add_one hp hp.continuous.isProperMap hs hd ha hc
  have hcount := card_analyticComponents_fibers_sphere hp hs hn hd ha hc hb₁ hb₂
  let : Finite S := hs.to_subtype
  let : Nonempty S := hn.to_subtype
  have hpos := Nat.card_pos (α := S)
  omega

end ComplexGeometry
