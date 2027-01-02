module

import ComplexGeometry.Fibration.Section.RegularSectionEquiv
import ComplexGeometry.Fibration.ComponentCount.SphereComponentCount
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Sheaf.Period.Rational.RationalSectionModule
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.Fibration.Plane.PunctureChart
import ComplexGeometry.Fibration.Plane.PunctureCover
import ComplexGeometry.Topology.FiberBundle.Exact.LocalProductLoops
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Counting fiber components using the space of rational sections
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

theorem card_analyticComponents_eq_add_rationalFirstSections_sphere :
    Nat.card (analyticComponents E (p ⁻¹' S)) = Nat.card S - 1 +
      Module.finrank ℚ (rationalFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
        (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere)) := by
  let U : Opens RiemannSphere := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩
  let a' : U := ⟨a, ha⟩
  obtain ⟨A, hA, _, ⟨e⟩⟩ := RiemannSphere.exists_punctured_plane hs hn
  let : SecondCountableTopology U := e.secondCountableTopology
  obtain ⟨D⟩ := nonempty_planeCover_sphere hs hn a'
  let : PathConnectedSpace U := D.pathConnectedSpace
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hpr : IsProperMap p := hp.continuous.isProperMap
  have hreg : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    intro x hx
    exact hd x (hx ▸ ha)
  have hsurj : Surjective p := surjective_of_nonempty_regularFiber hp hpr hreg hc.nonempty
  have hd' : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := hd
  have hdim := finrank_rationalFirstSections hp hpr hsurj hd' a'
  rw [hdim]
  exact card_analyticComponents_fibers_sphere hp hs hn hd ha hc hb₁ hb₂

end ComplexGeometry
