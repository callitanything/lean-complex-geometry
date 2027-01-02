module

import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Fibration.LocalProduct.RegularProducts
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
import ComplexGeometry.AnalyticSet.Meridian.Kernel.HypersurfaceBasis
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants
public import ComplexGeometry.Topology.Plane.PlaneCover

/-!
# Components of omitted fibers and invariant periods
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [PreconnectedSpace B] {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {U : Opens B} [SecondCountableTopology U]
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {a : U} (hc : IsConnected (p ⁻¹' {a.val})) (D : PlaneCover a)
  (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0)

include hp hd hc D hb₁ hb₂

/-- Count irreducible components of the deleted fibers by comparing two
computations of the first Betti number of their complement. -/
theorem card_analyticComponents_eq_add_invariant (hs : IsDiscrete (U : Set B)ᶜ) :
    (Nat.card (analyticComponents E (p ⁻¹' (U : Set B)ᶜ)) : ℕ∞) =
      firstBettiNumber U +
      (Module.finrank ℚ (invariantFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) a 1) : ℕ∞) := by
  have hpr : IsProperMap p := hp.continuous.isProperMap
  have hreg : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    intro x hx
    apply hd x
    simp [hx, a.property]
  have hsurj : Surjective p := surjective_of_nonempty_regularFiber hp hpr hreg hc.nonempty
  let : CompactSpace ↥(p ⁻¹' {a.val}) := isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  let : PathConnectedSpace ↥(p ⁻¹' {a.val}) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_fiber_of_one_regularFiber hp hpr hreg hc a.val)
  have hn : (fiberTube hp.continuous U : Set X).Nonempty := by
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, by simp [fiberTube, mem_preimage, mem_singleton_iff.mp hx]⟩
  have hZ := isAnalyticHypersurface_fiberTube hp hs hn
  have hcard := hZ.firstBettiNumber_compl_eq_card
    (V := fiberTube hp.continuous U) (fun _ ↦ not_not.symm) hb₂ hb₁
  have hfinite : firstBettiNumber ↥(p ⁻¹' (U : Set B)) ≠ ⊤ := by
    change firstBettiNumber (fiberTube hp.continuous U) ≠ ⊤
    rw [hcard]
    exact ENat.natCast_ne_top _
  exact hcard.symm.trans ((hasLocalProducts_tube hp hpr hsurj hd).firstBettiNumber_tube D hfinite)

end ComplexGeometry
