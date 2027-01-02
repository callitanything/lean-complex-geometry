module

public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants
public import ComplexGeometry.Topology.Plane.PlaneCover
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.AnalyticSet.Meridian.Kernel.HypersurfaceBasis
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.Fibration.LocalProduct.RegularProducts
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Finiteness of the spaces in the component count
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

/-- Both quantities used in the component count are finite. -/
theorem finite_analyticComponents_and_invariantFiberClasses (hs : IsDiscrete (U : Set B)ᶜ) :
    (analyticComponents E (p ⁻¹' (U : Set B)ᶜ)).Finite ∧
      FiniteDimensional ℚ (invariantFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) a 1) := by
  have hpr : IsProperMap p := hp.continuous.isProperMap
  have hreg : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    intro x hx
    apply hd x
    simp [hx, a.property]
  have hsurj : Surjective p := surjective_of_nonempty_regularFiber hp hpr hreg hc.nonempty
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  have hn : (fiberTube hp.continuous U : Set X).Nonempty := by
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, by simp [fiberTube, mem_preimage, mem_singleton_iff.mp hx]⟩
  have hZ := isAnalyticHypersurface_fiberTube hp hs hn
  have hk := hZ.isAnalyticSubset.isClosed.isCompact
  refine ⟨hZ.finite_analyticComponents hk, ?_⟩
  have hcard := hZ.firstBettiNumber_compl_eq_card
    (V := fiberTube hp.continuous U) (fun _ ↦ not_not.symm) hb₂ hb₁
  have hfinite : firstBettiNumber ↥(p ⁻¹' (U : Set B)) ≠ ⊤ := by
    change firstBettiNumber (fiberTube hp.continuous U) ≠ ⊤
    rw [hcard]
    exact ENat.natCast_ne_top _
  let : FiniteDimensional ℚ (RationalCohomology ↥(p ⁻¹' (U : Set B)) 1) :=
    (finiteDimensional_rationalCohomology_iff _ 1).mpr hfinite
  let q : C(X, B) := ⟨p, hp.continuous⟩
  have hlocal := hasLocalProducts_tube hp hpr hsurj hd
  have hr := hlocal.range_restriction_tube D
  change LinearMap.range (RationalCohomology.pullback (inclusionInTube q a) 1) = _ at hr
  rw [← hr]
  infer_instance

end ComplexGeometry
