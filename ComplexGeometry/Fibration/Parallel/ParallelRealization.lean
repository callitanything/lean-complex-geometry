module

public import ComplexGeometry.Topology.FibreBundle.Parallel.ParallelExtension
public import ComplexGeometry.Fibration.LocalProduct.RegularProducts
public import ComplexGeometry.Fibration.RegularFibre.FibreHypersurface
public import ComplexGeometry.AnalyticSet.Meridian.Kernel.HypersurfaceLifts

/-!
# Realizing a parallel family in holomorphic cohomology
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
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {U : Opens B} [SecondCountableTopology U]
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {a : U} (hs : Surjective p) (D : PlaneCover a)
  (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0)

include hp hd hs D hb₁ hb₂

/-- One rational class on the tube and one holomorphic cohomology class on
the entire manifold realize the given family on every fibre over the open set. -/
theorem exists_realization_parallelFibreClasses (hdis : IsDiscrete (U : Set B)ᶜ)
    (c : parallelFibreClasses (⟨p, hp.continuous⟩ : C(X, B)) U 1) :
    ∃ (α : RationalCohomology (fibreTube hp.continuous U) 1)
      (y : holomorphicCohomology E X 1),
      restrictToFibres (⟨p, hp.continuous⟩ : C(X, B)) U 1 α = c.val ∧
      ∀ (b : U),
        letI : CompactSpace ↥(p ⁻¹' {b.val}) :=
          isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
        ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
          [ChartedSpace F ↥(p ⁻¹' {b.val})]
          (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b.val}) → X)),
          holomorphicCohomologyPullback hi 1 y =
            rationalToHolomorphic F ↥(p ⁻¹' {b.val}) 1 (c.val b) := by
  let P : C(X, B) := ⟨p, hp.continuous⟩
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
  let h := hasLocalProducts_tube hp hp.continuous.isProperMap hs hd
  have hm : c.val ∈ LinearMap.range (restrictToFibres P U 1) := by
    rw [h.range_restrictToFibres D]
    exact c.property
  obtain ⟨α, hα⟩ := hm
  have hn : (fibreTube hp.continuous U : Set X).Nonempty := by
    obtain ⟨x, hx⟩ := hs a.val
    refine ⟨x, ?_⟩
    change p x ∈ U
    rw [hx]
    exact a.property
  obtain ⟨y, hy⟩ := (isAnalyticHypersurface_fibreTube hp hdis hn).exists_lift_on_maps
    (V := fibreTube hp.continuous U) (fun _ ↦ not_not.symm) hb₂ hb₁ α
  refine ⟨α, y, hα, ?_⟩
  intro b F _ _ _ hi
  let : CompactSpace ↥(p ⁻¹' {b.val}) :=
    isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
  have hh := hy (contMDiff_fibreToTube hp b hi)
  have hc : RationalCohomology.pullback (inclusionInTube P b) 1 α = c.val b := by
    exact congrFun hα b
  rw [← hc]
  exact hh

end ComplexGeometry
