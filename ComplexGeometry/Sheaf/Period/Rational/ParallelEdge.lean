module

public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
import ComplexGeometry.Fibration.Parallel.ParallelRealization
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses
public import ComplexGeometry.Topology.Plane.PlaneCover

/-!
# One section realizing a parallel family on every fiber over the open set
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

/-- A single global section of the first higher direct image has the prescribed
values on the regular fibers. -/
theorem exists_section_parallelFiberClasses (hdis : IsDiscrete (U : Set B)ᶜ)
    (c : parallelFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) U 1) :
    ∃ s : moduleCohomology (holomorphicFirstDirectImage hp) 0,
      ∀ (b : U),
        letI : CompactSpace ↥(p ⁻¹' {b.val}) :=
          isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
        ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
          [ChartedSpace F ↥(p ⁻¹' {b.val})]
          (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b.val}) → X)),
          holomorphicFirstValue hp hi (b := b.val) (fun z ↦ z.property) s =
            rationalToHolomorphic F ↥(p ⁻¹' {b.val}) 1 (c.val b) := by
  obtain ⟨α, y, hα, hy⟩ :=
    exists_realization_parallelFiberClasses hp hd hs D hb₁ hb₂ hdis c
  refine ⟨holomorphicFirstEdge hp y, ?_⟩
  intro b F _ _ _ hi
  exact (holomorphicFirstValue_edge hp hi (fun z ↦ z.property) y).trans (hy b hi)

end ComplexGeometry
