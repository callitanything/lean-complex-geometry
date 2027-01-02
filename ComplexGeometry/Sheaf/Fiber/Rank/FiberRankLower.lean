module

import ComplexGeometry.Sheaf.Fiber.Rank.FiberPeriodSpan
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic

/-!
# A lower bound for the rank from periods of one fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (hb : b ∈ D)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M))

variable {I : Type} [Fintype I] {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D}
  (hs : HolomorphicModule.IsFreeTuple s)

include hs

variable [T2Space M] (hpr : IsProperMap p)
  [IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b})]

include hpr

variable [FiniteDimensional ℂ F] [PreconnectedSpace ↥(p ⁻¹' {b})]

include hi hb in
omit [FiniteDimensional ℂ F] in
/-- It suffices to give the fiber a complex manifold structure for
which its inclusion is holomorphic. The point can be a critical value. -/
theorem firstBetti_le_twice_card_of_fiber :
    bettiNumber ↥(p ⁻¹' {b}) 1 ≤ (↑(2 * Fintype.card I) : ℕ∞) := by
  let : CompactSpace ↥(p ⁻¹' {b}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  exact firstBetti_le_twice_card_of_span F ↥(p ⁻¹' {b})
    (fun i ↦ (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (s i))
    (rationalToHolomorphic_mem_fiberSpan hp b hb hi hs hpr)

end ComplexGeometry
