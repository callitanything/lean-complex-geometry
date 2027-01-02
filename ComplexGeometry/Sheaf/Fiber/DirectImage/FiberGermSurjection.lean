module

import ComplexGeometry.Sheaf.Fiber.Rank.RationalPeriodSpan
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Sheaf.Fiber.Rank.FiberPeriodSpan
import ComplexGeometry.Sheaf.Fiber.Reduced.SmoothFiberScalar

/-!
# Lifting holomorphic classes when rational periods span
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
  (h : (↑(2 * Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1)) : ℕ∞) ≤
      bettiNumber ↥(p ⁻¹' {b}) 1)

include hi hb h

theorem span_holomorphicFirstGerm_eq_top :
    Submodule.span ℂ (Set.range (fun i ↦
        (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (s i))) = ⊤ := by
  let : CompactSpace ↥(p ⁻¹' {b}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  apply top_unique
  rw [← span_rationalToHolomorphic_eq_top F ↥(p ⁻¹' {b}) h]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact rationalToHolomorphic_mem_fiberSpan hp b hb hi hs hpr x

set_option backward.isDefEq.respectTransparency false in
theorem surjective_holomorphicFirstGerm :
    Surjective ((holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb) := by
  classical
  intro y
  have hy : y ∈ Submodule.span ℂ (Set.range (fun i ↦
      (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (s i))) := by
    rw [span_holomorphicFirstGerm_eq_top hp b hb hi hs hpr h]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
  let f (i : I) : HolomorphicFunction ℂ D := ⟨fun _ ↦ c i, contMDiff_const⟩
  refine ⟨∑ i, f i • s i, ?_⟩
  rw [map_sum]
  calc
    _ = ∑ i, c i • (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (s i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact holomorphicFirstGerm_smul hp b hb hi (f i) (s i)
    _ = y := hc

end ComplexGeometry
