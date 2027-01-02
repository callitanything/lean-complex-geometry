module

import ComplexGeometry.Sheaf.Fiber.Rank.FiberIndependent
public import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Sheaf.Coherent.CartanSerre
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# Bounding a local rank by the irregularity of a regular fiber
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
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M] [T2Space M]
  (e : E ≃ₗ[ℂ] F × ℂ) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hn : ∃ x, p x ≠ b) (hpr : IsProperMap p)
  {D : Opens B} (hb : b ∈ D)
  {I : Type} [Fintype I] {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D}

include hn hpr hb

theorem linearIndependent_regularFiberValue (hs : HolomorphicModule.IsFreeTuple s) :
    let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    LinearIndependent ℂ (fun i ↦
      (holomorphicFirstGerm hp A.contMDiff_val (b := b) (fun z ↦ z.property)).app hb (s i)) := by
  let A := regularFiberAtlas e hp b hd
  let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
  let : IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b}) := A.isManifold
  exact linearIndependent_smoothFiberValue hp b A.contMDiff_val hd
    A.injective_mfderiv_val hb hn hpr hs

theorem card_le_finrank_regularFiber (hs : HolomorphicModule.IsFreeTuple s) :
    let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    Fintype.card I ≤ Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) := by
  let A := regularFiberAtlas e hp b hd
  let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
  let : IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b}) := A.isManifold
  let : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp
    (hpr.isCompact_preimage isCompact_singleton)
  let : FiniteDimensional ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) :=
    (isCoherent_structureSheaf (E := F) (M := ↥(p ⁻¹' {b}))).finiteDimensional_cohomology 1
  exact (linearIndependent_regularFiberValue hp b e hd hn hpr hb hs).fintype_card_le_finrank

end ComplexGeometry
