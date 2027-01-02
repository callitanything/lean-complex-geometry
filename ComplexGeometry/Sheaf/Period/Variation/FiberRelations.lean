module

import ComplexGeometry.Sheaf.Period.Variation.FrameRelations
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
import ComplexGeometry.Sheaf.Fiber.Rank.FirstRankBound
import ComplexGeometry.Sheaf.Comparison.Real.RealIndependence

/-!
# Period relations for a marked regular fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module DirectImage

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  (a : E ≃ₗ[ℂ] ℂ × ℂ) (b : B)
  (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  {F I : Type} [TopologicalSpace F] [Fintype I]
  (e : F ≃ₜ ↥(p ⁻¹' {b})) (x : I → RationalCohomology F 1)

/-- Relations among the marked rational classes after mapping to the
first cohomology of the structure sheaf of the regular fiber. -/
def fiberPeriodRelations : Set (I → ℂ) :=
  let A := regularFiberAtlas a hp b hd
  letI := A.chartedSpace
  letI : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp
    (hpr.isCompact_preimage isCompact_singleton)
  {z | ∑ i, z i • rationalToHolomorphic ℂ ↥(p ⁻¹' {b}) 1
    (RationalCohomology.pullback e.symm.toContinuousMap 1 (x i)) = 0}

variable [PreconnectedSpace X] {U : Opens B} (hb : b ∈ U)
  {J : Type} [Fintype J]
  {s : J → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U}

set_option backward.isDefEq.respectTransparency false in
theorem mem_fiberPeriodRelations_iff (hn : ∃ y, p y ≠ b)
    (hs : HolomorphicModule.IsFreeTuple s)
    (v : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U)
    (f : I → J → HolomorphicFunction ℂ U)
    (hf : ∀ i, (∑ j, f i j • s j) = v i)
    (hv : let A := regularFiberAtlas a hp b hd
          letI := A.chartedSpace
          letI : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp
            (hpr.isCompact_preimage isCompact_singleton)
          ∀ i, (holomorphicFirstGerm hp A.contMDiff_val (b := b) (fun y ↦ y.property)).app hb
            (v i) = rationalToHolomorphic ℂ ↥(p ⁻¹' {b}) 1
              (RationalCohomology.pullback e.symm.toContinuousMap 1 (x i)))
    (z : I → ℂ) : z ∈ fiberPeriodRelations hp hpr a b hd e x ↔
      ∀ j, (∑ i, z i * f i j ⟨b,hb⟩) = 0 := by
  let A := regularFiberAtlas a hp b hd
  let := A.chartedSpace
  have h := holomorphicFirstGerm_relation_iff hp b hb A.contMDiff_val
    (linearIndependent_regularFiberValue hp b a hd hn hpr hb hs) hf z
  dsimp only at hv
  simp_rw [hv] at h
  exact h

end ComplexGeometry
