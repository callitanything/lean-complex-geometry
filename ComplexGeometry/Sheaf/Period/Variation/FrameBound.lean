module

import ComplexGeometry.Sheaf.Fiber.Rank.FirstRankBound
import ComplexGeometry.Manifold.Topology.CompactHomology
import ComplexGeometry.Topology.Cohomology.Rational.RationalHomeomorph
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison
import ComplexGeometry.Curve.Topology.CurveBetti

/-!
# The number of frame coordinates at a connected regular fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  (a : E ≃ₗ[ℂ] ℂ × ℂ) (b : B)
  (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hn : ∃ x, p x ≠ b) {U : Opens B} (hb : b ∈ U)
  {J I : Type} [Fintype J] [Fintype I]
  {s : J → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U}
  (hs : HolomorphicModule.IsFreeTuple s)

include hpr a hd hn hb hs in
theorem twice_card_frame_le_marking (hc : IsConnected (p ⁻¹' {b}))
    {F : Type} [TopologicalSpace F] (e : F ≃ₜ ↥(p ⁻¹' {b}))
    (x : Basis I ℚ (RationalCohomology F 1)) :
    2 * Fintype.card J ≤ Fintype.card I := by
  let Y := ↥(p ⁻¹' {b})
  let A := regularFiberAtlas a hp b hd
  let := A.chartedSpace
  let := A.isManifold
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    (hpr.isCompact_preimage isCompact_singleton)
  let : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hc
  have h : firstBettiNumber Y = (Fintype.card I : ℕ∞) :=
    (bettiNumber_eq_finrank_rationalCohomology_compact ℂ Y 1).trans
      (congrArg Nat.cast (finrank_eq_card_basis
        (x.map (RationalCohomology.homeomorphPullback e.symm 1))))
  rw [firstBettiNumber_eq_two_mul_curveGenus,
    curveGenus_eq_finrank_holomorphicCohomology] at h
  exact (Nat.mul_le_mul_left 2
    (card_le_finrank_regularFiber hp b a hd hn hpr hb hs)).trans_eq (ENat.natCast_inj.mp h)

end ComplexGeometry
