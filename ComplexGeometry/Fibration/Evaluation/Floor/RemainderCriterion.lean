module

import ComplexGeometry.Fibration.Evaluation.Floor.RemainderFiber
import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedRatio
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree

/-!
# All fibers after clearing the denominators

This does not require the canonical class or any hypothesis on
the genus of the base.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  [T1Space B] {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b)) (k : ℕ)

open CurveDivisor

theorem floorRemainder_nowhere_zero_iff (hk : 0 < k) (hd : ∀ b, (q b).den ∣ k) :
    (∀ x, (floorRemainder ho hc hs h k).val x ≠ 0) ↔
      ∀ b, HasProportionalFiberAt hp u b (q b) := by
  constructor
  · intro hn b
    apply (floorRemainder_ne_zero_iff_proportional ho hc hs h k hk
      ((floorDivisor_toNat_eq_iff ho hc hs h k b).mpr (hd b))).mp
    intro x hx
    exact hn x
  · intro hp' x
    exact (floorRemainder_ne_zero_iff_proportional ho hc hs h k hk
      ((floorDivisor_toNat_eq_iff ho hc hs h k (p x)).mpr (hd (p x)))).mpr (hp' (p x)) x rfl

theorem floorRemainder_commonDenominator_iff [CompactSpace B] :
    (∀ x, (floorRemainder ho hc hs h (commonDenominator (ratioDivisor ho hc hs h))).val x ≠ 0) ↔
      ∀ b, HasProportionalFiberAt hp u b (q b) := by
  apply floorRemainder_nowhere_zero_iff ho hc hs h _ (commonDenominator_pos _)
  intro b
  apply (floorDivisor_toNat_eq_iff ho hc hs h _ b).mp
  exact floorDivisor_commonDenominator ho hc hs h b

end ComplexGeometry.LineCocycle
