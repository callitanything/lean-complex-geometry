module

import ComplexGeometry.Fibration.Evaluation.Floor.RemainderRatio
import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree

/-!
# Torsion of the remaining line for a vertical section

The remaining section is nonzero. On a compact connected total space
its line is torsion precisely when the section has no zeros.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u : L.sections}
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  [T1Space B] {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b)) (k : ℕ)

variable [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [ConnectedSpace M]

theorem floorRemainderLine_isTorsion_iff :
    (floorRemainderLine ho hc hs h k).IsTorsion ↔
      ∀ x, (floorRemainder ho hc hs h k).val x ≠ 0 := by
  constructor
  · intro ht
    exact ht.nowhere_zero (floorRemainder_ne_zero ho hc hs h k)
  · intro hn
    exact ⟨1, by decide, isTrivial_power ⟨floorRemainder ho hc hs h k, hn⟩ 1⟩

theorem floorRemainderLine_isTrivial_iff_dvd [CompactSpace B] (hk : 0 < k) :
    (floorRemainderLine ho hc hs h k).IsTrivial ↔
      commonDenominator (ratioDivisor ho hc hs h) ∣ k ∧
        ∀ b, HasProportionalFiberAt hp u b (q b) := by
  constructor
  · intro ht
    have htor : (floorRemainderLine ho hc hs h k).IsTorsion :=
      ⟨1, by decide, isTrivial_power ht 1⟩
    exact (floorRemainder_nowhere_zero_iff_dvd ho hc hs h k hk).mp
      ((floorRemainderLine_isTorsion_iff ho hc hs h k).mp htor)
  · intro hd
    exact ⟨floorRemainder ho hc hs h k,
      (floorRemainder_nowhere_zero_iff_dvd ho hc hs h k hk).mpr hd⟩

end ComplexGeometry.LineCocycle
