module

public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalOrderUnique

/-!
# The integral part of the ratio for the original section
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {b : B} {q : ℚ} (h : HasFiberRatioAt hp u b q)
  (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)

include ho hc hs h

theorem HasFiberRatioAt.order_one : HasVerticalOrderAt hp u b ⌊q⌋₊ := by
  have htransfer {L' : LineCocycle E M ι} (he : L' = L) (s : L'.sections)
      (hs' : s.val = u.val) {n : ℕ} (hn : HasVerticalOrderAt hp s b n) :
      HasVerticalOrderAt hp u b n := by
    subst L'
    have hh : s = u := Subtype.ext hs'
    subst s
    exact hn
  have hn := h.order ho hc hs 1
  have hn' := htransfer L.power_one _ (by
    funext x
    simp [powSection_apply]) hn
  simpa using hn'

theorem HasFiberRatioAt.order_zero_iff : HasVerticalOrderAt hp u b 0 ↔ q < 1 := by
  constructor
  · intro hn
    have he := (h.order_one ho hc hs).unique hn ho
    exact Nat.floor_eq_zero.mp he
  · intro hq
    have hn := h.order_one ho hc hs
    rw [Nat.floor_eq_zero.mpr hq] at hn
    exact hn

end ComplexGeometry.LineCocycle
