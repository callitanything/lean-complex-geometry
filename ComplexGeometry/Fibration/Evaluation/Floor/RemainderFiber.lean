module

import ComplexGeometry.Fibration.Evaluation.Floor.RemainderPresentation
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
import ComplexGeometry.Divisor.Weight.WeightedValues

/-!
# Detecting proportionality on a single fiber

The criterion is intrinsic to the two sections and the fiber. In
particular any choice of compatible presentations can be used.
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
  {b : B}
  {U : Opens B} {J : Type*} [Fintype J] [Nonempty J] {κ : J → Type*}
  {A : ∀ j, LineCocycle E (fiberTube hp.continuous U) (κ j)}
  {s : ∀ j, (A j).sections} {m a : J → ℕ} {t : HolomorphicFunction ℂ U}

omit [Nonempty J] in
theorem floorRemainder_ne_zero_iff_of_presentations
    (hb : b ∈ U) (hU : (U : Set B) ⊆ (chartAt ℂ b).source)
    (ht : ∀ z : U, t z = curveParameter b z.val)
    (hT : Presents A s m (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)))
    (hu : Presents A s a (L.toOpen (fiberTube hp.continuous U) u))
    (ha : HasTransverseArcs A s) (hm : ∀ j, 0 < m j)
    (hk : 0 < k) (hr : ((floorDivisor ho hc hs h k b).toNat : ℚ) = (k : ℚ) * q b) :
    (∀ x, p x = b → (floorRemainder ho hc hs h k).val x ≠ 0) ↔ ∀ j, (a j : ℚ) = q b * m j := by
  have hrem := presents_floorRemainder ho hc hs h k hb hU ht hT hu ha hm
  have hle := floorDivisor_mul_le_of_presentations ho hc hs h k hb hU ht hT hu ha hm
  have heq : (∀ x : fiberTube hp.continuous U, (floorRemainder ho hc hs h k).val x.val ≠ 0) ↔
      ∀ j, (a j : ℚ) = q b * m j := by
    change (∀ x : fiberTube hp.continuous U,
      ((floorRemainderLine ho hc hs h k).toOpen (fiberTube hp.continuous U) (floorRemainder ho hc hs h k)).val x ≠ 0) ↔ _
    rw [hrem.nowhere_zero_iff ha]
    exact forall_congr' (remainderWeights_eq_zero_iff m a k _ hk hr hle)
  constructor
  · intro hf
    apply heq.mp
    intro x
    by_cases hx : p x.val = b
    · exact hf x.val hx
    · have ht0 : t ⟨p x.val, x.property⟩ ≠ 0 := by
        rw [ht]
        exact (curveParameter_eq_zero_iff (hU x.property)).not.mpr hx
      have hT0 : (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)).val x ≠ 0 := ht0
      have hu0 : u.val x.val ≠ 0 := hT.ne_zero_of_ne_zero hu hm hT0
      exact floorRemainder_ne_zero_of_ne_zero ho hc hs h k hu0
  · intro hw x hx
    have hh := heq.mpr hw
    have hxU : x ∈ fiberTube hp.continuous U := by
      change p x ∈ U
      rw [hx]
      exact hb
    exact hh ⟨x, hxU⟩

theorem floorRemainder_ne_zero_iff_proportional
    (hk : 0 < k) (hr : ((floorDivisor ho hc hs h k b).toNat : ℚ) = (k : ℚ) * q b) :
    (∀ x, p x = b → (floorRemainder ho hc hs h k).val x ≠ 0) ↔ HasProportionalFiberAt hp u b (q b) := by
  unfold HasProportionalFiberAt
  constructor
  · intro hz
    rcases h b with hframe | ⟨U, hb, hU, t, ht, J, hJ, hne, κ, A, s, m, a,
      hT, hu, ha, hm, hq⟩
    · exact Or.inl hframe
    · let _ : Fintype J := hJ
      let _ : Nonempty J := hne
      right
      refine ⟨U, hb, hU, t, ht, J, hJ, hne, κ, A, s, m, a, hT, hu, ha, hm, ?_⟩
      exact (floorRemainder_ne_zero_iff_of_presentations ho hc hs h k hb hU ht hT hu ha hm hk hr).mp hz
  · intro hp'
    rcases hp' with ⟨hq, hframe⟩ | ⟨U, hb, hU, t, ht, J, hJ, hne, κ, A, s, m, a,
      hT, hu, ha, hm, hq⟩
    · intro x hx
      exact floorRemainder_ne_zero_of_ne_zero ho hc hs h k (hframe x hx)
    · let _ : Fintype J := hJ
      let _ : Nonempty J := hne
      exact (floorRemainder_ne_zero_iff_of_presentations ho hc hs h k hb hU ht hT hu ha hm hk hr).mpr hq

end ComplexGeometry.LineCocycle
