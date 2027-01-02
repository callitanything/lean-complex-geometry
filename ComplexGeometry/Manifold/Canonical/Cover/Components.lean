module

import ComplexGeometry.Manifold.Canonical.Cover.Unramified
import ComplexGeometry.Manifold.Canonical.Cover.MinimalCover
import ComplexGeometry.Topology.Map.Components.ComponentPartition
import Mathlib.Analysis.Complex.Polynomial.Basic
public import ComplexGeometry.Manifold.Canonical.Cover.Root
public import ComplexGeometry.Manifold.Canonical.Ring.Order
import ComplexGeometry.Manifold.Canonical.Ring.Torsion

/-!
# Components of a canonical cover

If the exact order of the canonical bundle is d and n = d k, every
choice of a frame in degree n gives k connected components. The components
are themselves canonical covers in the minimal degree.
-/

public noncomputable section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

namespace CanonicalRoot

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℂ E] in
theorem order_dvd (hs : ∀ x, s.val x ≠ 0) : canonicalOrder E M ∣ n := by
  exact_mod_cast (mem_trivialDegrees_iff_order_dvd E M n).mp
    (mem_trivialDegrees_iff.mpr ⟨s.val, s.property, hs⟩)

theorem connectedSpace_of_order (hd : n = canonicalOrder E M) :
    ConnectedSpace (CanonicalRoot s hn hs) :=
  connectedSpace_of_minimal_cover isLocalDiffeomorph_base canonicalOrder_eq_one
    (fun y ↦ (card_fiber y).le.trans hd.le)

variable {d k : ℕ}

/-- The image in degree n of the roots of a minimal frame is closed and connected. -/
theorem closed_connected_roots (hd : 0 < d) (horder : d = canonicalOrder E M)
    (hnk : n = d * k)
    (t : canonicalPower E M d) (ht : ∀ x, t.val x ≠ 0) (he : ∀ x, t.val x ^ k = s.val x) :
    IsClosed {r : CanonicalRoot s hn hs | r.value ^ d = t.val r.base} ∧
    IsConnected {r : CanonicalRoot s hn hs | r.value ^ d = t.val r.base} := by
  let : ConnectedSpace (CanonicalRoot t hd ht) := connectedSpace_of_order horder
  let i : CanonicalRoot t hd ht → CanonicalRoot s hn hs := fun r ↦
    ⟨r.base, r.value, by rw [← he, ← r.equation, ← pow_mul, hnk]⟩
  have hi : Continuous i := by
    apply continuous_iff_continuousAt.mpr
    intro r
    apply (continuousAt_iff (p := r.base) (mem_chart_source E r.base)).mpr
    exact ⟨continuous_base.continuousAt, continuousAt_coord (r := r) (mem_chart_source E r.base)⟩
  have hr : range i = {r : CanonicalRoot s hn hs | r.value ^ d = t.val r.base} := by
    ext r
    exact ⟨by rintro ⟨v, rfl⟩; exact v.equation,
      fun he ↦ ⟨⟨r.base, r.value, he⟩, rfl⟩⟩
  rw [← hr]
  exact ⟨(isCompact_range hi).isClosed, isConnected_range hi⟩

omit [T2Space M] [FiniteDimensional ℂ E] in
theorem exists_frame_root (horder : d = canonicalOrder E M) (hk : 0 < k)
    (hnk : n = d * k) (hs : ∀ x, s.val x ≠ 0) :
    ∃ t : canonicalPower E M d, (∀ x, t.val x ≠ 0) ∧ ∀ x, t.val x ^ k = s.val x := by
  obtain ⟨w, hw, hw0⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E M d).mpr (by rw [horder]))
  have hpow : w ^ k ∈ canonicalPower E M n := by
    rw [hnk, Nat.cast_mul]
    exact pow_mem_canonicalPower hw _
  obtain ⟨c, hc⟩ := proportional_to_frame s.property hpow (fun x ↦ pow_ne_zero _ (hw0 x))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c hk
  have he (x : M) : (a • w) x ^ k = s.val x := by
    rw [← hc]
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ha]
  refine ⟨⟨a • w, (canonicalPower E M d).smul_mem a hw⟩, fun x hx ↦ ?_, he⟩
  change (a • w) x = 0 at hx
  exact hs x ((he x).symm.trans (by rw [hx, zero_pow hk.ne']))


omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℂ E] in
theorem unique_phase (hnk : n = d * k)
    (t : canonicalPower E M d) (ht : ∀ x, t.val x ≠ 0) (he : ∀ x, t.val x ^ k = s.val x)
    (r : CanonicalRoot s hn hs) :
    ∃! ζ : rootsOfUnity k ℂ, r.value ^ d = (ζ.val : ℂ) * t.val r.base := by
  let u := Units.mk0 (r.value ^ d / t.val r.base)
    (div_ne_zero (pow_ne_zero _ r.value_ne_zero) (ht _))
  have hu : u ∈ rootsOfUnity k ℂ := by
    rw [mem_rootsOfUnity']
    change (r.value ^ d / t.val r.base) ^ k = 1
    rw [div_pow, ← pow_mul, ← hnk, r.equation, he, div_self (hs _)]
  have hu' : r.value ^ d = (u : ℂ) * t.val r.base := (div_mul_cancel₀ _ (ht _)).symm
  exact ⟨⟨u, hu⟩, hu', fun _ h ↦
    Subtype.ext (Units.ext (mul_right_cancel₀ (ht _) (h.symm.trans hu')))⟩


theorem card_connectedComponents :
    Nat.card (ConnectedComponents (CanonicalRoot s hn hs)) = n / canonicalOrder E M := by
  let d := canonicalOrder E M
  let k := n / d
  have hdvd : d ∣ n := order_dvd hs
  have hd : 0 < d := Nat.pos_of_ne_zero (fun he ↦ hn.ne' (zero_dvd_iff.mp (he ▸ hdvd)))
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hdvd) hd
  have hnk : n = d * k := (Nat.mul_div_cancel' hdvd).symm
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨t, ht, he⟩ := exists_frame_root rfl hk hnk hs
  let S : rootsOfUnity k ℂ → Set (CanonicalRoot s hn hs) :=
    fun ζ ↦ {r | r.value ^ d = (ζ.val : ℂ) * t.val r.base}
  have hp (ζ : rootsOfUnity k ℂ) : IsClosed (S ζ) ∧ IsConnected (S ζ) := by
    let w := (ζ.val : ℂ) • t
    refine closed_connected_roots hd rfl hnk w
      (fun x ↦ mul_ne_zero ζ.val.ne_zero (ht x)) ?_
    intro x
    change ((ζ.val : ℂ) * t.val x) ^ k = s.val x
    rw [mul_pow, he, (mem_rootsOfUnity' _ _).mp ζ.property, one_mul]
  exact (card_connectedComponents_of_partition S (fun ζ ↦ (hp ζ).1)
    (fun ζ ↦ (hp ζ).2) (unique_phase hnk t ht he)).trans (Complex.card_rootsOfUnity k)

theorem connectedSpace_iff_order :
    ConnectedSpace (CanonicalRoot s hn hs) ↔ n = canonicalOrder E M := by
  refine ⟨fun h ↦ ?_, connectedSpace_of_order⟩
  have hk := (card_connectedComponents (s := s) (hn := hn) (hs := hs)).symm.trans
    Nat.card_unique
  simpa [hk] using (Nat.mul_div_cancel' (order_dvd hs)).symm

end CanonicalRoot
end ComplexGeometry
