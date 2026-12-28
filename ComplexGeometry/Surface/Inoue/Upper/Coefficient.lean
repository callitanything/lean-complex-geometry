module

public import ComplexGeometry.Surface.Inoue.Upper.Family.Expansion
public import ComplexGeometry.Analysis.HalfPlane.HalfPlanePeriod
public import Mathlib.Analysis.Complex.Liouville

/-!
# Vanishing of automorphic volume coefficients

The square norm times a power of the height descends to the compact
quotient. Each vertical restriction is therefore a bounded entire
function. The remaining one-variable problem uses real periods.
-/

public section

open Function Set

namespace ComplexGeometry

theorem isCompact_range_of_invariant {G X Y Z : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z]
    {p : X → Y} (hp : IsQuotientCoveringMap p G) {u : X → Z} (hu : Continuous u)
    (hi : ∀ g : G, ∀ x : X, u (g • x) = u x) : IsCompact (range u) := by
  obtain ⟨s, hs⟩ := hp.surjective.hasRightInverse
  have he : (u ∘ s) ∘ p = u := by
    funext x
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp (hs (p x)))
    exact (congrArg u hg.symm).trans (hi g x)
  have hc : Continuous (u ∘ s) := hp.toIsQuotientMap.continuous_iff.mpr (he.symm ▸ hu)
  rw [← he, hp.surjective.range_comp]
  exact isCompact_range hc

namespace UpperAffine.Expanding

open InouePlane

variable {H : Subgroup UpperAffine} {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  {p : InouePlane → Y} (h : Expanding H) (hp : IsQuotientCoveringMap p H)
  {u : ℂ × ℂ → ℂ} {m : ℤ}
  (hu : ∀ x : InouePlane, DifferentiableAt ℂ u x.val)
  (he : ∀ g : H, ∀ x : InouePlane, det g.val ^ m * u (g • x).val = u x.val)

include h hp hu he

theorem vertical_const {w : ℂ} (hw : 0 < w.im) (z : ℂ) : u (w, z) = u (w, 0) := by
  obtain ⟨k, _, hk⟩ := h.volume
  let v : InouePlane → ℝ := fun x ↦ ‖u x.val‖ ^ 2 * (height x ^ k) ^ m
  have hc : Continuous (fun x : InouePlane ↦ u x.val) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt.comp continuous_subtypeVal.continuousAt
  have hv : Continuous v := (hc.norm.pow 2).mul ((continuous_height.pow k).zpow₀ m
    fun x ↦ .inl (pow_pos (height_pos x) _).ne')
  have hi (g : H) (x : InouePlane) : v (g • x) = v x := by
    have hdet : ‖det g.val‖ ^ 2 = g.val.a ^ k := hk g.property
    unfold v
    rw [show height (g • x) = _ from height_smul g.val x, mul_pow, ← hdet, mul_zpow,
      ← he g x, norm_mul, mul_pow, norm_zpow, sq ‖det g.val‖, mul_zpow]
    ring
  obtain ⟨C, hC⟩ := (isCompact_range_of_invariant hp hv hi).bddAbove
  have hd : Differentiable ℂ (fun z : ℂ ↦ u (w, z)) :=
    fun z ↦ (hu ⟨(w, z), hw⟩).comp z ((differentiableAt_const w).prodMk differentiableAt_id)
  apply hd.apply_eq_apply_of_bounded
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨Real.sqrt (C / (w.im ^ k) ^ m), ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (zpow_pos (pow_pos hw k) m)).mpr
  exact hC ⟨⟨(w, t), hw⟩, rfl⟩

theorem coeff_eq_zero (hm : m ≠ 0) (x : InouePlane) : u x.val = 0 := by
  obtain ⟨g, hg, ha, hb⟩ := h.scale
  obtain ⟨t, ht, ht₁, ht₂, ht₃⟩ := h.period
  let f (w : ℂ) := u (w, 0)
  have hf (w : ℂ) (hw : 0 < w.im) : DifferentiableAt ℂ f w :=
    (hu ⟨(w, 0), hw⟩).comp w (differentiableAt_id.prodMk (differentiableAt_const 0))
  have hi (v : UpperAffine) (hv : v ∈ H) (w : ℂ) (hw : 0 < w.im) :
      det v ^ m * f (v.a * w + v.b) = f w := by
    let y : InouePlane := ⟨(w, 0), hw⟩
    have hj := h.vertical_const hp hu he (height_pos (v • y)) (v • y).val.2
    have hi := he ⟨v, hv⟩ y
    change det v ^ m * u (v • y).val = u y.val at hi
    exact (congrArg (det v ^ m * ·) hj.symm).trans hi
  have hn : det g ^ m ≠ 0 := zpow_ne_zero _ g.det_ne
  have hx : u x.val = f x.val.1 := h.vertical_const hp hu he (height_pos x) x.val.2
  rw [hx]
  apply eq_zero_of_dilation_period hf ha ht₂ (inv_ne_zero hn)
    (mt inv_eq_one.mp (h.det_zpow_ne_one hg ha hm)) _ _ _ x.property
  · intro w hw
    have hs := hi g hg w hw
    rw [hb, Complex.ofReal_zero, add_zero] at hs
    rw [← hs, inv_mul_cancel_left₀ hn]
  intro w hw
  simpa [det, ht₁, ht₃] using hi t ht w hw

end UpperAffine.Expanding

end ComplexGeometry
