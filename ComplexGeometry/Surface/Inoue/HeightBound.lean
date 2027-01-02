module

import ComplexGeometry.Surface.Inoue.Upper.Coefficient
public import ComplexGeometry.Surface.Inoue.Upper.Family.Expansion

/-!
# Holomorphic functions of bounded height weight are constant on vertical lines
-/

public section

open Function Set

namespace ComplexGeometry.InouePlane

theorem vertical_const_of_invariant_weight {H : Subgroup UpperAffine} {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] {p : InouePlane → Y}
    (hp : IsQuotientCoveringMap p H) {u : ℂ × ℂ → ℂ} {w : ℝ → ℝ}
    (hu : ∀ x : InouePlane, DifferentiableAt ℂ u x.val)
    (hw : ∀ t, 0 < t → 0 < w t)
    (hc : Continuous (fun x : InouePlane ↦ ‖u x.val‖ ^ 2 * w (height x)))
    (hi : ∀ (g : H) (x : InouePlane),
      ‖u (g • x).val‖ ^ 2 * w (height (g • x)) = ‖u x.val‖ ^ 2 * w (height x))
    (x : InouePlane) : u x.val = u (x.val.1, 0) := by
  obtain ⟨C, hC⟩ := (isCompact_range_of_invariant hp hc hi).bddAbove
  have hpw : 0 < x.val.1.im := height_pos x
  have hd : Differentiable ℂ (fun z : ℂ ↦ u (x.val.1, z)) :=
    fun z ↦ (hu ⟨(x.val.1, z), hpw⟩).comp z ((differentiableAt_const x.val.1).prodMk differentiableAt_id)
  have hconst : u (x.val.1, x.val.2) = u (x.val.1, 0) := by
    apply hd.apply_eq_apply_of_bounded
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨Real.sqrt (C / w x.val.1.im), ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (hw _ hpw)).mpr
    exact hC ⟨⟨(x.val.1, t), hpw⟩, rfl⟩
  exact hconst

theorem vertical_const_of_height {H : Subgroup UpperAffine} {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] {p : InouePlane → Y}
    (hp : IsQuotientCoveringMap p H) {u : ℂ × ℂ → ℂ} {m : ℤ}
    (hu : ∀ x : InouePlane, DifferentiableAt ℂ u x.val)
    (he : ∀ (g : H) (x : InouePlane), ‖u (g • x).val‖ ^ 2 = g.val.a ^ m * ‖u x.val‖ ^ 2)
    (x : InouePlane) : u x.val = u (x.val.1, 0) := by
  let v : InouePlane → ℝ := fun x ↦ ‖u x.val‖ ^ 2 * height x ^ (-m)
  have hc : Continuous (fun x : InouePlane ↦ u x.val) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt.comp continuous_subtypeVal.continuousAt
  have hv : Continuous v := (hc.norm.pow 2).mul (continuous_height.zpow₀ (-m)
    fun x ↦ .inl (height_pos x).ne')
  have hi (g : H) (x : InouePlane) : v (g • x) = v x := by
    unfold v
    rw [show height (g • x) = _ from height_smul g.val x, mul_zpow, he g x, zpow_neg]
    have hn : g.val.a ^ m ≠ 0 := zpow_ne_zero _ g.val.pos.ne'
    field_simp
  exact vertical_const_of_invariant_weight hp hu (w := fun t ↦ t ^ (-m))
    (fun _ ht ↦ zpow_pos ht _) hv hi x

theorem nonconstant_on_vertical_of_affine {H : Subgroup UpperAffine} {Z : Type*}
    [TopologicalSpace Z] {q : InouePlane → Z} (hq : IsCoveringMap q)
    (h : UpperAffine.Expanding H) {F : InouePlane → InouePlane} (hf : Continuous F)
    (he : ∀ (g : H) (x : InouePlane), q (F (g • x)) = q (F x))
    {c d : ℝ} (hc : 0 < c) (ha : ∀ x, (F x).val.1 = c * x.val.1 + d) :
    ∃ x y : InouePlane, x.val.1 = y.val.1 ∧ F x ≠ F y := by
  by_contra hn
  have hind (x y : InouePlane) (hxy : x.val.1 = y.val.1) : F x = F y := by
    by_contra hh
    exact hn ⟨x, y, hxy, hh⟩
  obtain ⟨g, hg, hg1, hgb⟩ := h.scale
  obtain ⟨t, ht, ht1, htb, _⟩ := h.period
  let G : H := ⟨g, hg⟩
  let T : H := ⟨t, ht⟩
  let K (n : ℕ) : H := (G ^ n)⁻¹ * T * G ^ n
  have hka (n : ℕ) : (K n).val.a = 1 := by
    simp [K, G, T, ht1, UpperAffine.pow_a, (pow_pos g.pos n).ne']
  have hkb (n : ℕ) : (K n).val.b = t.b / g.a ^ n := by
    simp [K, G, T, UpperAffine.pow_a, UpperAffine.pow_b_zero hgb, ht1, div_eq_mul_inv, mul_comm]
  let x : InouePlane := base
  let xs (n : ℕ) : InouePlane :=
    ⟨(Complex.I + (t.b / g.a ^ n : ℝ), 0), by
      change 0 < (Complex.I + ((t.b / g.a ^ n : ℝ) : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im]
      simp⟩
  have hxs (n : ℕ) : (xs n).val.1 = ((K n) • x).val.1 := by
    change Complex.I + ((t.b / g.a ^ n : ℝ) : ℂ) =
      ((K n).val.affine.apply x.val).1
    simp [UpperAffine.affine, AffineFiberMap.apply, hka, hkb, x, base]
  have hlimR : Filter.Tendsto (fun n : ℕ ↦ t.b / g.a ^ n) Filter.atTop (nhds 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr g.pos.le)
      ((inv_lt_one₀ g.pos).mpr hg1)).const_mul t.b
    simpa [div_eq_mul_inv, inv_pow] using hh
  have hlimC : Filter.Tendsto (fun n : ℕ ↦ ((t.b / g.a ^ n : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hlimR
  have hlim : Filter.Tendsto xs Filter.atTop (nhds x) := by
    apply tendsto_subtype_rng.mpr
    change Filter.Tendsto (fun n : ℕ => (Complex.I + ((t.b / g.a ^ n : ℝ) : ℂ), (0 : ℂ)))
      Filter.atTop (nhds (Complex.I, 0))
    have hw : Filter.Tendsto (fun n : ℕ => Complex.I + ((t.b / g.a ^ n : ℝ) : ℂ))
        Filter.atTop (nhds Complex.I) := by simpa using tendsto_const_nhds.add hlimC
    have hzero : Filter.Tendsto (fun _ : ℕ => (0 : ℂ)) Filter.atTop (nhds 0) := tendsto_const_nhds
    rw [nhds_prod_eq]
    exact hw.prodMk hzero
  obtain ⟨V, hV, hxV, hinj⟩ := hq.isLocalHomeomorph.isLocallyInjective (F x)
  have hmem : ∀ᶠ n in Filter.atTop, F (xs n) ∈ V :=
    (hf.continuousAt.tendsto.comp hlim).eventually (hV.mem_nhds hxV)
  obtain ⟨n, hnV⟩ := hmem.exists
  have heq : F (xs n) = F x := by
    apply hinj hnV hxV
    rw [hind (xs n) ((K n) • x) (hxs n)]
    exact he (K n) x
  have hh := congrArg (fun z : InouePlane => z.val.1) heq
  rw [ha, ha] at hh
  change (c : ℂ) * (Complex.I + (t.b / g.a ^ n : ℝ)) + d = (c : ℂ) * Complex.I + d at hh
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
  have hb0 : ((t.b / g.a ^ n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_ne_zero htb (pow_ne_zero _ g.pos.ne'))
  have hh' : (c : ℂ) * ((t.b / g.a ^ n : ℝ) : ℂ) = 0 := by linear_combination hh
  exact (mul_ne_zero hc0 hb0) hh'

end ComplexGeometry.InouePlane
