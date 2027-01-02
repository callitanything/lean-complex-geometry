module

import ComplexGeometry.Surface.Inoue.Action.Diagonal
import ComplexGeometry.Surface.Inoue.HeightBound
import ComplexGeometry.Analysis.HalfPlane.HalfPlaneJet
public import ComplexGeometry.Surface.Inoue.Basic

/-!
# A holomorphic function transforming by a ratio of vertical multipliers
-/

public section

open Function Set

namespace ComplexGeometry.InouePlane

open UpperAffine

variable {H K : Subgroup UpperAffine} {u : ℂ × ℂ → ℂ}

/-- The ratio need not be unitary. The two determinant weights give
a single height correction which is independent of the element. -/
theorem exists_height_ratio (hH : Expanding H) (hK : Expanding K)
    (he : ∀ g : H, ∃ k : K, k.val.a = g.val.a ∧ ∀ x : InouePlane,
      g.val.r * u (g • x).val = k.val.r * u x.val) :
    ∃ m : ℤ, ∀ (g : H) (x : InouePlane), ‖u (g • x).val‖ ^ 2 = g.val.a ^ m * ‖u x.val‖ ^ 2 := by
  obtain ⟨i, _, hi⟩ := hH.volume
  obtain ⟨j, _, hj⟩ := hK.volume
  refine ⟨(j : ℤ) - i, fun g x ↦ ?_⟩
  obtain ⟨k, ha, hk⟩ := he g
  have hh := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hk x)
  simp only [norm_mul, mul_pow, norm_r_of_volume _ (hi g.property),
    norm_r_of_volume _ (hj k.property), ha] at hh
  apply mul_left_cancel₀ (zpow_ne_zero ((i : ℤ) - 2) g.val.pos.ne')
  rw [hh, ← mul_assoc, ← zpow_add₀ g.val.pos.ne', show
    (i : ℤ) - 2 + (j - i) = j - 2 by ring]

theorem const_of_vertical_ratio {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {p : InouePlane → X} (hp : IsQuotientCoveringMap p H) (hH : Expanding H)
    (hK : IsInoueGroup K) (hu : ∀ x : InouePlane, DifferentiableAt ℂ u x.val)
    (he : ∀ g : H, ∃ k : K, k.val.a = g.val.a ∧ ∀ x : InouePlane,
      g.val.r * u (g • x).val = k.val.r * u x.val) :
    ∀ x : InouePlane, u x.val = u base.val := by
  obtain ⟨m, hm⟩ := exists_height_ratio hH hK.expanding he
  have hv := vertical_const_of_height hp hu hm
  let f (w : ℂ) := u (w, 0)
  have hf (w : ℂ) (hw : 0 < w.im) : DifferentiableAt ℂ f w :=
    (hu ⟨(w, 0), hw⟩).comp w (differentiableAt_id.prodMk (differentiableAt_const 0))
  have h (g : H) : ∃ k : K, k.val.a = g.val.a ∧ ∀ w : ℂ, 0 < w.im →
      g.val.r * f (g.val.a * w + g.val.b) = k.val.r * f w := by
    obtain ⟨k, ha, hk⟩ := he g
    refine ⟨k, ha, fun w hw ↦ ?_⟩
    let x : InouePlane := ⟨(w, 0), hw⟩
    have ht := hk x
    rw [hv (g • x)] at ht
    exact ht
  obtain ⟨g, hg, ha, hb⟩ := hH.scale
  obtain ⟨l, hl, h₁, h₂, h₃⟩ := hH.period
  obtain ⟨k, _, hk⟩ := h ⟨g, hg⟩
  obtain ⟨t, ha', ht⟩ := h ⟨l, hl⟩
  intro x
  refine (hv x).trans (const_of_dilation_translation hf ha h₂
    (div_ne_zero k.val.unit g.unit) ?_ ?_ x.val.1 x.property)
  · intro w hw
    have hx : g.r * f (g.a * w + g.b) = k.val.r * f w := hk w hw
    rw [hb, Complex.ofReal_zero, add_zero] at hx
    rw [div_mul_eq_mul_div, eq_div_iff g.unit, mul_comm]
    exact hx
  intro w hw
  have hx : l.r * f (l.a * w + l.b) = t.val.r * f w := ht w hw
  simpa only [h₁, h₃, hK.r_eq_one t (ha'.trans h₁), Complex.ofReal_one, one_mul] using hx

end ComplexGeometry.InouePlane
