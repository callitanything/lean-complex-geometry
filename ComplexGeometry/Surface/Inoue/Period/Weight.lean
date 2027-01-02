module

import ComplexGeometry.Surface.Inoue.Map.Orientation
import ComplexGeometry.Surface.Inoue.HeightBound
import ComplexGeometry.Analysis.HalfPlane.HalfPlaneJet
import ComplexGeometry.Manifold.Open.OpenScalar
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealUpperAffine
public import ComplexGeometry.Surface.Inoue.Basic
import ComplexGeometry.Surface.Inoue.Action.Diagonal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Holomorphic functions with real positive automorphy on Inoue surfaces

Multiplication of the norm by a power of the height removes
the dilation character. The exponent is allowed to be real.
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.InouePlane

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {p : InouePlane → X} {H : Subgroup UpperAffine} (h : IsInoueGroup H)
  (hp : IsQuotientCoveringMap p H) {ρ : H →* RealUpperAffine}

include h hp

theorem vertical_const_of_slope {u : ℂ × ℂ → ℂ}
    (hu : ∀ x : InouePlane, DifferentiableAt ℂ u x.val)
    (he : ∀ (g : H) (x : InouePlane), u (g • x).val = (ρ g).a * u x.val)
    (x : InouePlane) : u x.val = u (x.val.1, 0) := by
  obtain ⟨c,hc⟩ := h.logSlope_proportional ρ
  let w := fun t ↦ Real.exp (c * Real.log t)
  have wh (g : H) (z : InouePlane) : w (height (g • z)) = (ρ g).a * w (height z) := by
    unfold w
    rw [show height (g • z) = _ from height_smul g.val z,
      Real.log_mul g.val.pos.ne' (height_pos z).ne', mul_add, ← hc, Real.exp_add,
      Real.exp_log (ρ g).pos]
  have hw : Continuous (fun z : InouePlane ↦ w (height z)) :=
    (continuous_const.mul (continuous_height.log (fun z ↦ (height_pos z).ne'))).rexp
  have hv : Continuous (fun z : InouePlane ↦ u z.val) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (hu z).continuousAt.comp continuous_subtypeVal.continuousAt
  refine vertical_const_of_invariant_weight hp hu (w := fun t ↦ (w t ^ 2)⁻¹)
    (fun _ _ ↦ inv_pos.mpr (pow_pos (Real.exp_pos _) 2))
    ((hv.norm.pow 2).mul ((hw.pow 2).inv₀ (fun z ↦ pow_ne_zero _ (Real.exp_pos _).ne')))
    (fun g z ↦ ?_) x
  rw [wh, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ρ g).pos]
  have hn := (ρ g).pos.ne'
  field_simp

theorem eq_zero_of_slope {u : InouePlane → ℂ}
    (hu : ContMDiff 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ u)
    (he : ∀ (g : H) (x : InouePlane), u (g • x) = (ρ g).a * u x)
    (hn : ∃ g, (ρ g).a ≠ 1) (x : InouePlane) : u x = 0 := by
  obtain ⟨v,hv,hvu⟩ := exists_open_scalar hu
  have hconst (y : InouePlane) : v y.val = v (y.val.1,0) :=
    vertical_const_of_slope h hp hv (ρ := ρ) (fun g z ↦ by rw [hvu,hvu,he]) y
  let f (w : ℂ) := v (w,0)
  have hf (w : ℂ) (hw : 0 < w.im) : DifferentiableAt ℂ f w :=
    (hv ⟨(w,0),hw⟩).comp w (differentiableAt_id.prodMk (differentiableAt_const 0))
  have hf' (g : H) (w : ℂ) (hw : 0 < w.im) :
      f (g.val.a * w + g.val.b) = (ρ g).a * f w := by
    let z : InouePlane := ⟨(w,0),hw⟩
    change v ((g • z).val.1,0) = (ρ g).a * v z.val
    rw [← hconst,hvu,hvu,he]
  obtain ⟨g,hg,ha,hb⟩ := h.expanding.scale
  obtain ⟨l,hl,hl₁,hl₂,_⟩ := h.expanding.period
  have hl' : (ρ ⟨l,hl⟩).a = 1 := by
    obtain ⟨c,hc⟩ := h.logSlope_proportional ρ
    apply Real.eq_one_of_pos_of_log_eq_zero (ρ _).pos
    rw [hc,hl₁,Real.log_one,mul_zero]
  have heq (z : InouePlane) : u z = f Complex.I := by
    rw [← hvu, hconst]
    refine const_of_dilation_translation hf ha hl₂ (Complex.ofReal_ne_zero.mpr
      (ρ ⟨g,hg⟩).pos.ne') ?_ ?_ _ z.property
    · intro w hw
      simpa only [hb, Complex.ofReal_zero, add_zero] using hf' ⟨g,hg⟩ w hw
    · intro w hw
      simpa only [hl₁,hl',Complex.ofReal_one,one_mul] using hf' ⟨l,hl⟩ w hw
  obtain ⟨a,ha⟩ := hn
  have hmul := he a x
  rw [heq,← heq x] at hmul
  by_contra hne
  exact ha (Complex.ofReal_injective (by
    rw [Complex.ofReal_one]; exact (mul_eq_right₀ hne).mp hmul.symm))

end ComplexGeometry.InouePlane
