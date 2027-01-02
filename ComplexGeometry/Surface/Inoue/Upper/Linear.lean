module

import ComplexGeometry.Surface.Inoue.Upper.Period.Ratio
import ComplexGeometry.Surface.Inoue.Upper.VerticalDerivative
public import ComplexGeometry.Surface.Inoue.Basic
import ComplexGeometry.Analysis.HalfPlane.HalfPlaneJet
import ComplexGeometry.Surface.Inoue.Action.Diagonal

/-!
# Rigidity of the vertical coordinate of a holomorphic lift
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.InouePlane

open UpperAffine

variable {H K : Subgroup UpperAffine} {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {p : InouePlane → X} (hp : IsQuotientCoveringMap p H)
  (hH : Expanding H) (hK : IsInoueGroup K)
  {v : ℂ × ℂ → ℂ} (hv : ∀ x : InouePlane, DifferentiableAt ℂ v x.val)
  (he : ∀ g : H, ∃ k : K, k.val.a = g.val.a ∧ ∃ s t : ℂ,
    ∀ x : InouePlane, v (g • x).val = k.val.r * v x.val + s * x.val.1 + t)

include hp hH hK hv he

theorem affine_vertical :
    ∃ r s t : ℂ, ∀ x : InouePlane, v x.val = r * x.val.2 + (s * x.val.1 + t) := by
  let r := verticalDeriv v base.val
  have hr : ∀ x : InouePlane, verticalDeriv v x.val = r := by
    apply const_of_vertical_ratio hp hH hK (differentiableAt_verticalDeriv hv)
    intro g
    obtain ⟨k, ha, s, t, hk⟩ := he g
    exact ⟨k, ha, verticalDeriv_smul hv g.val hk⟩
  have hform := affine_of_verticalDeriv_eq hv hr
  let f (w : ℂ) := v (w, 0)
  have hf (w : ℂ) (hw : 0 < w.im) : DifferentiableAt ℂ f w :=
    (hv ⟨(w, 0), hw⟩).comp w (differentiableAt_id.prodMk (differentiableAt_const 0))
  have h (g : H) : ∃ k : K, k.val.a = g.val.a ∧ ∃ s t : ℂ, ∀ w : ℂ, 0 < w.im →
      f (g.val.a * w + g.val.b) = k.val.r * f w + s * w + t := by
    obtain ⟨k, ha, s, t, hk⟩ := he g
    refine ⟨k, ha, s - r * g.val.s, t - r * g.val.t, fun w hw ↦ ?_⟩
    let x : InouePlane := ⟨(w, 0), hw⟩
    have ht := hk x
    rw [hform (g • x)] at ht
    change r * (g.val.r * 0 + (g.val.s * w + g.val.t)) + f (g.val.a * w + g.val.b) =
      k.val.r * f w + s * w + t at ht
    linear_combination ht
  obtain ⟨g, hg, ha, hb⟩ := hH.scale
  obtain ⟨l, hl, h₁, h₂, _⟩ := hH.period
  obtain ⟨k, hak, d, e, hk⟩ := h ⟨g, hg⟩
  obtain ⟨t, hat, i, j, ht⟩ := h ⟨l, hl⟩
  change k.val.a = g.a at hak
  have hn : k.val.r ≠ (g.a : ℂ) ^ 2 := hak ▸ hK.r_ne_sq k (by rwa [hak])
  have hs (w : ℂ) (hw : 0 < w.im) : f (g.a * w) = k.val.r * f w + d * w + e := by
    simpa only [hb, Complex.ofReal_zero, add_zero] using
      (show f (g.a * w + g.b) = _ from hk w hw)
  have hp' (w : ℂ) (hw : 0 < w.im) : f (w + l.b) = f w + i * w + j := by
    simpa only [h₁, Complex.ofReal_one, one_mul, hK.r_eq_one t (hat.trans h₁)] using
      (show f (l.a * w + l.b) = _ from ht w hw)
  obtain ⟨s, t, heq⟩ := affine_of_dilation_translation hf ha h₂ k.val.unit hn hs hp'
  exact ⟨r, s, t, fun x ↦ (hform x).trans (congrArg (r * x.val.2 + ·) (heq _ x.property))⟩

end ComplexGeometry.InouePlane
