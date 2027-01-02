module

import ComplexGeometry.Analysis.HalfPlane.HalfPlaneAffine
import ComplexGeometry.Analysis.HalfPlane.LiouvilleUpper
import ComplexGeometry.Manifold.Open.OpenScalar
public import ComplexGeometry.Surface.Inoue.Upper.Family.Expansion
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Equivariant holomorphic functions with values in the upper half-plane
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

namespace InouePlane

theorem exists_horizontal {u : InouePlane → ℂ}
    (hu : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ u) (hi : ∀ x, 0 < (u x).im) :
    ∃ f : ℂ → ℂ, (∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w) ∧
      (∀ w : ℂ, 0 < w.im → 0 < (f w).im) ∧ ∀ x : InouePlane, u x = f x.val.1 := by
  obtain ⟨v, hv, he⟩ := exists_open_scalar hu
  refine ⟨fun w ↦ v (w, 0), fun w hw ↦ ?_, fun w hw ↦ ?_, fun x ↦ ?_⟩
  · exact (hv ⟨(w, 0), hw⟩).comp w (differentiableAt_id.prodMk (differentiableAt_const 0))
  · have h := hi ⟨(w, 0), hw⟩
    rw [← he] at h
    exact h
  have hd : Differentiable ℂ (fun z : ℂ ↦ v (x.val.1, z)) :=
    fun z ↦ (hv ⟨(x.val.1, z), x.property⟩).comp z
      ((differentiableAt_const x.val.1).prodMk differentiableAt_id)
  rw [← he x]
  refine eq_of_entire_upper hd (fun z ↦ ?_) x.val.2 0
  have h := hi ⟨(x.val.1, z), x.property⟩
  rw [← he] at h
  exact h

end InouePlane

namespace UpperAffine.Expanding

open InouePlane

variable {H : Subgroup UpperAffine} (h : Expanding H) {u : InouePlane → ℂ}
  (hu : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ u) (hi : ∀ x, 0 < (u x).im)
  (he : ∀ g : H, ∃ a b : ℝ, 0 < a ∧ ∀ x, u (g • x) = a * u x + b)

include h hu hi he

theorem horizontal_cases :
    (∀ x, u x = u InouePlane.base) ∨ ∃ c d : ℝ, 0 < c ∧
      ∀ x : InouePlane, u x = c * x.val.1 + d := by
  obtain ⟨f, hf, hp, hy⟩ := exists_horizontal hu hi
  obtain ⟨g, hg, ha, hb⟩ := h.scale
  obtain ⟨l, hl, hl₁, hl₂, _⟩ := h.period
  obtain ⟨A, B, hA, hs⟩ := he ⟨g, hg⟩
  obtain ⟨U, V, _, ht⟩ := he ⟨l, hl⟩
  have hs' (w : ℂ) (hw : 0 < w.im) : f (g.a * w) = A * f w + B := by
    let x : InouePlane := ⟨(w, 0), hw⟩
    have hz := hs x
    rw [hy, hy] at hz
    change f (g.a * w + g.b) = A * f w + B at hz
    simpa only [hb, Complex.ofReal_zero, add_zero] using hz
  have ht' (w : ℂ) (hw : 0 < w.im) : f (w + l.b) = U * f w + V := by
    let x : InouePlane := ⟨(w, 0), hw⟩
    have hz := ht x
    rw [hy, hy] at hz
    change f (l.a * w + l.b) = U * f w + V at hz
    simpa only [hl₁, Complex.ofReal_one, one_mul] using hz
  rcases affine_or_const_of_dilation_translation hf hp ha hl₂ hA hs' ht' with hw | ⟨c, d, hc, hw⟩
  · exact .inl fun x ↦ (hy x).trans ((hw _ x.property).trans (hy base).symm)
  exact .inr ⟨c, d, hc, fun x ↦ (hy x).trans (hw _ x.property)⟩

end UpperAffine.Expanding

end ComplexGeometry
