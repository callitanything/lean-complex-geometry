module

import ComplexGeometry.Surface.Inoue.Upper.Horizontal
import ComplexGeometry.Manifold.Function.RealHolomorphic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import ComplexGeometry.Surface.Inoue.Upper.Family.Expansion

/-!
# The first-coordinate affine map is constant in connected families
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.InouePlane

variable {B E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace B]
  [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ∞ B] [PreconnectedSpace B]
  {u : InouePlane × B → ℂ}

/-- One nonconstant slice suffices. The horizontal groups may vary with the base. -/
theorem horizontal_family
    (hu : ContMDiff (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, ℂ) ∞ u)
    (hi : ∀ z, 0 < (u z).im)
    (he : ∀ y : B, ∃ H : Subgroup UpperAffine, UpperAffine.Expanding H ∧
      ∀ g : H, ∃ a b : ℝ, 0 < a ∧ ∀ x, u (g • x, y) = a * u (x, y) + b)
    (hn : ∃ y : B, ∃ x : InouePlane, u (x, y) ≠ u (base, y)) :
    ∃ c d : ℝ, 0 < c ∧ ∀ z : InouePlane × B, u z = c * z.1.val.1 + d := by
  have hs (y : B) : (∀ x, u (x, y) = u (base, y)) ∨
      ∃ c d : ℝ, 0 < c ∧ ∀ x : InouePlane, u (x, y) = c * x.val.1 + d := by
    obtain ⟨H, hH, h⟩ := he y
    exact hH.horizontal_cases (u := fun x ↦ u (x, y))
      (hu.comp (contMDiff_id.prodMk contMDiff_const)) (fun x ↦ hi _) h
  let w : InouePlane := ⟨(Complex.I + 1, 0), show 0 < (Complex.I + 1).im by simp⟩
  let a : B → ℂ := fun y ↦ u (w, y) - u (base, y)
  have ha : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ a :=
    (hu.comp (contMDiff_const.prodMk contMDiff_id)).sub
      (hu.comp (contMDiff_const.prodMk contMDiff_id))
  have hval {y : B} {c d : ℝ} (h : ∀ x : InouePlane, u (x, y) = c * x.val.1 + d) :
      a y = c := by
    simp only [a, h, w, base]
    ring
  have hr (y : B) : (a y).im = 0 := by
    rcases hs y with h | ⟨c, d, _, h⟩
    · simp only [a, h w, sub_self, Complex.zero_im]
    rw [hval h, Complex.ofReal_im]
  obtain ⟨y₀, x₀, hx⟩ := hn
  obtain ⟨c, d, hc, h₀⟩ := (hs y₀).resolve_left (fun h ↦ hx (h x₀))
  have hconst (y : B) : a y = c :=
    (eq_of_real_holomorphic (ha.mdifferentiable (by simp)) hr y y₀).trans (hval h₀)
  have hform (y : B) : ∃ d' : ℝ, ∀ x : InouePlane, u (x, y) = c * x.val.1 + d' := by
    rcases hs y with h | ⟨c', d', _, h⟩
    · have hz := hconst y
      simp only [a, h w, sub_self, eq_comm, Complex.ofReal_eq_zero] at hz
      exact False.elim (hc.ne' hz)
    have heq : c' = c := Complex.ofReal_injective ((hval h).symm.trans (hconst y))
    exact ⟨d', heq ▸ h⟩
  let b : B → ℂ := fun y ↦ u (base, y) - c * base.val.1
  have hb : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ b :=
    (hu.comp (contMDiff_const.prodMk contMDiff_id)).sub contMDiff_const
  have hr' (y : B) : (b y).im = 0 := by
    obtain ⟨d', h⟩ := hform y
    simp only [b, h base, add_sub_cancel_left, Complex.ofReal_im]
  refine ⟨c, d, hc, ?_⟩
  rintro ⟨x, y⟩
  obtain ⟨d', h⟩ := hform y
  have hcd := eq_of_real_holomorphic (hb.mdifferentiable (by simp)) hr' y y₀
  simp only [b, h base, h₀ base, add_sub_cancel_left] at hcd
  exact (h x).trans (congrArg (c * x.val.1 + ·) hcd)

end ComplexGeometry.InouePlane
